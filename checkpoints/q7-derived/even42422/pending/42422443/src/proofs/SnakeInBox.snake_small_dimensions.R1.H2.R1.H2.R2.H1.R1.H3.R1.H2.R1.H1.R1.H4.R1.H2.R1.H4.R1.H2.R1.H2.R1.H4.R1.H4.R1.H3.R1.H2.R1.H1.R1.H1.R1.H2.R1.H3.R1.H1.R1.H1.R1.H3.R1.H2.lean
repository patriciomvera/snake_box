import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 129749620686896) (lf 57349)) (node (lf 1826959) (lf 92369446043676) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 138552693194836) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 1062957277017636932) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 286744) (lf 92918464454789) (lf 92918464454789)) (node (lf 4093992997) (lf 9150368779262130241576) (lf 4093992997) (lf 4093992997)) (node (lf 131405666967751) (lf 891817738707189768) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712098005) (lf 990866690986606600) (lf 16712098005) (lf 16712098005))) (node (node (lf 88520417976457) (lf 79171280076816) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804037) (lf 97862910623780) (lf 14832804037) (lf 14832804037)) (node (lf 16980484317) (lf 846758097833033748) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959660571) (lf 95663954444312) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 864791190456238134) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944788) (lf 129757338239024) (lf 138553297944788) (lf 138553297944788)) (node (lf 3277077) (lf 129749620686884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3178841) (lf 8707854098070271393852) (lf 1204363)) (node (lf 105563922071696) (lf 85768349843484) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736550504854511682) (lf 9298113889528636407886) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168874) (lf 1004418179181199434) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624270987) (lf 756683904919994384) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865974057385996) (lf 7084387486198430908456) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1513271053890756686) (lf 105012756086796) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130775) (lf 828739301008506892) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 12282388631) (lf 8855392014166615818286) (lf 12282388631) (lf 12282388631)) (node (lf 6510272597) (lf 115461539381284) (lf 6510272597) (lf 6510272597)) (node (lf 2105535) (lf 936830093333495828) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 963870381587218456) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 9298023806540972556346) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 105015306682418) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195173) (lf 7674692304856976687146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 126455515512966) (lf 9298023790048298139676) (lf 126455515512966) (lf 126455515512966)) (node (lf 13960265924) (lf 981902372954128470) (lf 13960265924) (lf 13960265924)) (node (lf 8855513644349823500462) (lf 122609640210514) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798148) (lf 6420169578360718196752) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 1004396185324437524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 846753699786522636) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 9150666003643397701648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 1080963973643681844) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626206978075) (lf 882798991828877354) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658067521) (lf 101158828245028) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 1135012667535654936) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 136352327729216) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 101162049855544) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 909828284765110320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 963856088607408156) (lf 1400875) (lf 1400875)) (node (lf 129207314768011) (lf 1004379691844468744) (lf 129207314768011) (lf 129207314768011)) (node (lf 1153054011731837136) (lf 666607514057605128) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892706439) (lf 9150341744470226436112) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 981877084186689576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820755) (lf 1004417076045676564) (lf 6241820755) (lf 6241820755)) (node (lf 14020102025499227553884) (lf 8117450174931155845132) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 92362466721816) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 16643981364) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555816989) (lf 107758515421232) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 882808885621522468) (lf 3195139) (lf 3195139))) (node (node (lf 516111) (lf 1135023662652096536) (lf 516111) (lf 516111)) (node (lf 96716463925156082222497824) (lf 1116998268757999680) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2023655) (lf 105015977771068) (lf 2023655) (lf 2023655)) (node (lf 3473729) (lf 107759119401008) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3408207) (lf 8707709980683172020280) (lf 90119)) (node (lf 2214830097) (lf 9150341751067296202780) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 936857580520210502) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 1116999921246863400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365931) (lf 927833887449972776) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717199) (lf 936823495659749384) (lf 131405532717199) (lf 131405532717199)) (node (lf 16711983317) (lf 828737105206640648) (lf 16711983317) (lf 16711983317))) (node (node (lf 720655664502898824) (lf 8855256889685120040976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661720085) (lf 864786792409727022) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 105015977410596) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 936830091722620948) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 105557411659800) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763703452) (lf 1004406082942500914) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490073) (lf 891806189405732906) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3391835) (lf 8117513256112264724548) (lf 1089541)) (node (lf 3557105701) (lf 100066027552796) (lf 3557105701) (lf 3557105701)) (node (lf 98531217821735768159698950) (lf 1117005965339394126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 1062960569982378058) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 837748699420622864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 105564391079976) (lf 11745452175) (lf 11745452175)) (node (lf 14027448465) (lf 1004403881369075724) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 909804095509135372) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 136349106503696) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 120952655151140) (lf 6510272537) (lf 6510272537)) (node (lf 2056383) (lf 93461709930532) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 1135007169977434136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 138550948364346) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 1062972119552196658) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 8707800044979138199594) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 119857237147676) (lf 31339370061861) (lf 31339370061861)) (node (lf 13960265864) (lf 9150666042126304673878) (lf 13960265864) (lf 13960265864)) (node (lf 62129722695729) (lf 122610311299164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 8855139796094808195088) (lf 3154255887) (lf 3154255887)) (node (lf 7583703081) (lf 138549740404776) (lf 7583703081) (lf 7583703081)) (node (lf 133605092925651) (lf 801722103908155412) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599027) (lf 936825693676109836) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371656237060) (lf 85765396856856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 12885426228) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969249) (lf 111055640854564) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 14630469656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 9298086860234290741312) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 882810542942093372) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 101162049536048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 9298140883638609985564) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173196812426) (lf 74773166325768) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 828737101985251336) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854093) (lf 6862972500923845558288) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 1134999473396383784) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 990873288258060308) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020088513050138345532) (lf 765693303332306964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429905047) (lf 11274616856) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 963886874261880884) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 122609103093808) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178761) (lf 945859281344233508) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 1117010363385823256) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 116562057658446) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642281) (lf 891820484734795844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 990900775847247920) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 8707809059874974351416) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 8855220867485170778140) (lf 4362346521) (lf 4362346521)) (node (lf 1459221259480481796) (lf 138553095848026) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584194661) (lf 990900776048754758) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (node (lf 7315267621) (lf 1080956277062271016) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297806) (lf 990866691188293640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555110080724) (lf 1062924286098735112) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 936836693155233928) (lf 105562780467216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11437512784544570728498) (lf 116559910174766) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 118211661586583) (lf 122608700391460) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 1062930883168043028) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 119852807651352) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 9150539923744552026166) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 891817741525762098) (lf 778331) (lf 778331)) (node (lf 3473693) (lf 1062942977795948586) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 15503581353) (lf 837755299040804892) (lf 15503581353) (lf 15503581353)) (node (lf 15503909063) (lf 8855401042256591503444) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 990906273606893648) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 954842291477086224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719401) (lf 8043645199630836695080) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 891817738975625228) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1062926485121433612) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 8855391997673941401616) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 9150666020136072118318) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120868889) (lf 14966128676) (lf 8120868889) (lf 8120868889)) (node (lf 1958111) (lf 882798990016725028) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 12885426200) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 1135009369001033786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 891817741928415288) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 882803388063301680) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999397) (lf 138548935098396) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328519692063694914) (lf 1135043453861691488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184944) (lf 129749620686943) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301985295) (lf 6715371526736136437776) (lf 5301985295) (lf 5301985295)) (node (lf 35737416572945) (lf 954855486422417448) (lf 35737416572945) (lf 35737416572945)) (node (lf 133604958691475) (lf 882786897200971796) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315739) (lf 1062926485121531916) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 954848888546885656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279021593) (lf 1080969471201902644) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 122606955855914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 6979715108) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 16912449560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 9150539929242110165056) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 891816086688284732) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 909830483788398640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344124075) (lf 9298275991627431346204) (lf 128655344124075) (lf 128655344124075)) (node (lf 61028331806795) (lf 122604673695752) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990867) (lf 1062924286098178056) (lf 1990867) (lf 1990867))) (node (node (lf 44533509398541) (lf 783705506442493968) (lf 44533509398541) (lf 44533509398541)) (node (lf 133053122240658) (lf 864786790262145070) (lf 133053122240658) (lf 133053122240658)) (node (lf 5704818709) (lf 122605479460884) (lf 5704818709) (lf 5704818709)) (node (lf 16980598973) (lf 81370840072212) (lf 16980598973) (lf 16980598973))) (node (node (lf 2214797333) (lf 1080956277062172696) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 117654187327540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 122609640030256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326217) (lf 107759119400996) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 1135026961187029016) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 131955220676686) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044840) (lf 936856481008582724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 945870276460675120) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 8707773033276978577468) (lf 1597573)) (node (lf 6510092321) (lf 864776894657495068) (lf 6510092321) (lf 6510092321)) (node (lf 14295801989) (lf 136355548954736) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091621) (lf 1062958376529264710) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 1080977167783411747) (lf 10403029131) (lf 10403029131)) (node (lf 4093943821) (lf 7822239234749645635624) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192783) (lf 122604674154504) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 8855301925681393827856) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 7822347324439237607470) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 111063492804644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 8707709960891962720276) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 138546787024920) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7600923351756606799930) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 1004417078058942514) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 8707691958588081111082) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 15503646895) (lf 7822284264148849655836) (lf 15503646895) (lf 15503646895)) (node (lf 14027382981) (lf 1080980466318442580) (lf 14027382981) (lf 14027382981)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 1080943082922508304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 50033618214931) (lf 1062972117002059788) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130745) (lf 7674611223571009454092) (lf 16712130745) (lf 16712130745))) (node (node (lf 46731190542357) (lf 9150548910053085855760) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 12214255668) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248285167640) (lf 129757338239012) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105473) (lf 945849385739436068) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 981890277923356696) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107741) (lf 117660629778496) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 3326257) (lf 1062947375842476080) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 954848889352650780) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 14965792816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419347153) (lf 630578717843881992) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892722831) (lf 7822176171160722800656) (lf 13892722831) (lf 13892722831)) (node (lf 91882494649641645491159056) (lf 963862685677174824) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929188018558074372242) (lf 1004411578487455764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 7453331359479384997900) (lf 16846119099) (lf 16846119099))) (node (node (lf 116558702747780) (lf 1080949679992307736) (lf 116558702747780) (lf 116558702747780)) (node (lf 136901614297257) (lf 14362001460) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 122607894986800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 846777889042399268) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 981901273039798296) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 9150548936441364922432) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1004418178241675324) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1062952873400696880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3539327) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3288686629) (lf 7600842277067709333544) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929432590) (lf 860290892048072712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 801715503818473480) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 819734300642934800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579237) (lf 1080959575597154350) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 122606955348004) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249050845) (lf 6936741465019331723284) (lf 17249050845) (lf 17249050845))) (node (node (lf 2214797321) (lf 864786790262095896) (lf 2214797321) (lf 2214797321)) (node (lf 138001394393267) (lf 9150422830154240180278) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 12818645040) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457297) (lf 114356189265956) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 1117024657037197336) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 119860995244116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 1004423676336767044) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 990907372917112880) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 7674674294856513683506) (lf 90117)) (node (lf 8191210140627507527822) (lf 7822176177757792567324) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 119861129461846) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1062957271447494724) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 1597464) (lf 9731907717) (lf 9731907717)) (node (lf 2885984269) (lf 9297942731852075089960) (lf 2885984269) (lf 2885984269)) (node (lf 114912858267791) (lf 891787499385962504) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980533461) (lf 74773770403848) (lf 16980533461) (lf 16980533461))) (node (node (lf 114908697043081) (lf 1080943082922737680) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 105564793733166) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832803989) (lf 122607492284452) (lf 14832803989) (lf 14832803989)) (node (lf 16980484285) (lf 882786895388868628) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107144219) (lf 1080959575597105176) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510666338460) (lf 860288695843356722) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293461) (lf 828755793683021866) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1062952873401057340) (lf 1597579)) (node (lf 303139) (lf 1080949679992504348) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 8043744299713359953998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 1004423676739420234) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476885643) (lf 783705503086870544) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 837761896110571560) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099088) (lf 76972189679628) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 846753699786424332) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 119856431841296) (lf 14161191059) (lf 14161191059)) (node (lf 16577388723) (lf 9150539919346505515054) (lf 16577388723) (lf 16577388723)) (node (lf 8120885333) (lf 115455096930340) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 8707800032884510294036) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 100062001020952) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 117660227125306) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 97863514972210) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 7748479281151949111338) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 126456052383878) (lf 113260167282716) (lf 126456052383878) (lf 126456052383878)) (node (lf 114362498449544) (lf 8855419057754612645974) (lf 114362498449544) (lf 114362498449544)) (node (lf 1974385) (lf 1062964968028889170) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 702640710196887568) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 11275075624) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020455122562727954) (lf 105013292957716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 882782497342357516) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237074) (lf 9298239956233342550032) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023605) (lf 1116992771199516724) (lf 66524816023605) (lf 66524816023605)) (node (lf 67626072694859) (lf 1004410480452206634) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034801) (lf 103358119936036) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 13825064984) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565801365660) (lf 138551351017536) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 122607895380024) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 936849882931986480) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 3959808043) (lf 9150548916650155622428) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173398212802) (lf 860268901815189512) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541456) (lf 666607514862911496) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 9297915697060171284496) (lf 13892968591) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 8855419032465845207080) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933445) (lf 945860935041040404) (lf 5704933445) (lf 5704933445)) (node (lf 14020102025499227553852) (lf 8707745985290935238668) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642899) (lf 819747494782369816) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 16912449588) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 122608700391472) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 891816085010481188) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 981902372551442456) (lf 778255) (lf 778255)) (node (lf 96718788228421268288241712) (lf 1135012667535917120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892551) (lf 122608163815484) (lf 1892551) (lf 1892551)) (node (lf 3506497) (lf 1062957271447273520) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 8707746009480191049784) (lf 155655)) (node (lf 4362346525) (lf 9297915703657241051164) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 1004417079401119814) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 14227767331) (lf 1138699) (lf 1138699)) (node (lf 7315218445) (lf 954855485616848936) (lf 7315218445) (lf 7315218445)) (node (lf 131405532684431) (lf 945860934235734024) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980418773) (lf 8707691939896383438856) (lf 16980418773) (lf 16980418773))) (node (node (lf 7674566190327676371080) (lf 9150404794865009737744) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93089501971846011145191444) (lf 8855301942174068244526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 122608163455012) (lf 5839151175) (lf 5839151175)) (node (lf 1056891) (lf 945837291111579668) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 426008) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 12214599734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297895580) (lf 882810542271004722) (lf 138553297895580) (lf 138553297895580)) (node (lf 3375389) (lf 936842186350526506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3277149) (lf 1062957271447568452) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 819740900531290140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430101703) (lf 9150666037728258162766) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 1062972121162809418) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 864770297587499024) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7600923341861002149928) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595473) (lf 1004406080392364044) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781943) (lf 936825693676011532) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 138548129792016) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 9150548926545760272430) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885273) (lf 122610311200804) (lf 8120885273) (lf 8120885273)) (node (lf 2023663) (lf 801734195516096548) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 864793387331960856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 963872581281824826) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 860290895269298232) (lf 942187) (lf 942187)) (node (lf 3375405) (lf 1062942977796407338) (lf 3375405) (lf 3375405)))) (node (node (node (lf 882786900221427845) (lf 3244397) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786647049) (lf 10469769244) (lf 26940786647049) (lf 26940786647049)) (node (lf 13960249480) (lf 1117012562409160794) (lf 13960249480) (lf 13960249480)) (node (lf 62129722499121) (lf 1062970465587028060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301739535) (lf 9150287701274697891856) (lf 5301739535) (lf 5301739535)) (node (lf 4362477585) (lf 8855364989270316662824) (lf 4362477585) (lf 4362477585)) (node (lf 118211795902611) (lf 860288693830090772) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599019) (lf 945832893065068556) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670547) (lf 819740897712504856) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953443865) (lf 954868679756480564) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139091) (lf 1004418177033715754) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 114354578391076) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 786456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551351550108) (lf 7896161332227578953792) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315693605) (lf 882808887433527356) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 1062950674377408560) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 1116978477548699676) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 860280996443275272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 846751500763168776) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 7084333429808762830864) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 9150666016837537234984) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1004423673115541524) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025498287898684) (lf 81367081975828) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870385950048390) (lf 954855485616750616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 981901273039798324) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 114355585286192) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211529) (lf 103361072824356) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 119853210615832) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 117661569302606) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860044900) (lf 1004411581708681284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 1062958370958917680) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1062950674377801784) (lf 1106053)) (node (lf 6509830169) (lf 9150368772665060474908) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 16107044960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389533805) (lf 1004423676470984774) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 786467) (lf 5033271307) (lf 5033271307)) (node (lf 4094042125) (lf 1134999473396023336) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125265038) (lf 1004423672310235144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136355684057300) (lf 666609713080860684) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 936836693155217544) (lf 7822284257551779889168) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 108864469516324) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007711) (lf 7674647256766074994708) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 6442876952) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 1116992771199860790) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 6936777505910978658346) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 12282306695) (lf 9297996768450533867548) (lf 12282306695) (lf 12282306695)) (node (lf 14430036103) (lf 9150548947436481200212) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 1004423677142073424) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 963849490866044944) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477615) (lf 864783493874843688) (lf 4362477615) (lf 4362477615)) (node (lf 50033618231379) (lf 1004411577950584844) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147497) (lf 765688905688498188) (lf 8121147497) (lf 8121147497))) (node (node (lf 29139004465171) (lf 9150539902853831098384) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558569) (lf 9298239972726016966702) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967193) (lf 129749620351012) (lf 8120967193) (lf 8120967193)) (node (lf 1958079) (lf 891806189405683748) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 927847081589604376) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074909) (lf 9150666026733141884986) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1004411580903374904) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 891810587452260400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 927827291588378652) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 9298276037806919712880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991998988336) (lf 129757338239080) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 6862945479326081286160) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446953) (lf 8855392010868080934952) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092909203) (lf 1004410478975811604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315707) (lf 6936804511016068513804) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747794) (lf 963856087935844376) (lf 116558702747794) (lf 116558702747794)) (node (lf 94298575369917379513745432) (lf 1116998268757737524) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8191345281055680184474) (lf 1062972119015325738) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050817) (lf 129749620228132) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 113256140750872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 8043744292016778559552) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 1004411581171810364) (lf 1876165) (lf 1876165)) (node (lf 3391803) (lf 936852081955274800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128654538793098) (lf 783718697629237288) (lf 128654538793098) (lf 128654538793098)) (node (lf 61028331806791) (lf 860285394489851912) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990835) (lf 765686706665242632) (lf 1990835) (lf 1990835))) (node (node (lf 44533509398537) (lf 8855220860888101011472) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390676114) (lf 11677368366) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995510293) (lf 1062930883168428052) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067180253) (lf 1062930883167944724) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759285257) (lf 1116985074618007576) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1080983764853276724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983196) (lf 120959097602096) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3326221) (lf 1062957271447273508) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 131948912312344) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 136353267253326) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860028456) (lf 945863680263340100) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 990906273405468720) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 936852083566051388) (lf 1138823)) (node (lf 10805813393) (lf 10469408796) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 138554572243056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135039063399416036) (lf 1062958370959122502) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 136352529055840) (lf 11476770955) (lf 11476770955)) (node (lf 7315365925) (lf 7896026211044618059816) (lf 7315365925) (lf 7315365925)) (node (lf 53331750412305) (lf 1062954524547579912) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 8707529812508821061644) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 9150449830861283524624) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 927837187193028654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 111057050353700) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 864791188308672536) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 7822284280641524072506) (lf 4094124085) (lf 4094124085)) (node (lf 1827023) (lf 945860937054306354) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7231970447087142141994) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 15503646855) (lf 864776896805077020) (lf 15503646855) (lf 15503646855)) (node (lf 13356277897) (lf 1117009263874277460) (lf 13356277897) (lf 13356277897)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 1116971880478343184) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189333009) (lf 113260972589096) (lf 26941189333009) (lf 26941189333009)) (node (lf 63227757748243) (lf 105013292859412) (lf 63227757748243) (lf 63227757748243)) (node (lf 17249018041) (lf 8707628891700623392780) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801155093) (lf 9150566924451595370512) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136297) (lf 954863182198259764) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248956272664) (lf 105014769352746) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658067577) (lf 93465468026916) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 105559559241752) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 119859653066816) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 1004418177973239864) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 846777889042399280) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 8855392004271011168284) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 122607895044152) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837136) (lf 6789032397843495747592) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11745222795) (lf 7895963147455695224848) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 8855401018067335692328) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 909808494965243924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298289549712696230074) (lf 7674692288364302270476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1237015) (lf 1237015)) (node (lf 136902151184553) (lf 14630469684) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 105015977410608) (lf 1810525) (lf 1810525)) (node (lf 1157563659344281792) (lf 936849882931986468) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 116554675683352) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 9298122889031309770816) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 990896933999181884) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 936856480001851440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 107212047581200) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094042155) (lf 7822203205952626606120) (lf 4094042155) (lf 4094042155)) (node (lf 114912858300615) (lf 846751503112175624) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 864770297587728400) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 7822239238048180518958) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916741) (lf 12818186276) (lf 14295916741) (lf 14295916741)) (node (lf 17249050813) (lf 8707628896098669903892) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825475609) (lf 11677319192) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 6980100144) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490065) (lf 1062963868517138468) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 6420223628153316507676) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 14227865684) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 107764958167108) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 1062964968028782640) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 8707691962986127622194) (lf 155653)) (node (lf 1318945) (lf 756690505747988508) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 14362083414) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1062972120760156228) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 131954482479128) (lf 11342520453) (lf 11342520453)) (node (lf 7315218469) (lf 864783491727261736) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717255) (lf 1004411577682149384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582629) (lf 1062924286098276360) (lf 16980582629) (lf 16980582629))) (node (node (lf 114909770817677) (lf 7084369458605781860368) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538930286613) (lf 7600923345159537033262) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 105015708942372) (lf 14295802005) (lf 14295802005)) (node (lf 16980353213) (lf 891794094777827348) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107389979) (lf 1116988373152940056) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 9150449851752004452406) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763703452) (lf 1004403883919212594) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326229) (lf 846770192460939306) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3277145) (lf 936856481612562500) (lf 1597587)) (node (lf 352291) (lf 1134992876326256668) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 963883576398102606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 111057654505546) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624369291) (lf 79168327057424) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 8855274917277769089064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756624) (lf 122604942131212) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 9664462864) (lf 12013723795) (lf 12013723795)) (node (lf 16577388695) (lf 9298113871936450363438) (lf 16577388695) (lf 16577388695)) (node (lf 5839167513) (lf 122609640030244) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 1080963973643681816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 12483035194) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 122607492726834) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 846770195413827626) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 10000375941) (lf 10000375941)) (node (lf 126456052433030) (lf 116558702215196) (lf 126456052433030) (lf 126456052433030)) (node (lf 114362498449544) (lf 1080981565830070358) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129856913457) (lf 1062972121699680338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973579) (lf 85771570872336) (lf 1140973579) (lf 1140973579)) (node (lf 4362477609) (lf 131952670539816) (lf 4362477609) (lf 4362477609)) (node (lf 102158438020456222074355730) (lf 122605479002132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 891789696731316236) (lf 8255332443) (lf 8255332443))) (node (node (lf 83418980840614172431630340) (lf 9298275985030361579536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 954865381221548084) (lf 31339638497305) (lf 31339638497305)) (node (lf 50033349713947) (lf 891806191083634730) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034785) (lf 107756703318052) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 14227767320) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551351550138) (lf 8855365002464456196160) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 1062954527768805432) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 945857082320945200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 981870487116922908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 666607518017028104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663525072) (lf 765686706262540296) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 7600842263877932630150) (lf 783705503489703952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 1080956277062631464) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 945837291984273428) (lf 5704933397) (lf 5704933397)) (node (lf 14020102025499227422780) (lf 8707800028486463782924) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 837761893560287256) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 113256140750900) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 108858027065392) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 909830483788398628) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 117654187327512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9150666030031676768320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 1062954528037240892) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 936857579513495600) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3490127) (lf 936849884542795832) (lf 286727)) (node (lf 6509830173) (lf 95667980976156) (lf 6509830173) (lf 6509830173)) (node (lf 1459221260487139394) (lf 14630518874) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9224444023324234301610) (lf 945864779774967878) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 4094042149) (lf 963862685005807656) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125297862) (lf 945830694914506760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461781422292) (lf 8707709954294892953608) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 936828446616682632) (lf 8855274904083629555728) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363464596172608782372) (lf 9150449847353957941294) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7986667591) (lf 107764957872164) (lf 7986667591) (lf 7986667591)) (node (lf 1056863) (lf 990873288056373268) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 116553870114840) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 131953610063926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 882803389875388466) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 990885382684278826) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1062963868517335120) (lf 1409359877)) (node (lf 12282355881) (lf 9150404801462079504412) (lf 12282355881) (lf 12282355881)) (node (lf 15503843527) (lf 9298239990318203011150) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 945870277333106768) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 9663873040) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452239) (lf 7822284270745919422504) (lf 16040452239) (lf 16040452239)) (node (lf 16174948497) (lf 882810539720867852) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 990868890009763852) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 8855364976076177129488) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 1080959575597514798) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967253) (lf 12818645028) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 828755793682972708) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 12482723864) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 9150548933142830039098) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1004406083345154104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 828760191729549360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 131951865233436) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1135026961187078234) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 1062972122370768988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723147) (lf 6420223621556246741008) (lf 5301723147) (lf 5301723147)) (node (lf 7583834161) (lf 9150512894450206359592) (lf 7583834161) (lf 7583834161)) (node (lf 133605361361107) (lf 828743701672427540) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599003) (lf 990868890009862156) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670533) (lf 864776894657298456) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023593) (lf 963875879145439284) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 1004423674591936554) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657838145) (lf 115454224236580) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939732) (lf 16107044888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532543) (lf 954868680561950784) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1004410481660166204) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 882808885621522480) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167022219) (lf 1134992876326617116) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 105012487651336) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 936823494652755976) (lf 2023667) (lf 2023667))) (node (node (lf 26939175837705) (lf 95667175669776) (lf 26939175837705) (lf 26939175837705)) (node (lf 102266796662930) (lf 9298239969427482083368) (lf 102266796662930) (lf 102266796662930)) (node (lf 6241820741) (lf 105013293416468) (lf 6241820741) (lf 6241820741)) (node (lf 16980599021) (lf 846758097832935444) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677910037) (lf 963862685005709336) (lf 1677910037) (lf 1677910037)) (node (lf 94902964506261946789871642) (lf 116554675683380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 122609505796144) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 1062952873400696868) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 1080983764853276696) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 119860592590926) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040680) (lf 909834883244310596) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 936859778536783920) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8707746011679214305340) (lf 1138821)) (node (lf 4362346513) (lf 819740897712701468) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 16643981408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 108858631249990) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 1597536) (lf 5033517067) (lf 5033517067)) (node (lf 7315365937) (lf 7084369471799921393704) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092016033906830) (lf 105012488110088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554707312852) (lf 666609713886167052) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 1204243) (lf 7896071233846752313360) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570728470) (lf 131953073193006) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116066455) (lf 108858027065380) (lf 135804116066455) (lf 135804116066455)) (node (lf 909407) (lf 7674674278363839266836) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 131948911951896) (lf 14698111115) (lf 14698111115)) (node (lf 4362575931) (lf 9150666024534118629430) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 1004413779524010034) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 8707664936990316838954) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 15503646889) (lf 105563585773596) (lf 15503646889) (lf 15503646889)) (node (lf 127008023109831) (lf 981901273442500692) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 114356189388880) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 981863889643962384) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 8855301938875533361192) (lf 3288719377) (lf 3288719377)) (node (lf 47834460741651) (lf 1004418175020449804) (lf 47834460741651) (lf 47834460741651)) (node (lf 8658034793) (lf 6789167508031340363788) (lf 8658034793) (lf 8658034793))) (node (node (lf 46731190509587) (lf 963849491537641488) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 9298276001523035996206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956272724) (lf 129755190755364) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1827007) (lf 909820588183601188) (lf 1827007) (lf 1827007))) (node (node (lf 121506572230797) (lf 954868679756480536) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107765) (lf 113262583201856) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1004413779926663224) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 936846584397054000) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 7896161312436369653788) (lf 31339370061833) (lf 31339370061833)) (node (lf 12175328513094792527882) (lf 14965792804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991730552880) (lf 5460866824533992112136) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956871) (lf 7084306408210998558736) (lf 9731956871) (lf 9731956871)) (node (lf 62125695639569) (lf 9150539916047970631720) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206034056162730178) (lf 891817739512496148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558232961156) (lf 981870486713761816) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 13825065012) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 122607492284464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 846774590507466788) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1080977167783411736) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 963875879816708160) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1004413780195098684) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 990895278289027120) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128655344099466) (lf 7084333443002902364200) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929465414) (lf 801715506838388744) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 6936741458422261956616) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 9150368766067990708240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 954858784151732270) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330785989) (lf 1062972117538930708) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180221) (lf 765693303735009300) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677893641) (lf 1134999473395925016) (lf 1677893641) (lf 1677893641)) (node (lf 103916399648939) (lf 131948912312372) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 120952655151152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3375377) (lf 1062958370958917668) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 136347495694360) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 138552290541646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 114356189265968) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 8707800054874742849596) (lf 1204359)) (node (lf 12953329821) (lf 927827290380206108) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 1062972120894373958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 1117024662070427760) (lf 13624254603) (lf 13624254603)) (node (lf 7315169293) (lf 819747497601056808) (lf 7315169293) (lf 7315169293)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 765688905285795852) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 12416639127) (lf 8855364992568851546158) (lf 12416639127) (lf 12416639127)) (node (lf 1108007568553853078) (lf 122609103093796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 8117450179329202356244) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 12214255640) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 864793389479493690) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 1004418177570586674) (lf 6510321745) (lf 6510321745)) (node (lf 3522847) (lf 7305757423382114566186) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 100067236446342) (lf 8855301932278463594524) (lf 100067236446342) (lf 100067236446342)) (node (lf 14027382921) (lf 1135023662652194900) (lf 14027382921) (lf 14027382921)) (node (lf 16040911023) (lf 115461539561554) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798154) (lf 1134986279256260624) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020456222141603906) (lf 81370236092436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477880) (lf 801717702841729036) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 46732801187861) (lf 1080943082923098128) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 963870381587218484) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 860285396771553322) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 1062942977795899428) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 1080969471201902616) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 12885688384) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 1004423675531460664) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 882806686598234160) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 12416524425) (lf 9150539909450900865052) (lf 12416524425) (lf 12416524425)) (node (lf 120410416439435) (lf 122609103093823) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541484) (lf 6936606350433440595976) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706443) (lf 756683908678221840) (lf 13892706443) (lf 13892706443)) (node (lf 63225610002451) (lf 9150548923247225389096) (lf 63225610002451) (lf 63225610002451)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 846753702739410956) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1134992876326060056) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897448) (lf 786484) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 122608163455024) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 101162049536036) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 1080980466318344216) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 1958119) (lf 990895278490615868) (lf 1958119) (lf 1958119)) (node (lf 3408193) (lf 945863679390810160) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907719) (lf 1116999919636250640) (lf 9731907719) (lf 9731907719)) (node (lf 3288686605) (lf 783718700582027304) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967755) (lf 882810539452432392) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 9664102416) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834789) (lf 8855256906177794457646) (lf 33538661834789) (lf 33538661834789)) (node (lf 117112149942421) (lf 14965669924) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224653533) (lf 801722100888240148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410057) (lf 954858784151683096) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393259) (lf 7600923349557583544374) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 14966128688) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522833) (lf 1062964968028782628) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 756690502795198492) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 107759119622212) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 120953259130928) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 8707709977384637136946) (lf 548869)) (node (lf 2214830105) (lf 8855193845887406506012) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 1004413780866187334) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342585993) (lf 878307491728326696) (lf 11342585993) (lf 11342585993)) (node (lf 4093992973) (lf 11274715176) (lf 4093992973) (lf 4093992973)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582613) (lf 8707664918298619166728) (lf 16980582613) (lf 16980582613))) (node (node (lf 114909770817673) (lf 100065222246416) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638464533) (lf 7896071250339426730030) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 122607894986788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104127525053) (lf 909808493555744788) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361555) (lf 100059182432280) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 116560447045686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 860290894866645042) (lf 138553297944732) (lf 138553297944732)) (node (lf 3424537) (lf 882798990016774186) (lf 3424537) (lf 3424537)))) (node (node (node (lf 873778601320824964) (lf 3359067) (lf 8707800059272789360708) (lf 873778601320824964)) (node (lf 417827) (lf 7084369465202851627036) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 981897974907617358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 122609103339594) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 819734300642705424) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567662002190) (lf 9150422822457658785832) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 1004400582834143244) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 891789696731217932) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 963865984212058158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967255) (lf 120959097602084) (lf 8120967255) (lf 8120967255)) (node (lf 2056415) (lf 1062930883168501780) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 1116992771199516696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 136351925076026) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1062954527366152242) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 8707709972986590625834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 117658213859356) (lf 1384489) (lf 1384489)) (node (lf 13289160840) (lf 1117010363385905238) (lf 13289160840) (lf 13289160840)) (node (lf 62129722695761) (lf 120953259155548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 7822122127965194256400) (lf 1140973575) (lf 1140973575)) (node (lf 3288670225) (lf 136350717116456) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 860285395295158292) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255135803) (lf 909804095509233676) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 756690501989793816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 102261024309300) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 1004411579963850794) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 108856349163556) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730829) (lf 14362001432) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 9150512907644345892928) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1062972119954849848) (lf 7047258149) (lf 7047258149)) (node (lf 3408183) (lf 990893079265738800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9150566931048665137180) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053955576127045770) (lf 105012487553032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 74770012209160) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 6715398548333900709904) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 1116985074618466344) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 1062926485121990668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 864783491727163416) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261800) (lf 1080977167783411764) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605853) (lf 122608834625584) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 936852081955274788) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1080981565829988376) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 9298276011418640646208) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 891820491177246788) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 945864778902454320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 8707800052675719594040) (lf 155659)) (node (lf 2214797329) (lf 7822203199355556839452) (lf 2214797329) (lf 2214797329)) (node (lf 1459212463387459588) (lf 136354072559706) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 1004418178912763974) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 14362001443) (lf 1812045835) (lf 1812045835)) (node (lf 3288637453) (lf 92365419610152) (lf 3288637453) (lf 3288637453)) (node (lf 8191291231262545068174) (lf 1004418174752014344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138555110080740) (lf 936823496263729160) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 936836693155233932) (lf 9150422809263519252496) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 107758515421220) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 81370840170516) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 117653515960344) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 136351656640566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004410480989077554) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 93465468076074) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 11745435783) (lf 7084387479601361141788) (lf 11745435783) (lf 11745435783)) (node (lf 13893165191) (lf 963886874932985940) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 1004418179583852624) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 927820693310210064) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 7896071247040891846696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 1004410478438940684) (lf 131955422773392) (lf 131955422773392)) (node (lf 9150697582724241866934) (lf 76972793561100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 9150512881256066826256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 1116988373153349678) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256153) (lf 6980100132) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 846770192460890148) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186389) (lf 963872580610506776) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389140541) (lf 1116994970223116346) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1004410481391730744) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 846774590507466800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 136349911810076) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 1117024657037197408) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991999184976) (lf 129755190755432) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723143) (lf 756683905725431824) (lf 5301723143) (lf 5301723143)) (node (lf 7583703057) (lf 7896161319033439420456) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 882810540257738772) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980598971) (lf 76972793659404) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 10469212184) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 105559559241780) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 105014769811498) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 120952453464100) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 16643981336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 8855392024062220468288) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 891817742196850748) (lf 1941733) (lf 1941733)) (node (lf 3309881) (lf 891816085010481200) (lf 3309881) (lf 3309881)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266259726474) (lf 9150666010240467468316) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535523139655) (lf 74773166424072) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056435) (lf 74773770305544) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 7895990169053459496976) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390700723) (lf 9298275998224501112872) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241820693) (lf 81370840555540) (lf 6241820693) (lf 6241820693)) (node (lf 16980599005) (lf 882786895388770324) (lf 16980599005) (lf 16980599005))) (node (node (lf 3825410071) (lf 92365419511832) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 1080980466318344244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 115455096930352) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 990899676335603748) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 1117012562409111576) (lf 1826977) (lf 1826977)) (node (lf 141300197728417) (lf 13825212494) (lf 141300197728417) (lf 141300197728417)) (node (lf 13282196222757368004648) (lf 1004413780731969604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 1062960569982206000) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8707755018878469062716) (lf 1204357)) (node (lf 6509830161) (lf 837755296490618908) (lf 6509830161) (lf 6509830161)) (node (lf 15369674949) (lf 16912449632) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091627) (lf 122608834904134) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 7315267597) (lf 100066832859176) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 74773770788872) (lf 1712209) (lf 1712209)) (node (lf 138555109966036) (lf 7231790286609372577804) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 3422724115) (lf 864770299735310352) (lf 3422724115) (lf 3422724115)) (node (lf 12416639155) (lf 136351119769646) (lf 12416639155) (lf 12416639155)) (node (lf 1108007568553951430) (lf 122608834625572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 136347495333912) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 105565599039546) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 936846585403932722) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 6936804527508742930474) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 12282355847) (lf 7600923335263932383260) (lf 12282355847) (lf 12282355847)) (node (lf 8486466157489704943750) (lf 9298140914424935563348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 122609505992784) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 79171279847440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 9150449844055423057960) (lf 7583703087) (lf 7583703087)) (node (lf 63228026216531) (lf 122604942589964) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121032761) (lf 6936741460621285212172) (lf 8121032761) (lf 8121032761))) (node (node (lf 29139004497941) (lf 8855401004873196158992) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 864791188308672564) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054145634328) (lf 129749620613156) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445859000902036996286) (lf 936842186350477348) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 963875879145439256) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 116561118134336) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 1004417078461595704) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 97863514603568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (node (lf 57728186064937) (lf 8043735265026314502172) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175328519691862294538) (lf 122606955520042) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107217) (lf 630578717038575624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446929) (lf 8043744278822639026216) (lf 62126769446929) (lf 62126769446929)) (node (lf 8043744303020015894674) (lf 891794096455729172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 7305757406889440149516) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848892909928580) (lf 85768349646872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 14227767348) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 105015708942384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 1062947375842476068) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 963886874261880856) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 8855401031261475225664) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 945860937725395004) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 103361072824368) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421958) (lf 3506559) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053944579064422538) (lf 95668786282536) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 100949364644900102929465358) (lf 860288693024784392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 8707628889501600137224) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 9297942718657935556624) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538930286643) (lf 95663954493486) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832804051) (lf 105014769303588) (lf 14832804051) (lf 14832804051)) (node (lf 17249050861) (lf 6789167512429386874900) (lf 17249050861) (lf 17249050861))) (node (node (lf 3825410069) (lf 95661001654296) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 102266795671606) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441811996) (lf 122610311200816) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3408145) (lf 1062960569982205988) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 138546787385368) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 117661971955796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1062963868517138480) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 8707809062073997606972) (lf 1597575)) (node (lf 12953329809) (lf 981870486713958428) (lf 12953329809) (lf 12953329809)) (node (lf 47834057990151) (lf 954876377143345230) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957302051044) (lf 1004417079669555274) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476787339) (lf 702640708586242064) (lf 11476787339) (lf 11476787339)) (node (lf 7315365901) (lf 9150404808059149271080) (lf 7315365901) (lf 7315365901)) (node (lf 62128917192721) (lf 122604942032908) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 76969035464716) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (node (lf 16577405111) (lf 7896161322331974303790) (lf 16577405111) (lf 16577405111)) (node (lf 9076798001593970114710) (lf 114355585286180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 8707754996888236507156) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 954863182198259736) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9150449853951027707962) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 1004423675128807474) (lf 6510321697) (lf 6510321697)) (node (lf 3178789) (lf 7453331375972059414570) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 126456052433064) (lf 9150449837458353291292) (lf 126456052433064) (lf 126456052433064)) (node (lf 14027366537) (lf 9150666041026793046100) (lf 14027366537) (lf 14027366537)) (node (lf 16040714415) (lf 115455701016658) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771370446980) (lf 6198808649475800924176) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622097) (lf 117659019165736) (lf 35737416622097) (lf 35737416622097)) (node (lf 102157552558725185994768402) (lf 122605478903828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056315) (lf 828739301008605196) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 1116971880478933008) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 100062001020980) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398278219) (lf 860290894329774122) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 97859890708516) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 1116998268757737496) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 131954281152576) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768121016514) (lf 105015709335608) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326259) (lf 891813885987192880) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 12349415560) (lf 9298113862040845713436) (lf 12349415560) (lf 12349415560)) (node (lf 129206509461643) (lf 14966128703) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507124990160) (lf 8707493781512778776584) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11745222791) (lf 8855193839290336739344) (lf 11745222791) (lf 11745222791)) (node (lf 63225878437907) (lf 9298122875837170237480) (lf 63225878437907) (lf 63225878437907)) (node (lf 1744981) (lf 936830092729516052) (lf 1744981) (lf 1744981)) (node (lf 68726792364093) (lf 8707709956493916209164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 783718697226534936) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 16107044916) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 107764957872176) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 1062950674377408548) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 1117009263874179096) (lf 778267) (lf 778267)) (node (lf 35738222010417) (lf 1080969471202164800) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781959) (lf 1004423675799896124) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 990899676335603760) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342520455) (lf 107213658325016) (lf 11342520455) (lf 11342520455)) (node (lf 7315267627) (lf 8855220874082240544808) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300559) (lf 882780300131205128) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582643) (lf 936823494652854280) (lf 16980582643) (lf 16980582643))) (node (node (lf 114908697059465) (lf 954842291477315600) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 7822257252446690033710) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295916693) (lf 105015306240036) (lf 14295916693) (lf 14295916693)) (node (lf 141304224653501) (lf 828743699055116308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84626873552489231146975240) (lf 963865983540641816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 7822284278442500816950) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 129749620613168) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195157) (lf 1062970465587003428) (lf 3195157) (lf 3195157))) (node (node (lf 1564815) (lf 7084306414808068325404) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 136353669906516) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 122608700686404) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 1062970465587003440) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10148af513b881244ea87cc21d21f1423e2cc908ea1270f64849506f809241ba8c0c6350cc545fe088917d80c209028bdc0ab0211217601f80888f0f21743c342af847a090c2ee82aea2f34194223517786ce3d028bac12302ad45ce01d8412a2e3051c88284128f9321743e4516f80c2080a8b6c6350cb945ae10e83f6a2d301848ae8240a2cf174420d51658c2e18642df516380ba01a422351618e6e0ab4101515f80d2178c21b515d81be036c013441387f6104a8adcf0d1faa06747665159858e0b2448c44d9881213628abc19501a6080a8aac20d1076069c3cac7e70f29454e367838893cb14c4296852313c9266e318862f0b7d0cee19d899b12ce0cdc4b1499b869e0cf454a433b86a20cec1a6899aa2a301740208088a28b0fec01d8145220a104a26cc67d09b12e165c29144a29f1664832913d0d52147226cc12d09b145363a890b3227216fa8a5c447089611ec21b5149880e182c2df438b87ae0e2a8a3c05d01112e165c2834b066a2a7a5c2cab706722e128a2c9a712e60ccc4df51438246136a8a0d139227944fe00e8088a27b0174121513b8b2e166426a51398bc2177439b42e1844e0b8289bc2c3161944d614a829f1d3d44ce204812309b144c6367838aa1671d44859512f8ea60fd2896c40909b144ae2ec80530bde01d483cc8470edf20b43b747b1a0f21ec2894c0c9054d0e361eb838ca24f0f5c367838ca24b062c0e751238c16029c13a512187aa08741f8428985123aec75b827f1dbd3aee819827b1d750a267598ec105123b4288fc5c50bdd447631e86390b7d446e2858538881f0fec20751198896111c2408436a22f0cbc88ac331139d2d0e2e28412966f3bfc0ba8e7a932f41744cb8b53166e0d3c5a14b53866a0cf45a94997a0ba265c4c383371311444e39191118e321af2887c73d0dc944361eb866f0ce60e3a20ac0370829442e1eb866f0ce60e22884c6910ce2141a20ac5c908291fc641687f08f0720b43c151078b9e1c0c34751058fe61e163ec8784a20716dc2dc86daa0cb178c8325101827a069a87fc7530e1143f631583d305860324152485190ca219c42850fb81ae043a87cc3c121ef1d4c1fb43e78e7e0f3410c83af07cd43d631586130ca543ce3a083e4a1e3163c3a4849f0b4143be10f83f6a1db0fec2e48410a1d7432c3a78736a1d310142cd8599086d1eee42f87ba8227184c60b410d822607ac08642bd857a0b4c47550e781b2042a872c12d09b90c4e1e88312a1c71dac3f550e18a42437e29489c4a1730f3485c50dd8062104286dc40500c6038c21b50c1880a166c86050d9862e4192174c02720d60ba419350d7813a119286ac5990c4a009c0c38202923b127c24c891ca1a71f6c868c86f0f61433e418878d90ce1e32866d079100d432e36586c90b7d432610f80d7022103063018640817b02f400a80c0a18f027423343f987aa1d5c1ab83f8a18b0f541fc50858b36038c84250c3813a11a2248c405092243060348436a17f1b442668554a17b163c10c90b90b4242ee3f18837907220da85cc21907d142de0229087004d42d6363818506e142ce3178736a16319f409682f0a15f035c856c21f0211074e29f8c0283a307440f381d2a1570d2c19c8b7aa153171c11550a780e61e843b5c8610ed54296022814ea14701140e0814ea1431b3c39b509f81ce02ea84ec75f0fd1426e05b81ad036e080a84cc37b0405212e42d884aa12f06f408080b6a12b06cc10150938d5a05a419348019002217c3f450918cf61b64179508f8d5a05a428d477781ee219443387768f47051c3c0c7a3109a1e02846c6330cc10566366855482a7056400b81529cbf4234148828f1cbd423672b82971ce1422e04d80b6a113101c8444665a10e053a32fc65f0e3a1992844c60b014e119a843c11f023a080a840c5150d5d41c6075802f005a3bac8409070a10b18fc248508387b60aba840c02920dd41fe2cd863f092941ce0338026800f001c0019072a0fb1894101507b8b3612423fec82d0ff941e6437884e8feb217c400475f8ebe1fd2837c40320dd1ea642f87a8903b1fdc40147658eca207283bc0070002210e2ec84248ec71d8c42147f78ec61fda83ac4391d8941ce2fa8454a0e300c40178f44a0df174c282841aa0db20d43bcc8550ef118960b18167004d188631285b10c4141ae0b28161004d41a62cb80d901aa009c26785550aa6181c23343f787aa0fda833c6cd031a1552832c0690485418e1dd821d07ed07860f081dd0d860dcc37390618fa221bc431505f879a0f9a34bc12105e1020603d8081004d1a4634b85b30d21417682e905f06920cc44cd505fa0ba2e1419789bea0bb0d0c1958341134d416e82c8eb3053a3e4282cc291051e09e475d50579d3e3d4c1458f28a0ab0aa413750538a5e14b429089e897370e6c5cd50518c9a192c809504f8242413633982f0a09707a40f881cea093273c60a85291811411e0f581f3039d411618b8360a08716e41738244a0831adc0be89cea07f1c8438c818b071540f681e864b0c8e3f5a81ecfd90c9a408a81dc06100ca080a81cc2c105ae23d281bc047083540d602281569e4b138c2768f249cc30fec278840e9cab40d472a802b005e3a4a72ad0351cc200d472a5035805a00cc01c8e56a0670a7c14a82891d6540c6144829505363ca2817c21907c9) (ReplayFast.packedGroup 6 0x1b923e6c593079e1a6c16d83130f9a21c20f0c26303c146c639f91b0a47f08bc11b83628f67098c87e87b306e548f613190fca47719cc8835239a10a448c8c35237832a155a91ac01d029d48ce3cc880ea4630644101522f80d603da3d9c7d30f65425e30982cf093e1cfc8789157106a1c4484b522d83e6155a915c4c7211d461e0719186a4531dcc3f952278bde48963b187eaa447011c8b351f187ae47c2910c0412252009a90fd129011148760f98110a32f08648cb521b8242055290cc5b10b761a4a435c27304de182c435442f885e124a90bc42b088120a64148830a42b1e4c3f15213819603d2908c635241f1d44331520da39e104a905c6292413032c87a52079fee0a6c7a55205846e0b9401350ef8eb243ba901c18703120202900c0b521a947660c091d8a3ff061c0c48026a3fb063c10151d9874a47628fdc21f21ed47e619082f0a3ef062c89351e7830e052c0e647798c560324417883521a21de442990fd23ce03d28fac71b0e461c228f9c6a50e6d47c6369838b0cef19dc39b51ef843a47b63ac83f6a3d718b415251e9843a44928f3c28b0ca547962f791e38ec61e828f0c4c70aaa1c8c28d51df819218ac87a51dd8cda1a4a8edc56d0e7e16828ecc6c306e5475e30082709d730a3c75c51d58eb2198a8e9d05f0dce474642687dca2af1d248ab90f0a39b02bc8e651cf8f4e1fca8e6c2cf0192098c07a90fd0eeb43443ba51cb81a211e28e4c56d2319471e36c8558a31b083424f82cf015e43c48c6883503ba1de407a51c58ab2155c263858aa387127c16b9196a32b18a48ca51c19d563ae413c8ec8a37f0afc06491baa37b011405c51bba0be468407a51b98fca194a435c1970aad1e563ca886aa36f021c08651b581b204428d9c05d048146c68ab85a0a35f468482f51ad831a155a8cdc1f302154636106919a90f31b0c43c862b04c6213c86887d1231a0a920f0c6c30dce078443190d1054946ae0cb86d90aad46a6215848ea34f10ac249872b0a39469610591a38e96417a8d0c77b0fc5467e06b9082a33b1d3482f519ba1e2433c0d4519981ae46228cbc74d20be42ee85d85a0a32b032c23b5193813a02fa8c8c6cd0aad1f963f28858a31f1e243f1518d83ba0dca8c5c6290ca9215e2d0883710ad462631a9082a30f18fc84151858c5a0a9a879d0f30ca91e4607c87790f2145863b287eea2b31b042a351578dce452e4268830a26b43c483680f6a253016402d8202a1eb03d432990f38efa216286ec6330925430605b90bd80360222859c42b0a3942a630980af1da1426e256865ea12f214c3295069825a19f4179502f802600740ab4ebb81a641a2730c3db22c12e16022909a96a7101c8a542e987b20ba25a1c2931d7521e639e90f490ef0f3485e4875858a4562439c59722ad21be0188b4290cf1b2c8594865853644d21e9c3d3225121861978b5286770cec5c242bd85aa0af242fc3cd21e5216e2cc90c090ab0fec86e484387fa210a41cc223215120b601f909687d30f341f442a587a60a92132c22504c911661ff84588b43163c2d0442187fa1082213c3fd084d0c561e88314854f0f4c153445587fe1152188c3d106210dbe1e7836e8457088c11542e3844e0b8a406c3cd205d0f961e683e487c70f341f143e1879a0f82208c3fb08211f9e01d8e60881b0fec20644c188021302211c3fd084510961fe842488530ff421444bd880212f2262c401098912fe20084be88ef165423b47998fce1e623f2c7e70fc91f363f387cc8efb1f9c3be41e5907207923c9c8390f251f6641c880c8ef720e43bd478990721e22008c7d900211ee63ec87b88f4f1f643d347738fb21dca3b8c7d90ee11efe3ec87be902f20b440b481f905a207a429c85510a5202e42a880a8f5f21543d7484d90ce2192414c86710511f4e43387d28f87219c3e147ad90ce1eb23cec86f0f391d9e4378766904f21bc413480790de201a3e8c86f0fa11f1643787c4905721344154825909a209240ac85b1029201642d880490472184411481390c2204a2d6c85f0b591d7642f875c9033217c40c471790ea1c5a438c8790e2d21b64388716907f21dc38b483d90e61c5a3cec86d0e2d16b641e85ac8f3720fc2d641e58f3607923ccc79d03c91e5e3cc81e48ecf1e5c0f240118ece00423b0c76100211d763ae801086db0f3c1b64371879e0dc21b9c3cf06e5151e2c8854688eb165423a44798b2a11e2229c3ff08a5115e1ff845688a30ffc22844c38802130a792c4f11e49459e2019166a2a70f5c8a941598b2e0562897c3d5225d40de2019036a2630f5c89851438812450a86cc5e321b143c610b90f0a1731d3485c50fb843e43ea86bc40721ad439633e90e4a187101c86150b5879e42d2863c407218d42fe2cb90bea0cf15f483344958b3612528c1c407206d15462cb85508837100c20d446b880e11aa232c40708c9118e2038462891f166c247448d8b361232249c59b0925135620484d4871f0f5c1c7438987ae0e221c3c3d7070d415604f905489bb102426e44d78812135a28fc5990a3d14762cc851c8a37166428d432787b20c9a831c3d720c510de202843688cf101c2334469880e11a226dc40909b5145e2cc85168a33166428c43f387aa0fca1fac3d507e90fc61ea83f08ab3165c2ac45558b2e15522a9c5970aa5155e2cb8556a2bf)) (q (ReplayFast.packedGroup 6 0x4c00b8049008609146318c810b7244b4645850b09ca2fda430c3d907b6218412285d50b7208f439792f903f614743b68c7319871ac463bcba3180a49c44e34c738e5e4be40fd851d0e4231cc12e86bd209131ce12383d707b23254661800118ce171c2f7884920de0bbc3d38c6318e60c0441c48618eda013402e886118ee4ac4661d2f9190232542ec824718ce171c2f788410ebe13ec661842698ef1db497c8c810e5e07ec28e8c7709f6271c661c50b191531de29591e490c3325439083d90e5e0f5435e8c770d6e21825c4c5c704a20c1c6cd48818bf211523b6c76d171121864e78861171d1db683792af198622043b64cc3805e00b465d4881a5f20f641ed83d5048e4c1411e8175002626c44ce841b06664ac427d8db08edb4be4663850b00a614241ec83db07aa22046768cbb0bb2171c6a7852b02fa14942f78ccb108e1dbc039835d06c21db46618b11057e2eda6a7d3032256148c4e2488180a60ff41eb83d907b60f540ba89b1135a25ec4ce888100ea1dac3d08d831b42045c3b08263011609bc6a74d839b06348433884fb225a364600b841a9b070f641ea85c7107244ac1a182db0d620d846c14cc799aa344c6c881750602262a5d1c5092092149c29589ca97130f5c1ec83db17122e8c20d8013002e09142dc82f497471cbc97c81fb0a3a271c1eb83d923ca302434082ee97131cbc97c81fb0a3a271c0ba872f25f207ec28e83d917120f5c5d1906f16b20b6c66351e58e5e4be40fd851d0a663012671c4270b5213023b6c053048e137c1eb83d90d621a0427d82ef0eda33b46718cc70bb2142c08d866b084e130471ec7650ff536e62e38d9ba3ca20e23b6c02d00a605d403a876d104a446c71e8d9b259634826d8cdb10a1636e249ac52b0a6624d249cc939117614a449f530599da094c65d530380a6176403a87690ebe109c28584fb19c54c06453833711554bfe1378d3c9b7f0d746df52fd84e234f297dc17500e94b2e08b830125954be61ec83db25ef178c0348244a5eb00e4183817325954bce2db92f180360912977c5ff21854bb600d80b8a5d7176421052e98a92430a972c5d325c94b9e338868ca5cb140481b52e38bfe186a970c4ab02214b7e48d82b516194b761eb83db25994b6e1eb83db23ad4b660e083c2a5af2d4415f8af8a5ab140c0e18152a5a700840aa52d18f4a1fc420852cf838640d2512c6710e021a5250bca19142e0e6451252cd813609ba965c1450f0220e2964c5d900a6109a963c039258b05143c0822aa5871c8439786bca583176488f52bf8cd6046c26052bd80824aee27f92b9824605524c8c9931322157c4cc52b78ba64ad6021841aa5671c0c1e251438ce2450a958c3d907aa0d72957c3d707b24ab633982eea5570f641ed92a980ba08f2927c62b249d437625590dc90bf0eac42f52a78f8a1f6a952c74b042a0b5c8dd52a38eaa197233bc67b0ced1b9e36186e6a5431a0c345911ca45f19249178446a53f180430d529d895e112a94dc71b0e561972920c55f0d821cfc10691db076e4902839c203024e41ca94cc1970db2155294bc0d301aa009a8d0d1a107d1484e39f855f0b411a6e10b849b2425057e34d815f06294a5610f929186b64a42436c7d310d93a468008e9104963e02127c24f1ea14a4e2e68412a5231d5c8624f5d8abe303a744ce8904ae09247c04e899ea609448004e699cd23a247ae824b1f913a2612c82531e8139a673d8e89049a39a2947cbf50932306a946c6250a394a2e00980bea16f026c85b52898ace159461e5287867a057434c8314a50b4a1414e82971ea14a1676782911d5d4a0e9418ebf05223a82941c29d052e3d02940ced5051e3d7a93fcf8120020a3c77341138226304a93ec4f70ab149ee2958531185d496e0c083a50d86496a93cc1690405462e2f4918aa4ef184c375527582d2147a939c55f12b946c636091b0a4e314cc82441278256049c1014f7f852e3dfa937c4c70a2d49b64e8856d129d49ae009801b017d49a610883ab0e820d041f2526787ae062c101442f81c218cc217526583160e32931c7190cc547e682191f898571d2430986c10abe1b9a614cc29189e250424d8c2a9853498c24f849d1851498e49f8499125d498631f80e30925497e1418cfaa4bb3d0c76082831f09489e04d87aa8f5f489c20847ab8c0209ca152c62b072a098c15087ab0f5e43443f082a503ae468a8fbc3bf23ed467610c919ca4b71f441b9524da49a24a292ac18b2261493660a849f1831482e2828692a20319cc349506d8306159488047b38d8e1eca3cbd1db20da03d23c8c749042e482a3c7c03f016d1e2e263851a81d71e440d240e983020f3c10480eb034a03a407687970f0e05fa075c78f0f161e1c3b380eb02fd4926924819105d942a68548c19249a2f02929c5cf0d1d4926858924905dd493692983bb182a49342ad855f0ad2303c92a8bfea4b3182413a525784523d4a929cba7249a156c36e8c15093e157c2b48c0f17fe063416786210c2621e47fb8b17095e461c89192530aa549560c683f70e321554929c4c7209142a68548928a4a3069c0ed817ea153306436e80bd0c420b3c8548a4ea49f0b0c329524da12e3052925cc150ada293a924c67b0aa920d64058834a16b0b6c85a47cd82be1f32923c12105d949160b4851ca48715a484b5241a296) (ReplayFast.packedGroup 6 0x4c360a984ff22be39042858e16a3d703448f551d3a20a0502411c53710461faa690c599180921b6363886d216932ae2cc89c698c30ebc8e9485f84321d34360855f0756217c8e886e48f4f16642cd860f196e1714990931926464c3435886b5262a104c3f987a7193e08ac6558c6119661fcc3b88d209957173c0209327194e0bf46558703220e16ec31153278b9e07bc0fb81210ce644040a791070a06073a690cd2105ed4c369909323263232dc2e2930ca647137c271931d19694c6698c8cb6a61b4c3442387f1262a104a990cc9d196e13c499086b10076171420987eb0ec64c649865321993a4c849918b60a643327401d85c509e2104c3f98785193a4c849939323a64632ac8838673194e0c0464f53278b32051429993258a562dc2991cc9d0612327a990c5990b2e045408c8117196a329c33e84dca63b16642cb931ca27719c489d531f8392160a98ec12309ad4c6e20490e4a633327c1268ca4a62f1c1c0e28584a4130c3c1704d218fd61d8c3f987710fd21d7c2ec8d211bce014c2f680730c520b3c1079208a62b00f464f53138b2e166c988c5ff08c54c3e2cb87070b014c362cc859b258232ce8af8cb294bf297c2af8a56a4e71b640cb838ca3a71d0436091d292af129c249495592aa49cc4ab530b8eaa1af2850c75121414c262069307a44a17b28cdc1e72335410e18b904305e14c1649a8938a6070c5c1224d278126349a979c60125e54bfe71e84bca5fb0c5c1c552d18962156c96852f386ea09d296cc6cd0aa14b462a892c38a7e2fe2959c6010c4549d6300861ea41b17fc23351e58a662fea83bc273209316dc1204e4f8c1611a270cc18d0ab1380684782f09bf7024c2fa84549bcf176402984249a1b17646864de1862e090a6edc5d90bdd375e18b82f09b9f1ab493a4dc9886e017c2254dc5804202fa6dfd161082536c601e92929b571a1c1b04da787ae0f549594da1807e02fa261c11b0cd6130a6cdc701144b173c34a47bf8bfe188a3cdc5cf14490b8e17187bf0f35362e3dd82e08d1b16c42dd868c9b0f005c01080ba9b07006c05d4d79802e353e01080b89a7b104c8b084c09a5b483441c4d278a7e115a690c5d900a617b4039849d084934360298d0c9a331764689c64d0bd934362378424903b05dc0a2400788de001c40e90769a0b0ad41658b0a99ff17642f6492d88de24b2676c663021e1934078892c99ab0b0c16b8978999f19c48964ccb8a0a0552663c6710b7d32ee0e080be996300c420990e300e5218601e8860992b16dc3114c8b87ae0f641ed827125e609ba3b6c76f05ed09de3b682771916171c2e28d0c991737ec2e68d2c84ef1db413b4c7d8b6e186a63cc6430bd931b62ff90c698d7173c380868c84ef4be413b8c6d088d09de13b92c307b20f544cb83611a090bde029807484ef09dc17b8c6b00d64be42234c6b98d6173c64a8c8b1af21c0c1468de098d731e43fe825118d531e663c87031b920a346af4c799bf64be46f385cf191631f40178c7899171c841ec872f07b6017463682450b721af43474c798bb2173c129822b0f421d8c2f685ef0c861ac4633c61b16ef16ec34742f787ae0f5495782f71a1a362c17e92b31b910bde5bb92af19fe0bdc68283d707aa319c65d82ff18f1319e2e792f91a2631b46338053006234b42ec81fb0e5e147464587011a4e13b420987e90ebe109c2858d21195b19c464dc12309fe44b2645d2f91a2631b46338053006234b42ec8cad19361fa427f875f1a42142c21342f787ae0f5417b8c79a56634225bbc3d707aa2ddc17e82f918d6173c64583c518f132b664d84df0825326e1ec83db0d2a16e41228c81802600740aa4c79807a4be46f08dcf1b5631b463c8c810826137c27186950ce2375a645c03d25f21c0c3808de11b9e36ac6ed84ed0826320463c8c6d84ba4aaa635c2472556091c1ec83d51b7e09341298c6c96ef4abc1eb83d525b634f414092b31b0d2186906822a8ffb00f42fbd2d1045509de13b83d707b64abc67f8da70bee16dc14292fc8bef0f5c1ec83db048a006c14292fe85bf0bbc17685b9003a091213bc2771a5a393c1488d7884ef09dc16f85f71c020a446af45f7a5f200f42fb8c9b1c324aac12e82471b8a0be441c87a10ec61adc96045f78ffa31cc2fb828518d517de1ec83db00ba09142db85f68ffb1ca41eb873307b20f6c2fb85b70c1a091400d826e8bef0f5c1ed8291050a09c469d42df8e661c841ed83d51a6a197467d864905bb2efc1598b1484ef4be41eb83d907b61ff41238253047a08fc6868d131a6a013400d85b70baa00c413b8cf705ba3464233846d10861d7c3f4885485bb17dc1fd822707ae0f6404a84110fd216b43ae82df05ba2dda3fed2f907ae0f543fe8de71a26386401e84110fe61e9c41c830105fa0a7466a8dcf25b232c23fec8611a1a00c42ec80530ffa211c2f784110fd21fcc3af8771084e14ac03a47fd8062176402987fd0ede1fc421380750a4a104a430c5d900a600bc6458e0110c20f5c1ea883906020bf46678dc907860a740e08cac99172154640c02f0bb2014c1ec83d50fe61fac3b887a70ec601cc41c85ed0bde0be416786b106c2355a639c3d707b6182c053827698c719242f648618f3e1e943d0875f0ede1d8c21380750a5617ba3b6c5d30eda218439792f903f614741ec83db0836))) (q (q (ReplayFast.packedGroup 6 0x9346b14a1fa2be111a2bac0e70c8612ba2a2c04922cd12e62cc859b0bb2457c70944b7819a151452b906f143e15d46fc8037019a171489d8e3b01260ffc2cc85970b3630ec5fb8bf917d2222c20984b70972113c3f4875d0b5a013420f8c98987744ec2718e3a8aeb287c3938c5f0b8a326c276913b015615d461d8e449937139c9684c5fa27602ac39381ef03ee165c6fa853f25a230342b4856b182229240e787031c0a0a746884a1fa27602ac7108e231bde139c50f8e2b187707bc0fb859717f22fec2af85611802291438181ce94af44ec05581ef03ee165c6758cdd0396339c29f8c3b09c2295a61dccdd19d644ec673853f0e4e4b442cb856b1819224e1268cc48a8b151465f828f1989130e29f84c28aeb00dc20987e90fea224a2a2c0cd09be141427f85450aea30ec62f4c998baa43a47094c5f850634aa61dc0cd09be141427f85450aea30ec1418d1c987730ec1418d10987717e42e2803708261fa43fa8d271a4a09e46b8488f82420bca2bac5990b36350c6a48d4b1a9a171401b853f08261fa43fa88191a4e16ac25e850b22be351a2a2c4ff0a0a137c2cc85970a8a223c61d8df51bde15d46fc4c3b98760a746954c3b87f610543f487f51126287e14e8d1c912717d4693829d1a49223e2cc85971c56393472285758a7e300c60685291391151627f850509be02ac06681ef03ee165c2a28d111a56349468e85c5006e104c29f87e90fde206441584c31a0619cc09082f306ea073c68581a30aea0ed450f4545819a137c28284ff0a891b7e6ea82fd1b6a3654334c317209d151601a85c70b32166c14c85451b9a377c6ec8dd50a7e104c3f487f51032349c2d584bd0a1615de8af8dd28a8b173c259c703256503360668c9b196d11c62cb859b21ad033633484711c9215dc36f8d210b36165c86b8e270afe30ec6ff850319e200ec27b8e4109be12cc62f85990b1a49ec6018c0b111e2fac3f4854501991b7e2cd85970cd211c472490d71c4e12cc2818cf102ea326461d8dff007613dc72083fb09be14a428593311c2e394c02f90e90b9217d42ea8413112630343f484b70b5915de33484b30aee1a1c5d193368aef11c46be8e4888e319a426f85970b3649ec3f4881908e215dc6e184ff008a39042858e172656053a2bbc4b308e214a493d87ef10561fcc3c2855b187637fc33484df0b32165c0cd85710aee1b7c6788507007610248728da5022e051c1808d308dbf19a42cb84ff038239046f1853f0dbe389c9778e5288e349ec3f488190fea19a426f85971b8613fc0228e4108e2053c0e0933b25de389c29f84bf097a003c2d5845688e319a427f8e4109be04540908470a677394c2ad87270e3e16646f187090dbe302a93dcc3b1bfe19a426f840f007a34c26e1c5970ab630ec33485070b3219c426e801d096633c40ba8c99007e05dc6e1927b02060974044527b987638de2cc859b22be110261dc66909f63904259850519e205d464c843b1c2e142c2808e490b3210fc71b88718b3a3012334c6691bfe174c837841b008e21c2619cc2f0b3230cc2948c3a985f1664299927a90e332dc6178de322763904259859903de07dc67881c9033a1394438531fa5ca07bc0fb859720de4c7a617d33b1c9219a46ff8c2f20de33c2617c6691bfe44ec72084b30b3213a40ba8c990876385c21f850b1c6e1674617533b8b2e295638285808cd344ec72084e30cd121c652a852914b119a699d8bfa88e3369433584c0819b1b0439f852904262064200811902da130406686690f3220ec438847124254cee2598529267316645fb53378b3249c4602533580be43a26c8c5b31b214cce27d913aa663173c398871f1c82141c28587011c2e017c87485b7087a198c30d4c958b5e3252996c59d08de2fba993c7010b2e140c2c0530f83de07dc2cb8583261e0722986c5990b2e166c2328463004216ec26e4d7d8b2e161a655c5970b36029c305846a93ef1c142c249ef8066046420084eb23a61052259c4b30dba27bc2cb85810b0e137c0cd85010a0613dc6ff8cf11c8200ec3f3811923a512ce2598cab264e2742259ccab0b2e27244e284b322763902067c4991399033606680cf0eb927be4f789f693e30dd41e249918b2e26424f7cd31261a33c47248cab03de07dc2cb859b2662072c4c583011b4a4cbc72089ef0a4e27ac29f90d71c4d27be724930d19e2262c1808da5265e390427489ef26620efc33982ef13e24cb46be835913bd4cc69868cf11c92262c1808da5265e3904274932d13b3165c4ec532f8b32165c98d532d99564c9e3438ba2a61b32ac993930ca657008400e812121d236942db84c308d614fc7134c9b993634c2994c37507854c9e69889ef038232dc381829d1ca54c8609093158ce60bca6bec22912d5326e1478d7c93df392465587270e3e16640f781f70b2e378c384898b262a4c840e7804525de34c471382fd1b4a19cc0908c9b02aa3904343853f13d6149c4f75321a62a32ac986c5990b364c3298cc59b0b32457a98acde31c9207bc0fb8cf1039a06844a749f79c9227dc4e58d518abe27424fbc597139127c66a8898a92ab25544fb89eb0ada27c24fbc5610ace27da4ecc9d913b615844a84d519b864c546988303060e0be46f18cf11b4a07043398121196e0bcc1ba82831aa14c566558d311b8616642cd830719e2) (ReplayFast.packedGroup 6 0x13c4683824d1acd207e7058d670f7b171c1268c7923c608aa2bacd171ace10361fa82911c3907f62ea85d903fa1ef4659933513d212dc4498887081a15d42f3881f05fa31c46e9825d038232740a98505088115d62ea85d90f7a32cc99a89e9081a224c0fe84b918e20c0c6e98673264215d41ba8d4b050a351a4f4c5d90f7a32cc0fe85d5081a264618083070bce12e463847bd8bb21ef42f381fd0b32166c8af840d06020fd46a582911acd207e0fe82f908191ef62ec871f0e5a1ef463886bd20811ef63de81fd0ce6207c184840c903f17642ea85990b36457c39882011ba60c5c17882ef003a0dd484182448f7b19a444945e78b32166c67645e584a608aa260d13b19a512e612e805d1bc107f661989e90bb2168c2d485d50b32165c0fe8cd30812439466c913b09f619c46788c3b09ba00ec08a801d0826451487487e902ea32146c987bb0bcd07f661989e90bb216a42ea85990972264420681fd112614145b6852916d107f66738b61096207f40fb8131023200e40ba8cb308761c9c187831706ae364c09782e10bca1ef43c1881f028e13040cd852916da326634383ca932312e46198c99132210323bfc76b0efd26462ec8cb31866168c017825304561e943c1876f00ea002c4c84c9993d217642d485d508761c9c12e805d1bc20c3c6c9840d02360b843de8783132332fc01c81448bcf482439345e588061cc41008175196610ec0218dd304ba01748d98299004e221c04d9082897330cc2d185a9187633d425c850319e2046401d914508261fa43f988190f0a13040a3852b0336165c5b086870b0d12e667a8c3b096230cc2d185a90b4e12e4283813107ea10346a5803d1a0e32642f285e70fd21fb45b0881910961a1c30a899116ba157c29484bc99eb30ec61985d90b4616a42d3859719ea12e468983f5081a352c01e8d0716da2dac64c85e50abe1fb442586149a27168c2d48d1299eb33d4689c1190076451420987e9103213042948b6c99eb165c25b8893110e070c2c14c338bb2137c89d8c3319a6138c61d4c3389be176489d8cd309ca138425b84b925ca221a4f4c5d913d212dc4438cf519a630cc27084e309724b9461d4c338bb231c44f4840d04a2224c35b872d0e3e1af42d18d07187614146194d07807a34b267ac9e919b2224a676d15f1b2527a62ec8c7102ee1cb438f86bd0d6e16645d189e899a716642cd915f1c1d32ce2cc859b22be321264cc5a3082131c62cc859b22be36ca443c5990b3632ca3d3d09f00e51c9e12e913c896716ec2d98622881b16642cd8cec87eb224c25b80cd0b2e33642598d25193e4bbc83793271a3a344469585c509ce10343f488190986340c33483f48dbf026c13943f59126413c3399321096e327c02280cd0e4e1c7c0f781f71a0e15d468583f5071a180404d827319fa4814116825707be221a2bac71f0e5a1e9a259c8930e3e1cb42598575264e1b7c6de82f90606367c6ef86730f4f1af488346dfa64e173c36f87031aee09e49598d4c8dbf4c9c6ef82fd0cd2367a2bac4b3019a171c44984b70b2e32fc66292ef0aea1e9c6f7803d09ce104c3f5876318e21b7c2cb92ef0b9e1c0c6b4827925663522638cc990b8e094417c83030bde36546ea86b1247515d666c871f0e5a15d435e8dbb05f20c0c6ce923b1bb115d60228c71038215d2638ccd91bb20bf43348d9c8f4f12dc65f8cc50f4e03344498cd300d633d4123824d18e133d629f871f0e5a165c6068ac104ba1af44e48533181d334e2cc859b143d1e9e65f8e368bef1dc43ff44b3912617dc2e7906f1ac60a3413c8dcd0966350a2fbc893096e03343d385f7048e0934129859725de31c46694ceb89ce4b0a669c59b0b32457c6698d671ada11bc6b445f7807a171c2fb4ce78b32338666e9325132533762938533131d336627f931c99a7166c5aa4cc58f4e32ba65fd06f112531c66388c9d82064542449c4b7019a327465f8ce1112633d2660c31705dd224e2e38cd919a600f420887eb0ec6173c4498cc104f2331266cc5cf0b2e4bbc66e804725ca33646754c798b8e093468948938b8e33c4300889318f2187a66cc41b09f633646734d7d8b2e166c04e846a99c335f465f4cd98a7e16642cb8c03181a16742858ce1087233626bec291198915d638380be85c7046c33582e2896f12dc989857499f313dc89d45759afa15d425b8cab051633e26c0d225223d35f62ba8d389aa700840ab4d4b8b32166c2ec8d4a8e0f00840a74575896e32ac2ba829d0506354a2bad313096f1c1c14784b70aea1c1c6be829d1b0135f6281828f1afa0a646ae4d7d8b2e4c5a619cc3313bd1c1e6be8d39096e15d42cb8cfd0526342c0e287070b0d35f614b8cfc9a97457c70e49f7838a165c28189f69a63180413a4ced8bb232de8af8d168aeb12dc66e8cb70aea33842378ce10156033439882010e3e07bc2cd8ced198915d652a8cd3006e03342e284110fda212c3f98773012602ac2cb859b1a62160c2c0930f03361b7467a80b10bea15d430a4d3194aa166469886b109ee339c2859337138d34c66698037019a171420887eb0ec633c488f85eb0592331252ac5970a02295498f4d278e0a1a5265bc59b0b3232da678c5990b36176465bd15f19b1326e5278561182932662cc859b0bb2457c7034c5fa46611da61dc5990b3617648af8dea94af)) (q (ReplayFast.packedGroup 6 0x1304827831700aa17140fe8c9f19524c8c01e82510d6e36042094055881a107400683f50882111c08187310e3e166c32e84ae801b103420e8441092e003426084b9081a171401d84130fde20943f987850fd220643af81fd0b1a02342ad8cf90122109c29c85370016015c02a86b5028208342d0882f02da207c25f81830ece31541268c5882db156c26084b9081a171401d84130fde209400685390d6a14dc3f9878503fa1fa43af84270016050410685a1105e201c8a286b70d661ac402a8057084233e452b87eb0ec616642c685970bda18a423b816d1b76316c4f1854308e505b62cc859704ba080456b873524821c1456f4091811a33e40068a57098212e420685c50076104c3f5876303fa142c40f911f0d6e149c6dd825d12dd023600684c1097210342e2803b08261fac3b181310b320234048850713ae276c28585270d8902462cc8597011f19c426e408d801a130425c840d0b8a00ec20987ed10961fac3b187f30f0a04c42cc8115004a45140a0819b011a023c997850713ae27642858e3a811f023c6cf83011a55023e39a819b0b8a165c4aa86dd0e06023c4c88d3908e2192468e85f50c29023e0fe8301049a318c6d4408d826216642cb8d7719fa2764180850721ca3552006ca57098212e420685c50076104c3f587630fe61dcc20e85990b2e003467c867109ba005c0bb808f01ce11040468103261a35dc6528d69033e024c058408f80ba17140fe8089048e447c2f685330a56113a046c4c1097216642e2803b08261fac3b181fd011a17ac299852b095a3112046ca570206039c24b840d098212e40068cf902e205b42e2803b08261fcc3b987e90ebe19243228887051e023401d8991016102362c68009012202340478093108624d462f8cab18ad24d62c6808f0126317462f400d898212e420685c50076104c3f58763001a14ac28586c5903e4b02006ca5f14ae130425c840d0b320034602444f8e3e16640f785e915b209740438d59218a24d416b8bd4801b171401d84130fd61d8c0b887e90ebe07f4210842700aa4ce400685330bd618a424c87490b4220bc4188807109a11dc32181310a0e0ff420e85990b2e11045b48103180616640f781f70b2e113c2d686c5266e1a1c6058587221e0e440e44b698b3612ba530c2d501ed297e26084b9081a171401d84130fd61d8c09885990ab6141c61792c117ee1034285881e94af103420e84468a7f19cc6eb44c1881a1074223853f0b32165c52b8df519f219c426e8d11022a005c6fc84b90b8e00e42608a5f0982171c02e84b9081a10740bb8daf04ba022422081031ac632bc126819f0f45295e29f84b9081a16642858d11098229840bb8daf04ba295c5464a618b8e046401c8a5f94ae4b1229fc40d0e621c7c2cc8597096e224c1fa8caf19b238146fa850b14be140c6fc84711bde14fc6b1865d0c92310a52fce050e621c7c2cc8d630cba192462289e70a5e30c24fbc6730d1d1e8e01c87a3045527a652f8a58828f44140a34991993e067c6954887998a32e241fc375064d207e692824d1ae11cd639a8d030612362239ac30105fe342a239c14122361ad40c1820d03ca1d9c41f882f08e61682396c0010825179e2e9841a8aef05d44a7435f8b3a292a100c71f03de017412e83171bc20d7c2dc82ef07ee0c5c39a8201132113061808307061213046e68daf0aee363a260c40d06020c1c184871f0e5a174c2608dad1b0a1af499786730d1e441c6dd87050a1636f421f8dc70e621c7c2cc8db70cb616743238c448983174c02184b9081a179c89d903722ce1304285859904ba08a456745e7881a0c0418485990b2e166c27d85010bce19cc2bb8ddf1bb2017412e83171bc2142c17885b7004211ac6ae8dd5049a14fc56b45778ce60974398820100ba15da2f3c1310b3207bc0fb8d9f1b3a142c2f38d9508e2072c653819f14c210fc2ce8d988bcf16642cb859b0a7e308c237843f1b3115de18b823d05de0dd484144b989ca12e426f913b09e237d2260ccb5053a391225cca5509be44ec27784e51c75103620685990b3632da206c4b9081a224c2cc859b22be41bc22344b98972103465982530aee4bd4638802f0b8e16642cd817525964b142f383090ce6457c26089e91acd207626f867d8ba640da2bbc119022e2074669867d0bcd13062cc859b0aed12e626f84e50981103698c8d672632345c20693191a2e093440f8e0b087e37ac4438dd30b8e12e42dc84f11a0e0c1c1808c710bce27a613c831705de0dd46a34887a632221a40fd319103e374c443cd67051a345a40fd3191ace193438f84970e62198c25c85b70b2e345c126881f096e224c4438cd913ee35f46698e131c0e14fc5718b73046a09748278c7105f2179a40fd3191a2e359c02e84b90b721cd41008039103e0c0418385e718e20c5c12e82ef13230dd4157481f83fa1ef240ec5990b2e045408c84dd19a515d60e091bc89734cd468b85750bce12e4638933503fa171c128881d1322224c4f48deb007a1adc3d7481d8aea179c25c9335103e37ac40e889313d31c7c39685d30a0a1af4880481f8aea179c25c8c7104a2171c01e822b0f4a1fc401e85c70aea179c9978cd309c6104a40ec5750bce4cbc66984b918e200e412885c704561e943c1811909ca20722bad3351a2e15d401c830103fa207c2e3843f1bd6) (q (ReplayFast.packedGroup 6 0x2f842978bd099a7352c6694de3832e0e3a6eccdd9158a31646f14def958a37ae1628bbe9bc736cc12c8db79b6e3e026b6cd6d156a0acc53f4ddf80d209026ecc87701ce32a42d885af1a7a12a432080d71b9a0fac85782c90b8216bc399873118b235246d98dbb0406350c0148047008a3dcc6e981750e6a375687180789b9b0b241668aa89a9301946a44dad8d0a0f2a6bec047017d35a63098ac890ef21dc6b4892690ef35a42d88dcd1baa0d6c43b8dad19f235f243bc0f310ee0aac6d94dd5859635a45df4dcd858e35a45624dc78d1225c409d8ad29ad334f46e38dcd06b60adc1678cf91ad1374e77886491de5373615b82cf059a33e44754dc785920b3c46b4dc396d219246decf3d04fa3ac26ddc6491b6f09fc79d4db595a60b1c498487790ee03cc36f8db39ce209fc7324daf852e09fc74e4dad9ef6369414b82ab0dbe3aaa69cc747042234e26d4c92705962f1424d8bde9b4b3dec13f8f369b3f2f7c4de852917ad36761638ac493bb36744f9852d13b936762998531187136665ba8533132936568548c529b27065c0c683c89b23364446f82b111e5364615a82c714fd363e45c82b513052be648182b515f136261bb82f29b0b2f7c1598b2c9b032d441598af89afb0ad459889830a662cb2682cd0512320acc4794d77927a25046b8c533117135b616282b116153316662887511bd35a647a88a31acf14cc4784d63914a24042998b609abb19248134d598a66245a6aacd550c9a192c7934d559e4619247904d518e3a1cac35e4d4f8d6a0d8a6a5c245002601946a54d4d80264bb26a5cd43097133c60228cf09a930c741214d3d9a92192c69e4d499f0219347bd4d478d0a0d82690c5b3079633b46904d43813206cc05f4d3d8c923de269cd287254e0f92696c37b04e934ae399873105e20bbc1bb8125040534960e281529a43086c6694d1d877a0bca68bc21d0179344e0e081529a231ccc39881c10cc9342e2d7872518b237841c74cd399a6341e0fc81089a0741e40394cfd843e431267cc63f095d33b615587250e621c7439583c50796062c0de8ced1cc133d6254811099e307046a7814e99db327c1c74ce7838e02f266cc47d2111334e2d885af0e66329408484b901ae190265fc031197d331616582c7156932fe03990e310a932e63098bc2996f062c1c54cb58fe2210a655c2ab0c8132a62d88cab052a09fc62f8ca91e5d32ce06b8caf84360442655c5b11eda317c13d8f3d1953026c1558272994f026c05d4ca583ce07cc0844c9f824a0bc264ec38d24ca064c05f4c938206323e01f80ba990f086c0e44c8588fa431a638caed075e2ad2631d3070821317e62f829505263ac262fcea3052e3db262cc5b10b5e316262ecab9077227fa62dc21b021131661558241003609ca62bc2ab04e1124686d849098ab07cc75d42e388020b8a3d7c5c50f5d310e392926298770b0c8ef4779859e1de2619c21523750ba62de82e8985f17146834c23806e1042603c55f23612fae01c92ca96e701948fc4b69a50a49fa56bc73d24ed1e4624e8790854b0b041524879874621e252fc215237d27969559140881b279420645e58b8e179252bc5c522e529561eb90a09473158494449f5877247224ecc217238524d62e689348f3713dc3cd49d78eb243120b8c3ad02e1255e3198956882b08348ed43fb87f61052437c3fb10dd20363a6880c932313fc8a1495581b24372217c4a7085d165e2cb9066926b00f4208489383ce07cc0874887851a09e47d0487781e203cc72b4871878a212e1e5818b071d210e2e28854906b011c8c9481f9cd2092412b8e6e8ecf2aec24d8ac28e6b13c420946c58a9211a20abd08702ad1ad635692448b3715ec2cd46458d320c4a30ac09b012e420a2f5c5a1106a11e22cdc4c70a8515de0108017020a06fc05c4543831a155229cc1f103d2072a12dc0630405093e12a825b049d137610d80d50405130633b82f28973166c06c8202896f10142f190ca88ef256c09d8a5c88e711cc23b8b4b026e26d223bc13d02722622239c94d143204ec51c4471965e032449f444f87260e5c510440da0a627d48298525188d0fd630580a70afa11a21afc6630c620912100c6370b7d07f6392907a83df1d3443b41838c261cf43294171859a46920b6c0cb093a18a423c4091813609d202bc597246101566c884d6801b0034999805500ae295471d405780aa1034006850b14aa41bc69088930b3202442cc859b17d61cc438f8e3308de12647118c072626196a02ac40d00aa00342cc81ef03ee156c02b850b20de072c0b68c050b32165c2b08c0282db166452340578ab60154006933303de07dc65a84b70262072c0cf80570aee323a02bc43f06be38ba02ac00d266610342cd847125ca41bc02a816d1c42015c21f932d1c5d015e00685d326661034972906f00aa05b402b8893008e106c2cb8c8f02ea27245d189cb0d0e354202bc8930b3205c402b8c8e82e310fc0b88e2e82db4ccc972906f00aa224c23885990b2e142c0b6843f02e2074c70f41718b3221c20b6c59902da015c643416d8b32165c0e94055912611c42cc8e3b1c46142c02a8091887e324c02bc175138d01562cc859b1c6611bc5f5400d80ae00344498cd9096e13042e2840d00aa329c65a8c9f264619ac08d850b007a34f2046c50b257d015e0068893096e) (ReplayFast.packedGroup 6 0x35c155822d1c6e41647d38fab005e01e43b8876b10921e842f28157043e34ac6888e3282af0a4413c8e3705563eac1468fa720b208b406b825f048e16cc2e08ced02ae04141b08e2f0d6217ca0abc02f0bca16d42d987330e6234ac7ca83011df64a8402281c102ad334e0bc88bf04be099413c8291107e16c42d7864119a612a408686df1f563ea43268c31937a0acc4c1426582f209e4148828d107e22fc0438c3101ae0aac71b90591f4e099410f8d111b9909960bc8291117e20fc043827918620aac1468fa7045a099412f4c3182f222fc41f808704be09e414885b10b5e190466984a9021a1b7c7d58fa90c9a112c2248d850a5e105c2158529186139be0298e539a0633fa726d08702d534460228d1099a716c42d786410e3a087c1fb83550e6609746694ced84f20a4414682ab045a41646768fa69c930f741b04e45a0d60c9c6e3c129040536a61168360907f22fc0bc871d1b5241646e38e451c9220fc15581e9218a36ca724d05904ba39162d885af04be0aac6d9827306aa4bc2720c42b18ed38ee773864d1dc936a645f81791b5239047228e3a9c6738cc77d4e3b8b6616bc12f83551c76091431f82ab055a0a3414882791f4e38dc1f58cf11a563bec7ca8301120603cc2578fa89c8322fc0bc8da91c82391638e80bd043a09748624e418b5e097c1aa8e3b048a18fc1488279095e38ba71dc7330e621c74009801b00c2019405b916b043a425271bc2ab1ced38ce1808f949c5f0aac7d4864d1f55389e1078c069c431c9438e8e1f877e1c226d4ce1f1b6618fc0bc827905220aac2578da91f51387e1678de1859a24426e6c1751df522fe0bc88bf1c3d36260948d8891a7049c26d48bf917e05e42d7829104f23734469824b1c5e389c2d791b291a7234c5624c598e3a087c1fb81b31c41234e6e6817904f20a4445f82b714ee16bc713871d043e33f438e83f70b5e31644698e2f1a86004c0228de11df63e54180817512c138ae0ba8f189b9b05e46e68e2b058a08a45a84e2f98b239da715cdcd1589389e38e821f07ee33f401f8d4311a5388e6c985569c43087c38e88d319f922fe0bc88bf1c3f316482c4e1d841215b420a8dbb106620c407687870f1a4942654cca91521371e1468291051e3b7a45fc8bf02f1234e39287310e3a1cac6a48e60917f22fc46982291a2d234e16488bf917e21d467888d315220a4413c80bd072216c41e083bb15da02445528efb0d86371c180836f15d61f4439d88630dc5234e45f887519e216c4654829104f20b3c46980bc9c2f15b420a914b15ad234e1c883c10776238c04888d30e7a3bec36183010dc641841b74dbb8ada105486781aa9a2f0b1c4814ca9859e233a45fc8750e3a45ac05e482d85920b3c45f41798e3a32a40bc8dbb105a43140f48d17197e20fe2d885af0e5601741558c57107e0912709c0010821312662789f90a5231226dbcdff059e36f268bc71d1a2d20b64168dbb010e05e46db4e0b859a0b3c4894db79b661c7439582ab1b6e382c35e86b71a66383e16682cf1235382e7af8dd984fe3cb26e1c18f010136760e383ca905b370c6dd817919521c746ce803f218a33f485e882c9b3b05e46dd88750206376469e8c591b6e095c6ce4dd99ebe09fc62c8f2c9b7705e46dd8dd89c0f2cc415a89409c0b0d244514dff9bfe38144528331114d381619e834911f137fe4858b61065e22ea6fcc8e1059e2baa6facaeb06922a426ecc25f1b87316465f4dbb82f21c746dd8d17a18a33f468b48c19182228c09b88e49b7b36f45b08b41067a26526decdbd06920cc44d24dbd972a0cbc4fc48d9859e0b2446c4dbb82f2097c6d64db39a0a0b3416782b711d536be828900f0c9240326d6cdcd1bdd36764b88ab506822a426cac065048532fe6d78dbc82f305e412e8cbe96672ccc15a89429b2336544a04d47813a02ea699c94105962f92685cd331ee532fe0bc8cbf087a342c6a383631adb1ad463b4d33852e3a92685c36702f234cc654807d1b5a1a141e2818b1a1534ce0bc8cbf087a34cc1b186b5187e35b46c882c7126e22e429589409b2325c4575852b15b535b662c8dc29a67351c43a4d2192e22b4c2978ae4998b364416782b70592233243accc510ea0b3416788d4997f32a40bc85af197e348469991b29a9705a463b4d3387d61ccc39880d71a8e0d8c69990fb007e350a6a3c7250e621c741ab89e49a4332fc65481790f52035c690810f043636b41b34d218106035c31f87330e62040469083651a8634ce18e82029a43040403e80830b6a16bc39985d30d0a11041e58dc90166435265fcd3d1b3a249a61fc03f228d2f867bd82971d5521de5fe861318011ea66b682cd056e0b2453a417990ee32a42d885af1bb21ea42548641045a05e485782659a8e34820bcc5b10b5e09943d484a90c820aac11680d70546125c12380e70b6604148638be107ba0d6c16c8d2b0f6e1fc40bc841706d505e66d985c102f209fc42a8f3097c312a42d885af0c8208b4690868b0d0a0daa3d4c5d308950dae4ee89f9187e14bc627426581ce16cc2d885af056e34f424b84a90c82035c11682ab1b66370c6dd8105218e34ac2e981799eae3ddc79e8d371a663e0412385c10c4e111c7b9841d006202542fc8843197e1fa43f9804f00a21ea43fa877104ca115403c836b08f205e491949bf937e))))) (q (q (q (ReplayFast.packedGroup 6 0x168441988310f921e340d481db0629167e4c389a91d62252c83e8527134115062bd916683af0b3416480e910f614cc0eb822d12cd075e38e91930a5a149c4b5881f12d903a631a863f0e3a075c2a0859f1a662bac61490c507e608b410e8a6f128202bc4fc8b9502ba0e4410b8d330b1e36dc5b081371de203a462983bd1765167e2a081d710f618d438e872b0a6622e416589bd218a07a429389dd2412279a2a0c1d710f61c7439582cf0a82383c86281e9117614bc49992091271150616782cd03ae21ec31f87250e3a189c2a085331156229c45790c507e612640f3821d113e22941c886990e92163c75888bd077a22a4436852d116a22c426685790aa91506116887c83af21ec2c786350c7e1c74194887f03ae15046998c2912822e544fc815d16c2167c53783b3026e03a470e8bb318a60ef41fb81e70ce644c22cfc3dd1b2115060eb86351ae21d140eb887f10f6163c31a863f0c4e1cac10b8533134a27541e886990936032c29389dd13ce4414264841d0a3611e42f5815b03e2203c405855b0f321c5c85f854113d9075e43f887b0c6a18fc392871d0c4e1cac167874903ae383c61488bb125e242c6b18213127214bc49984c9220a146c20e81f103d20fdc2cf85a10ab642fc49d92130ac2251487c88ca8b3f0e4441788310fa2201c4268475089a156449d90b51856243c1de894483af0b3c1668cd30e920b3c43f832910f618fc38e86270e5614cc45288a7115e12642968527116222cc26491050a3610740ad81f103d20fdc1c88889113a075c106859f08f2227c40490f9109a2b5c45e489d8b42156c85f88b52426158445e90f9113d2226392871d0c4e20cc41787c9100e191423a82db089a22a42ac868320c622d445e9241113d21fe116863510fa21fc442c8b9058e25c243fc6350a66250a43ec635128614cc52d487b90fe21ec0ab911d08061014043844690f718d40ab911d10fa18d443d487d913a0b3c43e487b90f614cc442487b859e14cc43d487f8c6a055c88e887f113a0b24444487f8c6a14cc43f4ca986c6431243fc885059221fa464cca90592345a416c82d1191250e6fc8aea91c7250c16482cf11c5236646c8db4a0db0ea48365245895a021c922865ea4ff1c0c34a527b808a02fa93bc20b07520f92928d2730b0519062dc85bb0c8148ee256923aa48b0434911844a82cb0c9c0b28240a477188c32f5233832609ca918c1f9022148960fc810ea413132428d51f983ce0fda0d3c56f034d478e0f88158a3bf145c27d844685c7089c171507d8e661cc408480b5036602cc83e51db890214728e4c42b0a2d470e2fd861ca37f181436f51bba0d2423a8d8c40b088d46962fd861ea3270d5467e517f88564412100c63b040145ce00c8023017d459e2668542a2ab457c224514b8812101428b5145810e097a8a1c2e70715450621b8446a27719c4349510f8e0a1a42882c4c90a2d36960ab861e903f13248474255903e095473447958f2a3692820d041056a2c22880caf1056a23ea872c0e5040543766c98558a1b70d045b04ced8a3a33b428b50d7813e09ca577c53315dd43562998c1c9f5315640f8851e940704ec501479585223ea20d3c6e50f2a069a7d4cfa904f23dea867c97b056626c285dc2b112d10d7e086835f214242a6009801b212b086c05f4a1394260ac484a4a1396120b1453e41579426055c2e7865ea143044406a835ea13f14cc563495f92be0b14158897892bf257c1598966a12b0acc5594a8195020b141588b0c95032a041598ab6a0cf0d241a78a84a0b3021c2254a13942612b40ab5053a36645fa7cacc93197f416465f4a139f2a284c0ab863520a3244415988eca083245c813c2b311e13e8645182b311553e5650981570c6a3c8616582b516053b9e2be91ac961f249429988ac94273b9c7908a131252284c4568a13161d3c9e1ba8270961f14cc4924a13856a055c50986350c662c3a791c59110d92c3e589849b161d284e15a815714262cd631a897a9427284c15a81570c6a2c4a509c2b51dce055c2998f2314262cd47908b609e4718d410e9291162d2cd610782b50c6a02bc7788b350d0a2c5a509c6351e42284a778c1371de12cd631a8b351e431c74395835b0d7923ae7908f23058a0ac44754f239e42233415988d49e430b1c16582b514e93b9e0ab86351dce0b1c15888ec9dcf18d47734ef1876e36ea467c8cf058e0ac447248cf919e0ad45394ee791ae3aee15a8a769d6b14cc4504eb18766385a52dc2c9059e2282464c8c9140d250e57682c71285288e7588a5b14453ac609b813916dd296e09d8a5a9b2345ac87c821d07223642436c3d110d93a3e8aa85a09cef0adc16788e491930b1c4644df9859237e26cccd9916c12db6510813916d929662998a589cdb14a456e4e3780a64b242fbc5f700e52bae57582c71281345e68b8ca89c6738cc75082791d6938ce147827d1e59284646482b5142138be1588b149b9b0adc16788f491cf0adc16788e69b0b43e43104d2b843612e2676c16309b5334e29988aa917f22fc12c824d1cd91dae0ae86448ec31dac3b04c31956e14cc4b348bf9ef2092c747483f875a288a3d0c74d217620322dac22d04c9055e2e7815684cb0d8412f4157917e20fc043815682f330c415b82cd12f1055e132817904f20a44146883f01ce22fc12385b319a6) (ReplayFast.packedGroup 6 0x7e40854403880a100c2234b318f16161a3a3c1910e8d19162e789f683b719140ed8370922b149c48a4b2b8a662ef2499c52f12652ca68348dce964f0c5c12f46e78dce4762586c53313992c1e1ce839f148106ae09b81aa95d70c7412f4add8a66270a566c9ed004d29c6399873112f245bc1224a679af2429252ec42b0d69242e29588ee920b2414485891b069222aa485c341068622ea482cb6111f60d3c4524903893e2efa39fc73f26020d3c19e89048e7f246c45d8335121517ae39f85ea91cb240c4724937a5ae0b5c1618af09207240c16088fa91df299c49b88ee91e329744784a6794e20b0c15f8bd694bb299c16b8a5c94e32c1c16b8b2891e323c449e4937922a0b0449b4a6797be0afc5964a5994b2299c5f282bf1661299e81c913694b329644a04a5b94b6335445582c1114529761618b0894b726f445c82bf130523c647882c1122d296681c891a94a71cac8bf8200946728c45978529165528c6299852b164d28ae83493210a0d27ce392872b1f51186e2e7861a93db1ccc39881251b8d064e0c98dc293cf496c3ed49e384ba0c9a4eeca3b173a0e945f149afa4963072266cc49135e13344f949af8a6614ac62249a98bb610da4c3d01d0c92406a3a3c9870ab11d163a2874717bd26862b08bdc930f155c267858a92f301943e6495d8996146a4a9c1e91a0d25468a5928c87270e4c1d483ab146525160f49230889f113c5d88a31076e2d1a49dd1190bb6111a0d5c3a924ee48540d54939977e2ef424c8bb4925f08346dd47cd8e661c94398871d0f99243e301846691eb1ccc39888cb8132025c10147678ece235a44ed0f9017921fe39987311012435c84c487d82520ddc176486d8c0a09ca419c0a304051f3689c824486bf06b405f40e986be03a43e6897b056e27323e6c0e906be1f3485d897a8f9b03a41af90cf0e3a03a443f821f10f913460f3921c86bf0d7c41982b30f9a2efc1af87cd10da30621afc35f09a220cc159889d21f22f02457c5070ce21a3a1afc4d110660ac456388af10fe03a40ab835e916b18bc31148af89a220cc158887f248a2b1a268c833113a22d443f88af119643e410d8157095a021c086811104be416405a81f303f2411420192971336052c268812e919743e415982b1155122d643f88af10da03a40ab88b506bf12b4319871d010e04341af91731336207c8aa4887910e3d9c13d8f36916b14cc50948af90da20cc15985bd8a6616f2419c0e910662c5a454c1e924492276317887f02ae48ea43fc87f113a0ad4456489d81d221fc45182cf166a260a44dcfa1056a0b2c4bc487f81d2226c436887f11391b9e83086e6913b03a444d886d01d22c5a44dc889113622246b382cb161214cc444489b856a0acc6ac4889911223d41658b0c91130ad4159891a90ff0ad4494487da32621fa43dc0d9010e33d2436c86d01d220cc299887b0e3a33f410f887d06c621fe04384ad214121f638e82b123262b0a43dc2b5124921b629987cd182521a62af8b5a907b3ba413f8ef2906703a40eb47cd81d20adc3e68b169013181413847cd81d20adc0ebc533162503a640480e903ae0b345de45bd8a622f320ebc0e9139603a431a85bd03ae313a313c05b02d5075e07485bd03ae20cc06b871d22d62d8410e90c50652418c87c82c90c4e2b9c44d8c51175e08b439e86c317261f34623808720f920ce167893e83af20cc2de8b61059203a45738a6b026e18d40ab91a50e3a087c1fb80d7010e42bc68881d690670b3c2de892890170a441478e9a8b7b16f4404c0e90c6a304a38bc61316c516f616480e90c6a18e40ab87250e621c74395880901ae087c67e83f7101643e483191c310660d8c04390af016a344405981b30122044c7308717045e2e2c5ae80d70d1e16f483e8027024a14ac0ba8bab05b63a1a419c63d0e3a464c62c90af21f610f429586b515b1202e38e8809043e0fdc67e80d701d218d431c815710160d8c04390af1a2246948b9911d10660ef40488717107a1a0c5b6483d826e04ec3418a589067055c0438635234a044c5ae90af0c724324642871d043e0fdc1c887430c7e1c9431382ab0e2e04dc5368a2b14a60f4434c92870b2a1f1c3e4884d107a1bac360855b1c462992405c80901d2202a407c1391515202e38e919305922b0a404c0e9059e2492264c0bb197d075e155871681d303a40eb84c8899b149c4f344c98c6a273223bd2832501075e29980e90c6a3062074c1d7139e0b3407481d7178103a60eb82c901d218fc23b8497093243240438acc88ef1c740748cfd043e0fdc0eb8b6101ae21ec31a863902ae13241b18087215e34448d284cd21f20ef40488717026e1a0c23b47179ba6167e14882791df5133631c80e90e3a33f443d81d709920d8c04390c9215e3214055821f07ee2d8406b85bd0b3e133483e9270899b0e44109872514e214bc3098c0714ba299c26690dc8b3f084c77890d489931c7416491930a5e14a456a881f15b9075e1668533136214cc0eb80e910f61c7467e8363099214b434189c4899318e404390c9215e321405584970e3a087c1fb839119fa0ca43a480d70b7a163c39286270e56167c34c87170a5a149c264906320fa071c4d78cdd1c4621b44f144c98d321d24936895d12a2254c30986eb099221a428d87c902b60c5238bc69907221d240cd820d24da)) (q (ReplayFast.packedGroup 6 0x114c2458cc7092e147c246845b0d52114469bc5d30881331e229849703fa122c91d851f8e46143c920448b83fe07e42c684970e6e10ac28f854f0919114e0fe81f90e56122c28e41fd892e07f42298cc70ce233b6215923a998f1cac26f842b19d9114e24b84529007101c2e7921483fb125c0fe84538856124a228c407198d07f624b81fd0ba61144242844083fb125c0fe86710e56452c10044518ba611442298ded1bfa191c8e7445388a646147128d1b0c8e41ca229c7f50fd2200c4098453126a34ba228c5cf1c52394469b84511afd07f6395923b0a3612140fe5271892e3e8638e871b1f4110d62dc84352489496e74d8152a4b3164c2c7842b180949560c880268e0f0054383524b8b2a163c5f74461898e3bc493785190e461aa40f886250b7e11842ac524584021234249845b03f2429c2df41fd83e207e40fe8558a48307cc2438558a477146428b81f90e56124a873c21b21cd48ce246848f0e5648c60fc851ea45b123424787252459471e0cb91c6a45f27cc24646d18da21b542df522581b2124a6a9c0151aa5000e2ca8591000530962ca85930b1e309290ec5950b1e10ac5f752158bfe16fa400c03722de200420852098b2a164404a85f908b1309e2ca85910b26163c620842b184d473e2ca858f230a12848e5c813100546ee31991b98eaa196a422c8251089169e27c8cf288a316542c8858f0c9a128440888170fea211c22885a718f1114e2ca858f0c8e1282001c7f90ebe20143f48453000610428b7c5950b2245ba8d7c1010971468e04e8026a343026c01351938b26163c0ba84e50a6e459c40c88209c7b38f48b3518f812e027483d51858b2a16442fa8450a2ff16542c992eaa2e7209429b516f8126114a8b3c5910b26046425f51558b22163c606515380a6108a839c5950b1e41ca170c66b05c144de3a983f2a23317d422b51058e9216823d0c2190f4121ee10f887aa1bb19fc3428200a1ab0f643518736a19f18d40a450bb814e393a85ac1570cc540ee81d8244a14f1aa428e50a186fa496284cc67705dd41f684180df048519e6844907d08cd19d633c86750e6d41f606d9082a0e724d43f684a0902b081c10488ac894b12943f6c8150fd94186337866d0e6d06a610483b9015e06a282dc6cf071d1b5e86186d70c160e3282cc3af20bd415e0a5814d22b903460689184a0731a7c34e85bea0671c4437150318cfe459280dc629093a194a705c2151c153ea63508fa1885642cc0fc84929c17468407b4d7385ae2e526afc42b08912e6e3ab8cfc8d931b3436487230d0e1a146768431219529fe22e849494eb10ac93049379abe35cc6ad84ed1735239631984ab241d0b0e27d841a80f31a8428e407780f2000403b42bf858629fc46f82bf156923562ef8736919b24dc47242c385860b5c16088cc858729d416188d4979f01740134781842a358a047c08f0a0d08ae8d080f4827f00e41158781027d24c633884d49227244c1658bce922724c44894b9b97360e9c1ca8b4497372e6c5a54931859a24c25e7ce0b179d03e68d780f898fb16bc63e4f91893a4a927c7cfdf1ff213ac7864e538bfa18725e4c7250e3219725ccd1bb212503366ef86b4801b003406643e38e9646e41f141498eaa198a0a1c149000a050a51bc0530c92170c12c8e528347067c0d18f0093bb28dc5cc83a51791113e22789dc9f130aac7364735805a1cd27c3c5c518453e162e48c2296e704945b94879856e21e26bcccbf1af132ae3028caa9e0f195c6ac4d118b9a344227cc1c309f13bee35292088e8b1d0c3a2476b867a1daa778c6a522093b9e31691ca98af181462b45e5805e17922a0c6d10a813a6e3668ee69bbf178c6ef4e87877e49526dac647245d24ee20290728807100c49d4d17961a306264dcfcb1d7e0a747a0434d9a2e0d346da8bc0869b0d341a889b0961b2c346094c0f9936303a6dac34b139d2b9e081865e91a72b9c4694d79a0ae36d482d82831da12b9e8198ae71d460a1475b4ae7853a35e256ccae715b214ac4b74e73a31e0f82736c05d19e93986392872b0a3e388e0f885548ffb17343fe4e1d976e0eb45224abb95762b12707c4ad021937e62ee823e9bab26c42948bb890af1d2442b86529ba7374c4b9852712d9374e2998e6c8fcb1f945ca4dc58a522b6a6e1c52515b132ae2ee8caa952f25a45548335152d36d682b828520b536466b38e909af30a2c14f8f2e9acf3a141298f5295772b0c24c8aba9ac7468c3f2c7e516d9220604a88809ab317448d24d3397fa2fec24c8be8957f2afc29489689a2f25a48338ac69a2317242e28f809a0f171c2e585cd205533d62ee824089f3011427c917499d73a0c1288e6699bb3c1c7868f0319d63c2a66ac0171b8929e61598a7899a73a1473382851ce532167fb82851f150e5e5528397140d316604c80be98a30aac4364c49805e429c11540c1890a0302623c85500623752622ce8d20463db480a80311086473c2f24be197c20a44772828f17c12f967a5829d1d9126fe5d889be97bb3d447c7828520012f5e7c382851e892ece7a382851f112ec68188f9105023d4a5d5c28720663e424dfcf851fb20a147a149b58ac22fe22dec9bf0b7a26d2469cedf1f4e0a0c7b647318e661cc44694b958e960fa24dac9b513752db63a58652936b14b44da4b47a2a648cc8984b3583d2) (q (ReplayFast.packedGroup 6 0x4a9c30581910aaa2cb42c549f9928200341108d51080a457c84489132106009c6e392f69283354483d915f163a244e110894091e3029c8c3891314b614bc4784941801a35444a089f888bf037422f4c299a0e34447b985c31ee12cb633f86850b7d250697c8615119622160b492f68e3f10f402f84050e3e221404285e321d22504948875703d6087491986bd25ee1cac35084912106029c30591a3163b02e44fcc65f13f229bc69e49f997fa2cb44e649839b7619346ae4941910a1c7c21e865f130644dc8908c29163a25045b08c53076a27e258ecb1d1aed30a669e828d130d260e442871f087a197c21d89831a7a36bc61486b71b760adc16782911b6e40b41168e0525d936ee812864b205530a69468cf114df0a441478e3a9307221438f843d0cbe29bc4c18e07045a48e46de8c291eb60a44807498380be22142f190e9010a1c7c21e83d50cbe10ec2028d77163a260c10e836b099a11dc67881c70a0e144426592d69aef197c49e4a6f87221c7c21e865f07760ef46bb89f9910a1c7c21e865f163a27e45b08a6f189e314c1078137015e36ec6148df58856133258ec0e90cbe260c23b878f0136025c04e8615163a1e524c1cdbd045a2be415a83491305366630a878e910b41944428b838eae48ca442c43d0cbe1c7c5c1803f1c8a22146cc8df508ed366623b83451b313916020843d1a7a36bc6aa8249060e05dc4b0471f887a0f542028083010e087c67e871b0e3a1c7c6ef906501ae43ec8cf86151c8a4682485ca591216296a4dec995065626f2477c8f114b614a4477528d9aaa36bc0bb928c941328242998946a63b049c6e9d1a1021d261e81e89869b8b37145724ad99ba62b6284fcac3213e25a25c1c05f01112d065a089a506822e0a98cc27304de18241c55317810e25c2989c5df0d4210da8d0c05f080a00fc8d04fab84f23eaa596c52f18252c7615a8b2d0936349483d8b1c9a4b35440744cbba58a0d8a585c12319751d1e3a385869233055c8e149158b9e4aca168c5031a490af608080888577245448b42b9857a0b4415d82b912310b4647982d1161535c630a80ba927b35c449e530f81b2034c23344d3880a10c40b1851b09a616fa907c65f01d2483c311530d8c2a02fa980c67110054bfe38d872b0cc5117e22f907aa5eb18545e752f18b9a2182976c64b1a7a3a243fe5171807613cc8b852eba0d2424a96bc8cb004d4b4631989a8a5971a8435e44ab81b218cc255907aa58b1a8428d4547904e07742a34bab8c0202425a1c4ad219d20a636388288ca31b84428865085130e441448b43175521961c88865051a317a432c8651ea60a6476852c38952489225dc05308021d7c3ae84bb2591486e90d915ea56b4bfc964504988d24a9c824454d8c0e153423452a7a176461c2325173a2e61fea23fc0a108fe1192884c5d30d291db63b687a4a20b152426d4d73841635cc3f1877b05ae085406580af01e92ca62b581ee81f308541d680af01f12c1e5949092905308342b091051052151a28fc5b10a3d28be884868e942f073497281c88727285c1c98b07145d4a962a48990a51b0b3c45d51f3801a41822ccc59923e54a2616b849d1ac54a1e2e7861ea50b424c941c22d06cd4a0628085e6a4ef145421b479987a205743cc52719396033e06789c29f23032c7c852558eb20fca87fc6cf21fd491602e82aea4831d6467e416584de09c401081648cc312b4330523b8ea6087c1de83f6906718d48ea4775895a198a1e9c0d72106080c31e8d94873f16bc2dc869485ab0ed484b41db873e076a07bc26f013e20ca064c2d5019218ac1e9877501ed48ce1ab86a30d79473610491cc82cb16dc2dd82f302c9220e4418026a45f48bc86d89cea45f0d0c1a7898a85c3046c170522d93622dec1978b489c9b39341015229a45202c214fc29f1d412ea61d783951751103620689c517ee14ac5ff521ba11e419290bc75506b21af26e3c3d902c2371c90ac6a3064d47764cd865ca067421c65dc04102a9068e1088215116d06860d18e9503423b02431ca45180215b45fd47c18a164b2239dc09b19250f8e04d836f808a32ea188c741059a184c81983e2861b174497141db86620b6c361873b03b61f04431830d0dc60c443ea828506dd0c4616d83310d321f2418847c58eb219720edc7c50fa2076a892ce87031644940e680452435473e3508516a3471a2434085be9cc30f6c31e87369ca3266c3314195832a4952676c03f2345163635087570d79147e2dd86948917266c0a444358da2200c2ab44098ebe10820fed24b03fa49c46bf4407843e0fc20fec4971afe101c33881fd085648ca203cd7f092e101c2e9921683fb125c0fe848b1ca235fa203c4971afe07f4203858d0869101e2048407080a48ba21ac201086a491436885bf08b641ec0ff851f0e6d07f62458d7f03fa16442c7849719da30d2245d1551afe125c245842b2459122e6bf81fd0b1e39840f9848909161c8c8e785549cc3125c6bf81fd0b1e10ac2498e61239f131c5fd50738da216fc22d855699db13dc6764e518a9233b2721c66f0ce2150a6bfc58f0b263012663c1970db20e2a228ce4309d6380a0fec5930b1e07f460241ab868206aa0fec1fd03f2114466385910b1e312c69bc6a12165331e0fe81f909be125c358842b1a6e4774859445388824ad4224445183fa) (ReplayFast.packedGroup 6 0x45b252dc753077a47e48984a5983e207a40e64a3b8d42452a509c63309192826071907e940b40fc8b549ff86ae1a8c19381e907f127e62d785b923b9124624888dc93cf0b1c1628910938315bc52549bd8e6e153c4ac46fd8dfa1bcc39b49ab9662162a4c3c5cf0e71259610f83f88fdb1fb425149598cea136a49fcd9306fe440a49ec751192924ce1b18cfc92371c0c8fd48cd86820cbc54a48338bf617f439b449185962aca1f2c8cb21c90dae5098a810a66257a102d1fb21de1882050c43d040a377c1b5921110ea0dac02f80a10bc643a483292f90ea648cc3a987030dda44dc18f80e90e6d0dae02f82050142178c8748ddf0c1e10f448d88330c6a198c3aa871b06d60f948428491243614443c5893305960b1c4668a8492672c3c40648cd85960b1c55c83b511990dae21e8ddf123618d433187550c8608141b5491b8c420282489c6710d2923d615491fd1a6123365558ab112ce2ae4559849b1c4d20a61658aa88e7344742df860121050f962ff85cf10061a0c311436b9bbe0dac41985bd10521ce416283e511b920a616585bc901b246c16288e08e73273c499893e87cb14b41f246e79446256409e8994872f2f8c4e0852917b50ba68ff821b0406043c059906a840b0814050808720ca020c02f82e9072e1a8c202c74f0d790e5e02f843d0142020c043820505d2377c83285e321d21014074919f072e009c698818f240a44c484986ff0cc6113e26682c915b10e5e8328ddf0bc6099c053923909224bac90d42e99bbe134c06b90650bc610142e785bf0c3a1a9c338918905d2486c05384aa840b02840438ddf09a6035c02f85e321d24be421e840521b235241028021072e467c698818f0406087c10d844f09221b9c980812e8dcf377c1b38b4302a61b1e3438620889f021c6ef82050142113c269c5fb0c02467a227d065063e173c26943e592d614cc56a4205810e377c041805f0bc643a4050843d080a009c49e8397233e1854053849121f608121cbc63501d2055c59691c2840b021c832908f1bbe101402f8083004e0c7c2f18d490652028406b90e925f210f48cf826104ce029c051931d040a086c1f2844f0dce0b141668397101a25c45528a070fb614bc0c087d115a60dcc3c586c715c51b9e84784b108562efc1648aab13fe2a844b3852f09320604556878b10522ac2227c44f17be0b24559444f858a0b3457243e5a3022d0c39c87190ea21b9c16283e5089e281457488cd15450f961628a09075a0f943ed87d111ea2bbc4ba48f5a3b225942998aa68dcf183c48988f5138225344d5856d07721b9a489c44f17c628ec5ce86e70ab6159c2ab8bba91eb23d42998a3e91eb23d42998be691eb183c2b683b90dce14cc5cf48cd93ce0f9242dc5b116ed1c7e85083ed0e6d028621e88f50f2a2f848d08d87087a23d43ca8be12342233438f83db0142035c08085e31a92216c1018127031e242e91c921a91eb233438f83db014210f432f805f080a242c04180d70bc6352447a842b0c7e48e483d9187014e009c0c791af21f62da43268913058a367a489cdc5262d23d638f890b0bc602844668d49010610f432f805f080a244c01388f5234243ec5b4864d1bdd23d68cf8cbf020223d249ec26b0c72467a489c8cd0e3e242c06b921b22be017c2f190e907b610f432f84cb024e087c0808b690c9a37ac690490b919a017c42e843d0cbe233443a80a116d219342f1872706ae250c266893d08560b1c565849b15c9233612e80a08e3f028412e8dde814310f432f871f0142242c043891314b6296446683491b5e3412489c90b045a028438f89971226242c0438d8708ed244e485822d010a028438f805f080a009c0748615132e11da485c43d121610ac90d9065212604b46ef80a10e3e197c834887500be1014041802704ce03a48cf490b9216028421e865f1226261c0508249087a34f432f84cc9227028456c490b814210f432f890b045a244c4c3cdaf0999244e050871f132d242e04380a10e3e10f432f890a8143261c21d843d0142091c04280871226354438f865f1ae234124c3c477014210ec21e8247010e244c38f865f130608b46824983968226f419a832f16a1244e69e8daf130623bc6aa828d14de33c44c348ef860e221627892f081431c7c21e865f110a41946ef800d1aa210f402f808901ae467c050821b1b8e374a050cddf00be022406b80a08e8f132c4a040a1a22635440508747122623ba4a0c1632589244e6a8871f087a197c2028ddf20ca420c305887504ea020c902906b242923be8898d5101421d1c2f188ee91e31af43a7869491df354421e907b0e3e197c02f8437080a419490d9093025a009c442c08310e91d1e21e8405002a00842f18ddf20ca00348b4908304ce435405380a304d648e43a78491238a468c90d845f8ce2136a050cd5122261c7c21e8405010e088497c85e3001a23c48d1874708be457c05088852106183497b80a524f1221697c80a304d6221410140a1813e028430647478bc6101447891a30e3e021c042843d0876017c0138687001a4be41108d51222623bc8438dc7024e4bdc28390830c161d1a477c1f911de457c350895c91df197c21580e311dd23c604380850e3e10f402f88f1163a244c06e915e91e300341108d512226197c4a089f911e2178c97c8405004e371c09392f72106)))) (q (q (ReplayFast.packedGroup 6 0x3426e4a55801a295233bc00d0ced38ee00692669b8700347714127801a049a6cfc00d1d6533ae00691f0970b00348944ad1801a2e12433c00d10cd2b3e0068e4493cb00344f249b7801a38ea332c00d0cc91cde00690868e17003439b4203801a080a127c329049e0954675420b84160ea43858d9e92db26ec29089b6927724ec4b68ad10a522b3a4b6c52f1b8524ee4b5896d0a4225ba22ac00d035a1992212c00d2246437430580a7008e430c41a8ca721124c3c94c8197043624ec9304147828e4a4a004c5ab0b5211540048424a437126c4935217881611025b8c52f16e148165f9892909363052901c76319fd48064c991ff8a42263a8fec77111a946562e791949177008413a48b7916e22cc29388baa3f3004c91a48a78656229a8eec26907191ebe35b87ae828b045c17d814490c31734183886097030cbc5c051d98b9a0be443051718082053a3bfc19f22e1050603a877f0281465630087030c3928ee31484990e9246548668a3a85830b046b151d38422272a8e2d22f178226c41a48b48a35f24ac2af8922a33732541214f5d9eba3072564cbbb0abe2f0a560cac90abe2b025fccbf9181a305c2b18bfaa1c343844e3852f17ed30463438c7697f32fe42b4855d18212fe6600855f17f1159e8cd8c17181a159c525519ba33629442af8a48a34727442af89c8a33715842b68c10a26b44d45b1517d8c5243a610c90e8936b45f42b589b4a2fb29242ae8a44a2d316ec2d9861ea2cb174430f4d838026360a671c05319c542f600a90bca2bb00fc90f50a9a0a642a41204bdf895a2f7a8adc32924820cea8a6c1bd2115338e2858175023214dc410875f1032338a352c6a502c614628a5c1970db249cc1c590dd227342c48e3513590d22d72897c7e110a61cf424f8613249d1e5e0578796a23b1d6431984a70cc543f610b80f4a1e7131c28c478d85b604dc77e41a98f1a06a2295c52b05ed43ae2e7927e84b7133c0a5850680cf019c12d50e9859a358a619c0af059630ca872d02903954376053860b04e5434e97784690c0e1c22865c00d227142de0708026a11b49ac0845073871e080c154917c9a33127c10b91349a0709342e3802f00a603cc6818d188d4b145c35a86a505e1239604e8047017617442ff862311ca187a000c001001605121afc09906bd41b686391c6a0d7012409184fd02a9418633884fb225917ce01892c900a61ffc3af8771108201d429892c08be317cc2d185f091ab00b497d448b8bb6235200cc01909151ce600c873885d3006417449878032261a596c019165927e600c89f8a0af00648d14435803210d2676c01919d940e600c90728da30064368446180321182818c01923b9065600c81949ca300647284bcf80322f3a816c01920ad40ae00c9200a05300648ff46c980321b22812c0192061403e00c90389f43006486e4acd80322b320c9c01903253dc600c920294a7006452942018032080278ec01925413c6e00c92969dc7006485b4eb98032447275bc01924093ace00c92209d1f00648b2499b8032266a722c019229938ee00c90ea9c6b00648654e07803241aa62ac01918a9189600c86248103006404040278032009a2dfc0190b7d37366e68e069c6738cc13c8eb89c673cdc13e8eaa99c333845b04e318032020c97a810e9c5b0aac65f4e27851e0a447714e0b806e48a42094e0986ca0cec4414e05806e3ab2273c6a1261507de0fa81f6898b139c2624df184ee47ca43fc2ab10fd177e2ef9276834708640d14def8136428266fc1fd19bd35ae0fe8d6a9ba707f46f84c8983fa32226e2c1fd1c6936fe0fe8e309b2f07f46cb4d1f83fa347a6dec1fd1c5936ee0fe8e089b6b00648ae4daf841a3a3a0d5c211035521fe302887e94e317745384d9f841641b269cc3351a7132168c3915e8f6732147a54185830a1eca6c9c0d920f535de75982811d3d2cc63a48b30854f467486982a68f6318ac3a490fd0f6228ea34dc7490c5243cc34d4d5da0b60f0a6aac0cb1c15352610c849910ad009610a802496db18a424c8b6c9a2305d45f54d079d4609f47974d0584f20a3c75b470b8f1a1f741f046eb8e7a184c37146e98dd61c2c3744c53877649ca626c019233602d48ff4c3b8c7e243a470cc1517e6126460c48db91c2236c29388dc97cf0e2c1c386090dbd2f8e06c92e097bf00642e987550cbe3944086868124452a8600c92c50eaa198c338865f0b9e266a1cdc3a707362a824ccc9950c2626625edc6570cb241825cfc4e51e992e762e685c51ea115be01d856e96ef00ec08c856fa3a6104a15fc5650ade15ac62641a18342456a15cc2b9057d2d067d0908c9663085c24f8c3a8ec31d8403a4a3b893e0b3c3294897826e3baa44ac75319f9220e719888291233e0c7a082851f950d461a2835116c1220e7c18f4105063afa32acf251e3a139481440258c524a22011c4e11e3500665988018803f36d432a40199122009400f80230032220c51d88950a66225a598c025003e008c00c88950a52220a58ec06f019107de0fb8736898b00f42e68dbf0985107e2c985910989103e08d840f0fd21fd440c875d08aa107c95f4b0f8eae0fca577c6a3242d2b5684e841281f30b2c07c41e187460782569c217093e215a502c3bb14092986107806f14c12a9e18f8242954b08749484a95843a0f048974a6f8eb2) (ReplayFast.packedGroup 6 0xa340409227110e3e9473a85c7005e340c7ce92f7061e0c5c7c98ae710721ef4624879f0b52002c6c54ae786023be4837844a94f3101c1cd891304f20a340408db30cbe489c4438fa51cea340c7ce92f706b203a4331875112be3e6c2e8885b241d257e205844a922709e414687a90cbe489c4438fa51cea340c6ef8f9c880f0e6c040825d04f20a3447587a901422b9c4aa922718da221c7d28f9d1f3e093467b439b851e0a4414680811a0a3b7c76d8edd0f56180400d80a304e20e6c0868e5d1b66340c3e78ed70cc64bdc38c92fc87370a34682824d12be0c1612e88ea84db00fc02e826c81030e6c040825e832749d462f4081860a43740408a791eca064c2038913010e1ea405084ad09563d8c7b38cf788de231a53cc193080e0c14040891312be097c53c4a81a4ea3b7a53cc08112260c140c9840712be1ea4256810d244e197a4afc28f0522437404387a9014212b425588c712be489c80c901708de40724afced91dae11bc76d48c794f22aaa0c9cf2d04be3cb403f808515020c141368c5f03260c145408f2d010a01fc1368c5f0c0202047b588c712be36ca540cf2d04be3cb403f8085051e0a44182808104da3b7c54081938c0249540c9426d8dbe026c2db826d04dd2a066d98305051e0a4404088c71dba3b7c300895f9366257a182c39b228a0c14040839b118e3dac12f807f15021adc92a83f30eae3732540cdb301020c146848a8107350c160408d050736097c04383050736097c0438db304f2020402e8fa51a7e2a06463914312bf1adc444439b9e5a101c3d484ad07361dd63aa8d510cc50f7e33186310c5e4094311439b9e5a02044898a80810302048a287748103257c3ba84070f5209ec1468081118e0f7c79d8257095a1d5485a801922160e6c542495f84f60a340408f3b0eea231c12b895e8eeb09ec146808119ee3cb43ba906704be01748a1c75522262bbc880d0cb0489419e46383df0eea495496f827b051a020435b8f3a978f232c05d4775852609ec14680811d3a36cc182d121017902060408601178e26cc1828bc70102180407485cf0c461d443ba4bc7810219863009286860b020430082710f56028c96d8305136603a433087510d9e18646758b7da19616fa4d9d30b0b9e403a3e7c72502ae266c8a187cc8cc3245404043538b9e188a182c0810c0236cc0c9d1370c35020614a88c710ca3a248df80811e5a101c54087a90eaa1982040c865013609bc36f85b7237e231c14682951d1243741ef808120ce039c20381931ce226cc0098045048a3bcc187830502e60d4c3e7876f00ed26ce14a828d1eee21941ef826d01aa08cc0348065092a3dd44d98e3b017d26ce0828f7b08de2f1c5be833d136509b60138245031e0b945f34193813609bc36f803f00f6064c1368be6a0cf219404d8c8f20cd09b61368996a0cf419c432809b04de1b7c2db8295051a34d44638e712202226c0b98ef3237a01140d68be70f4e09b4759510190ca026c14a828d1a6a0f7c0f481eb15a23bcc1829100a0cf219404d8295051a231c89091bd0f1e3bcc738830502e6229415a897681034a8c0408b0f1b650206951828d10ca231c203825f0202040c07d80811a7a371c4c14f2d91d649546624a8192be231e463828d04f60a541498f2d1ebe489c750495f880e2a04833895e9227231c12482571ed5231e7ac827905220a3c7cb9009244e3b4a458c5d309f6244a44fc8b1118e229409e889e918f04e409d88c2916322c447f8137118d48d610d818b03953dfe1838f4a84db0b94136802697cb2f845f28ff69d5b3ab47bf8f4ea46706542aa52299e963b2414c8fd2a38307b40ff810e9fcf1b442a84bb397663faa5a6c7ab11052cf623b8c9a931f2d344c7833516792c1631285188f670ff42008fe685630b141588b048f2b1e543d94e33a38202ac7198f4b05063e2a910c67705e140f6366819885c717d41715003a0d246ac98d4f1594aa0f2a789cf15060e0be47894f159e2a0c048015021a0423eec1848efea0430c0c17c8fae9bcb13749354c558af6315263cc75522d9212e4258388902f086c71d47bb86ea41a23d3c06500c2080a250c25325e10e0e7b6901720463f641c18de5051e09e476f8fa725ca026c81087bb108e1dbc40b87a7087e4074212903d0b3a406423784a08f4f011c80b8e8d005e014c3d347bb851e3b7c02385d90ba60e0c63c8cff203a0b3c21f8e8d083600bc71b84fb0a16407a1c1c24d1ed90b867b682e10602401c18b838285c300ec20987e90f760e0c187831705c2401a90fc12d0ce2375a161c5d305850e0e7b687270bba16e402e825d047a379490f830106c61aec80390332196375c1c18017233e022290fcf6d0072408c39385d52442405421f921f203948867b684f125e209347ec521f8f7a3f628f8c503259d457628d816302a944a60208664a1ab1bd431150c387aa0c7c18e871f2133028c1015087820a370a839c35b24a90036006907280cf0034033503b801a4572245c00d09152f6e0068bdaa067003484c48f5801a23d21f2c00d07c920ce0068832937b00344de4959801a256237ec00d0df91c7e006871e85d300341744e4d801a393207bc00d01ed0f4e00683d29cc300347304ee3801a40ca6e3c00d1b8d130600684c0919700344654675801a19d2759c00d2075391600690d489bb)) (q (ReplayFast.packedGroup 6 0x1fec71b8765005a4afc7768f5505eb1cdc18b82f4872b014c2e280311c6e32c4039850909be1da43ae8115096a44b47b442b384ee0c3c04080690bc610dc97b908f063a049c0bc88cb004e05d40228eec840b098c10282b104c60acc47982b108950ace0c99227110e0c3c463827b1e76193413182b109a21884893895f1e62174430f91a50bfe364c49c82b3072a2c02463c2b104c60c3c463895f1ec223ce2e88bdf241e185c42d48c78326489c443830f1ed6193416e42b18326489c1318087020603ec0508887040a489c18787a912ae31b4158889d04f63ccc2378f34913b3d942378f6284fb17146314193861e1f3c131827d021a12b40c986208f9f341c13d82931d39064e18780810f5618040c9801b04e216bc9818b4684fb081404380a1061e1ea41cd8955056209f413d82931d3a3aac75390dd0ceb11bc754427d861e3d9c7518f6304fa11bc79785f9a1ba3d92158c2b1118d12ee7b0827b1e610c167b582931d5d098e187808104c609ec14983051b0a3a743d5860100360084138891304c60a4c18783050976361413d8e9d0c0209c43d5801b1a06331225dc305010212ec2fc8b088977098c149827b061e3a743d5801b060a020425d8cc515020d542d782448bf30d6c07491d5080f2274310430584c609ec187808111d636cc2038659060a17e4913867523623cc402380bb00363b6413b8eda8ceb09dc6d98657094e19642f192f722be0c7c84788330cea29e22fcc8eb01020c3c131827b0526101c1828db30cae196432182471d5e3a7472b87ab0c02028c1388ceb15ce3a9c2fc8ea50ba2188c2df85e114a917e62e28cff196a211a203cdb304c60a4c13d830f0102101c25d92271cca34fc79b44bb9d3a1eac300801b0042028c13887cf0cc61c64821838a880f101c4754263861e02047b58c49244e3cbc25d8aa11ece1934584835b04ba03a473591d501e623cc131890d017a47dc31044bb861e31249138f2f044a3dac04088eb1b66091c3218e2b0cb2129c6c38c6d1eca0ffc2fc809504ba39ac76b8f6309763d8402380bb00363b7476cc24506b21ad476c888911360ad45184edd861e342476dcc950dda432a76cc8eb06b21ad4982889a8977176402980310b8a33fc42088470ebe16b43f884270cce12ec43785091ed2137c8964ed79b66195c253865911d60c3c684808100d2178c97b843706b2423c33a8e5d9d1e494a715c8eb061e02047b3825d1cd634fe079905098930c3c0408ea304fa3cbc3d586010036008405182711a7e397476b86571892244e48983551c553126187827d1e5e180413887ab0036312276bc7cf23a939761878ea3010223ac12e8e6b01da41426c5c5c5260e308a69fc30f1d4609f479780811b66173c540c60104e21eac0108cc5253e244e1ad835501d234fa187c30f052209e4146808112262a041aa8d8b15423e9c36f809b0b6e16ec1378245002600741788a05017d2a865508d85817a47bc6c24e2b992a09126c5c30f01022a041aa835b01d20a346828291051e3b7c3d580210c0209c41a98d3f87aa1d4c9108a5a9503244c187829104f20a345408d3f1b163e9c8df86df0f8a16c42dd8cc5043e47ec1fb87570d1d362e5508b089a7f0a3c148828d1a0a3b7c3d5809f1a7e42b46624d3f851a3414148828f1dbe180413887ab0036340e32b8c498482178452a8c94950331240818a8098930a3c148828d1a0a3b7c3d590bd154312b48fd862092270c3c148828d0102244c1aa8aa118924bdc69f92271d1a40748118d03202d34fe13c828d110e3e9473a8d031f393126040825d12252a86187808112260d54147828d1db63b7412e8e5d25ee340c76b4913861e0f544898aa116122514268821f21de47ec465820301aa41dc1488279051a18847d34b09998a47bc05e4aa181422a0408090ef01f60fdc38e849304da0a4413c828d1f4e221c7d28f9d18da19341268f9f08de2b2a540c03f198a47bc8604913851e0a441468d051dbe3b6c76e87ab0036027c42490bd198a39748f691d51a0607a407486330c623b5c55084369093087c087430f861e0e6c1238291051a02044898a811892039c58492271d1a408c01785c71a7e212480b4d3fa44e03f4256827705220a3403490871c5605e2584cc4901fa041425484ad01ce2a041cd824704f20a347d28e750b8e00bc69f8f9d1093014c2ec8e3700e61dc442485ef19fe0b3415b8527161134fe13b8279051a4bdc034915f063a0c7c28d81791196049c0ba8027008a3be2624cdb3017a312491391bf0dbe026c653865d0b6e09bc67bc013260640fa624cdb30c862a041cd824704f20a347d28e750b8e00bc6248cf71f39312614682791cea36cc6c384a725ee457c18e831f0a36226c0ba8ef9008a13fc0aa4a8184ba0e6a489c30f051e0a4414680811a0a3b7c3d586010036028c1388913095a2a0431085af260644c2489c28d051e3b744898e5d005e0c3c1cd85c7048e36cc3218c491dae33de02985d919fe2104423875f0ede109c03982cb208214a417b4c49851a3414148828f1dbe1eac051860104e20c3c6d986570cb233ac573c5e314f3173c2df4913861e0e6c203c25d01010e6e47584ad0f510c3e1488279051a02041cd8407122629e407384d1061e3e9c746901d2046026c681826f202e1ef65f3879f862e4bda187c24704f2) (q (ReplayFast.packedGroup 6 0x422c8414293807e451c12e8f59045a19344c140f1852603c41128c5f0f9e180425692868527089418280f1000e035c087821b021a212404385f90c6a48443318b430e320a4c75182e118ba0eb41d78a0a85c30894078810d01423a9c7558ea3000e498406b810f0436224c42487cf058a095c7508365062e0e2c891867513b90a4e00385f90c6a198c38c80f11686190c08680870142089418280d7112621240738c5f0f9e18041498f6705c23d8c2ec85c51b16308c12b87eb1eb2204c1b284a3062e22741c591228bf3001c078810d010e089418280d7021e086c42485f91d463aac326861d075a0b14503461d9d4628f41d98b508bf3001c112830518be1f3c300829305c20894078810d010e02841498f630bb23d9c326800701ae21246f58d8a81e3089462f87cf0c0203c42fc84a7250d17e611280f118be1f3c300800707b60bac25780f1844a1f3c00380f118be18042fc844a81e30894078829318be1f3c30080070bf23a9490b822501e20a4c3e78c5f000e028430082a90556178c116825d1d4218748ea90cf132d18761ed85cf130e0b7430e42e18bf23d82078c2250f9e001c7518c5f0c020f6c078873f1ec2174417085f88e7f39ac7b582a30b8a03b412c86011f0e311c3f987eb0f721d8c46b822d120e1cfc32192868e7f0b6469c85f081e3089462f87cf0c02001c0788f61087e17e62e883838c3e484431140f1844a3dac11287cf18be001c1ed8ea301e23d9c30085cf05c30bac30f40f18b8a0a8c32680f118461fcc3f587b90ec6204c25182e119fe17c416c8f630d620f74050822d04ba1cfc7ac42e188da091c050908911390a3618392c6844b1d74148828d04f208947d3800705520a3c76f809b05c217e480a87bd2046171c21c83828f7b011c84a81108bf30aa4811824d07b617e43de4829808a22122fcc105013617e405a8829110b421c1af87a690533c6444283070602402480383170ce60bbc17881251c7517e605f8cd5008a17e23dec2e101ce408c126901d219219342058e8d20460a8c62288430fe61fac3dc876305b217c41a186b120124a0c1b042e18552408c2e3824d01360f6c01f805d179e04046e181271e32407c1709015017e40a450b42e189d64bc4170830720111d76148828d044a0a3c76f82791f4e025480a80070552408c12683db017a361c3ae85f99e3217e4442475d81362b440db80651b8517e61838301201214fc80344b582d6080a1cac4ad05650bae2e784070c450af641488d68563026c5d5860107b600fc02e8027031e0e2c17581250b7e23d411882bc844b001c15882250c020f6c1ca9211080f18643a88bdb0dda2df21ffc5d10c4509f62ec827c872b2454112430f81362eac15580d707b600fc0808e31031e23d470381251b2a44c463e42f5a01e26da16ec6f723e50b3624a84ae85631984112c28d1a0a001c13c8fa5049a089431a91990c2a0acc7cd82b1017a02ec649819b008a39d477c88ef1f2e171c0ba84f116ee2fac7d1921f1f250ac613c828d0562001a159c04701750ac631a86630eaa190c7d2824d081600f43fe827d0bb23e74225918903d647b4050825d045a41747cb4225800e089426982639b4a467a112c28d1a0a101c0039187095e21d414682791a0a001c112823112be3e6c02385d122d2361c6da8738844b0a3413c8fa5110e193443a800704ba08b44c18f96840b0b7416682b7160502560238ca6810347cc2df4007861e025462f8081040a001c131827b052a3cf469a8e711f0246fc36f809b04de16dc11287c50562041417a825905660adc53b42b384b22b12112c30f012a317c131827b052a3cf436f85b7013609bc69a800701020e6c11284ad01fa04141598233062e0e548438f57059a0adc77982ff15e10e5607e82951a6a09ec79e8233062e36048438f5705fe3bca131c007040a0c3c04a8c5f010234247b58e6b1eda192412c827f1e5e46fc36f809b04de16dc13187c50562041456282f586aa0ace1228eb3031649aa158c6df0b7616dc04d826f198a0d541228013003a422c6eb8a0484c70c3c04a8c5f1eda09fc7978f6b0c92001c0408225095a0b72112c6df0b6e026c13791bf1b66197405e8cf7194d001e102830f012a317c040822509a2001c13d82951e7a1b7c04d826f0b6e2f9c69a83171d66091410d928a800f081411284d1061e025462f80811eda001c13f8f2f01361ef41374225861e025469e865f010236cc662835b06aa03a497b800704f60a5479e8e711ef63dd486e80f31eee12344964007812a0c3c7b58e6b1eda3d9c7b180f304fe28dc79780070bf10816187809518be081413d829504da3cf2102c30f012a317c7b6827f04da3cba0c9cdb3010e1ea20bcc25d236502560c9922704c6039c18780810562081407e8105154212b41cd9169048e09dc04a827b1e7639940bc8f33044a011c2e892230c3e137c2fe8c9d09f63ce43e0850b0ff638dc3b2802d257e3ba417a8f2a844b064c91382b1061e025413d8e650102098c1028aa1088e05e613b84a9095a041407e80690bc610dc97b831d211e05e4465812702ea40ac8528ee8812b0ac4102819315420e6c13b824704c612a463684ad22d2041407e922701ce0c3c0408f6b1cd63cbc7b2822507fe02541598f63072a3d8402385d12446187c26f85fd193a13ec7b487c10a16) (ReplayFast.packedGroup 6 0x1d8c0cc829702ea23544e7807700a2013c35982cf0bda26942eb83150f961f6423c8df513a906661f5835b0cca1cdc00a871f03321abc72685bb1a590666850842b0a1e177c101837b0792066489185790aa1098e235835b01d21854118822d0fce20f4159800701d21854225844704c60eec0d983eb07b60aa438f8091040616ec8404899835e3932443c6d1032a155a373c6e702a60a5a442c05310de32c43f582cf240520f63f380bc8b3f167c41e446b8fce11aa42ec63d0c72415a41fc74f0d72398459646078c0e1c2a414c44b0dfa111a3f3c0870fcd204613483c89017389c68547e7845e08b4118825f07b6001c3f39295215e03a430a919f0e3e20446be880a9023087c06b83db077640ac04885bb0d5d202e11787e7215e0f6c10f929501d2467c003825f0c2a1c7c86483ed045a08c4074919f0c2a035c1ed80070952422466a8df10d5e177c101837b03320f2404887050b623f9c26386928fcf08bc06b875d000e1f9c392815701d20aac7168eb91022011c33f83c50796212c10d880a90231d743f38e2d01d2055c75c82ab0e4a08bc06b80070896041433f83c50796212c05a880b81662b3214bc80b1d260a5c77947e781ae1f9c62d822d04be0f6c00383cb07860d8436787ce8fcf001c8cf8def04be08b41ed83610f9f1ae435d870a8f7b18042df47b9804205aa3dbc0e91ae11e3e25784488ebb001c39fc7030c411cd66f891068dfb10ac25740e381c612ba373c89f059e288c37389c48ceb1bd437f870a83ff1b3c64a41ed83da07fc08846498e421ccc32e461d9aa24a8a2fcc8330dfa188a2efc5df088d16b66528c8688d711ac16582cf177d12ee62c8ca4872b178455343838ea219740ab80e90cfe266a158cf2120a10a4e1219029044b381c10141ab803a2f3a078c74d035500260f981eb0399001e158800901e2001c112827b808e18d430a83950525089613d8224860b1ad415dc2bb05960b1c5598ab70a4e2aba15dc80d11b60b1415d4295837e06d4101422581e2001c15886350c2a197c25680bb008a17e405e819b001208941c1829506090e0e7358f6b04b21872182cc291ee61d747384293817632cc05f427b81e2001c15886350c2a00241128305017602f4022819b04f639ac7b08f6b07063bb213dc27b01e20c1405e819b000e0ac431a861501760114004822505260aa425d8e651e763ba41c1c5c50e7d0a4e149800705620f6c8c4830f8c020baa182c2b1095a0a4a16cc30505650ac600480f1044a001c1ed82b101ce035c16c8047060a0c3c7358f6d04fe3cbc04d80bf0436044433a84390bf23dac7b1802d146d0c3e0788047000e035c0738009044a0f6c13d82951e7a39c404d80bf0436044433a84390bf23e047ba802d04b238dc284850b1efa049c830430589a6459216cc0070562035c00480f1044a0f6c2d682d91cd63db413f8f2f060a0c3c33a85f902ea2732187c2b101ce0b6411285ad1eda3d8418280f104fe3cbc04d80091cd6001c06b90c90222086c05f8bbf008a0b1418785f8860b08943248f6a85b316b400382b101ae039c00480f1044a0f6c151827b052a3cf47388305070619d42fc82951ee630a47c0878f04b20eb416c87b70fe21cd23c7cf7318521d767c0873f84b215ba33ac10510510e0e1828009000e0ac406b90c90222086c1c14305844a16b414a80091ce203c413d8f3d000e0ac406b80e707b619d410d80b5022222141824675844a16b414a80091ce203c413d8f3d01360ac407380bf008a0c162fc82c91ee630a40ba83050e6916b600382b109a64a1a200c83f16a10e0e52683ad177d0ac6078800707060ac404a826285630e0c07880070802011415844018b5a30a407880bd0336002411285f908020b1c30e82951ce215bc7b9461d985239ac7b0856f89e205d439a856f0fe6002c8fe44018b5a17e461480f1017a066c00482250c3a0a547388f731f0209642788175080232c230ecf6d1ed6192449345f9844a3bcc14a8eec8b5b03c41c180071b0a45a443a823104c60aa44c3446b9bc2249a200c00b0add0e0e07880070526011c05d861502ae03a475c868108350c3e0ba87e7060b438c03b429388960026078800700120a4c8cc81030202197c170c6350c2a00fc5e783db175623d40c7812524c60e2a004c0f1000e0c14004829501e200fc112800707b6017420080d70202021c05092610706026c18780271ef63dd409382e11eee11bc69e8acb058a2f148fd8b67076a30b21c1c0070802002414a827b044a3cf48cf84d302ae0e0a200c0f1007e329c004829504f603c401f8225000e3cf48a382311ae2055c07485fb165a470a004c0f1000e002420086350c2a324a200c00901e2001c182c103007e0ac66538263a30e12ba004c2630cbe08947b580f1007e08941318f6d04fe3cbc04d805d004e001c1548f670c960f6c2e182b101ce0404043812701423da49308f63080217641708f65113a17d444c84a310221d7c3fa80090b590b8604d860b224641b423542b181e208941318f6d04fe3cbc04d805d000e3d9c325878f10ba08b412e8f592242260a131c22501e2001c7b5803f07b6098c31a86150cc62f3c38c82932332040404382b111ea16bc7038d94852718d430a8c8e84c70a4c2698087061e098a149cf67007e451c12e829307e60fc4890871d03d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c04188df19fa1c640068b07089d003611c83db06ea099c1bd8e0700190a4e003804f04c60aec18a821d07760a4c1878461101a1d5c0d58089002a42844f241ab803606aa230c007009e098c15d830f062a08741dd829316d243e405083db01ae01f4041902904061b9c3ab913d0d6616bc2dc91032142008434a846102d51b9e1b1847704ae1adc563429387b6026c0d9809120762e142db80d705250c5618a804f0576098c187800711b2238c3ab916d0dce23ec34383c891f70df44f248e391b20c541878263009e203246cc315061e0aec131804f07b6035c10f810f225212b414b88d9059229344e6813716bd23664b48a01026e2a1a352d0e117f50c5615d809b1b410aee131830f000e0c541f780e90f8a001c131831505760fbe4ff83f911f60dd410e86f107910aee0278263057642bc1878b691cbe09644898942862b0c3c131804f057642bc1f78497101a1d5c8b6800716d2397c12c88ab11c60eec8918175052e45e435284390a5e2364816831491c70c3c131875722da238c48ac6870dcd238e027830f04c61d5c8b68b6904b2238c352882d1156001c1c88175125e02bc46b480d81d21f146db836308ed0fbe13182bb215e0c3c027865f16d2397c5f0825907dd0aee13180071bde0aec40688fb8eae0aac722480d901a23ec131830f01d21f14071804f101a098c18780e90f8a250c15d800711be0954489c8ab0a661a9247dc80d01360acc22548df87d6430a406c3db009e026c06b8263043e0aec11b8239052602fc023880c852702d4149480d84c643242548007043e0aec06b896501d2430c67e8753047208dc1e48375212645021f7c64d01e6237a182c75319510aee0038def0156098c187804f07b60e4415482ab20ca1f1415d880d0026011c35983ed07de1d4c12a830511c6111435288ab105a125c49788f9826e2322406d08b229a0c1215dc00707b6013c13182a9043e0c1404d8d7d05750c161dd81b30122080c2db8d948577013c8bc4263809e0c3c463916d0eaa098c15d880d01420c14187909b118d20361b2833b08ed0aee15d82bd809e279c15e42bb84c6231c187916d0ea2001c06b8c5b0795098e00388c7061e45b43a882630136197c649880d213602f40de88c7061e45b43aa804f07b60aa410181690575203602788c7061e45b43aa83652136095440648f586ba3542479c6b5089d2376023844a914f1d3c72243c78c7a0f1a187c04f07b6001c30089150dfe1bd445383bd1a62006c010830f22d249d468e81570e161acc4ff88db8d5a113a453c04f000e245437f86f5118e186430083db0c6a1c2c0cc889f06ce229c908889f009e12b440648c7809e36b245bccd5214922ae45082cf12e1229e4f28254913f18d41ed8755201e1c2a187c3db0c6a1864187480d89222aa41658eb51019227689e8107064a080a405c0a108811ace86582428d4b23741678ae4861f1c2c865819904850bd618f870a809f013c187863505ea46243e280070eb207ac9488734872f42c435242f5809e001c1cb82f522da1d441e242f5809e0c3c116823105ea1c9c1cb918901b6001c1e29211204a324c4cb888285eb0e5c027822d0462001c1e2861705ea09921cbc04f061e08c48c481f30c6a0f6c1cb875120b645b433b8e8e872f013c187918901b60e5c32f8f95072e013c1168635254609921cbc04f061e08b411883970e4e462406d9199010a02ec441899709ce1acc1658dd50da72d3c5c089ba8d6724444058341114d1a5e2e786d2872f183c027830f045a08c48c480db03f207ac0f99199230e18d41ed80070722097c19485cf0da60e3c90f83cb06c2433c3aa92c5092e19dc910920d0d2e361c70c81cb0ab61acc1658397177a085c6038bd30a5226e2369c5fd0da616fa187c04f000e0c3c3a8870322d906ae00981aa910b166435485be907b15b450d48298a5a20464e285d7a3ca2ffa296c8110a6214b44e5430f809e0c3c3ac85d70c6a173c3e24811939e14bc60a480b91f6229419a88f88fcf16ec13a430f861e013c31a8007010a245432f916d254610f438d83c504ce254463b47b79baa2ef2359c9110f422492355c6ab0d651d7624d8bb48d672f2c86f8bcc8d5725b4297852517a91a9e1be83c48bbf26c45958bc08baf4acc8b6430f84be013c31a8007061e1f143ac835b0e690c3e116825f009e0c3c1b04579888e112c253915e861f18d41ed92a3061e433a17ac63507b6186417a456f842622aa287c4ad089509fe13f8ef688d7467c38e8cfc878f03a431c8b2c862b41fc257426b824e44b2131c37b03660f1a0ccc6ab0d4e16fa027c23108d61f9c3ae8007033232fc0278aa50dce1a1c4089056809f013c3ae819908ee08b43f38db68333013c12f808508d61f9c3db8aa51a4a3662028d305116d013e12e846b06b648fc00383eb045a1f9c3ae824707b6098c65f82a9009e43e43488051083240a42828501039501460cd8e5f000e30a4405856f052e20a444c404f8eba098c65f82a91cbe08c4235835b01d248fc00383eb07da08b43f383db0dce013c20b84190cca0a5c0ba91f309f61a3c2df8e3504d61c2c01386af02c61464215843924e22f82027c75d0fce11ac13186e709be32fc1548e5f16d208c41ad80e9247e0ca4116824707b6001c614880b0896111c01888850826125c3f987eb0ee2) (ReplayFast.packedGroup 6 0x76c15a83bb07de0b2c6bc829710b6435c89442cb800e33c4845859e84ab001c381825483ab0144035800d000e0e442488dcd08d60fbc164815d056a0b6c3b587cb0f8e1e243e187d302fe0c2c0ea846084ab01440068c9504aa46ca15bc5cf17b61a5212ac62104aa014464a800d00fe2bbc12242558c42095432c80e905620f5413142b182ca0034165425582ca003431080e923aa0b2a0ebc5cf18cd0596028800d010e01f412a909b0326075c028808704aa426c0b2800d0326087c05088f306090596028808700fa00340c9816503af259411e416580a200340c98255010e001c15882b7092e0b3c67e871b03ae32fc5b483bb02ca1b9a167c0510142353c22742b780a200340c982b11092034c043825500fa41dc6bc42b180a200340c9821f07aa021c12a808300fa040c07d82b119fa1c6415b82e904790ade0068007017e026c18742b180a203ec10f83d5000e350c1018103001a0d8c703809b078e12ea12ac0070e06095431084ad0eaa0ada12ac051010e001c07482550dfe0b3c15880e9000e095402880870dfe0b3c37a83d50e16087c46d830485cf232c05f42cf801a1ea41cd866284ab095416792410c410b3e0288087001a0daa12ac0e904aa1884158c4ad23a9098e8f9925284ab0144043836682af0d6c1584051859e003413180510eaa09544fc865d0e4a18bc173815704811326317905682af097c0ab824485cf004c00d827309910b3e006826300a2095407487c50597222428e82ca84ab0b9c2e7800d04c615d4475864500a21d641ea82cf2566188c32b85fd0f9e39148628255043a02f444188cf1d76234419788a08c97006c3dc464580a20034131857511d603a48ea83d5000e2f6c883457585ce097c2ba835b0c8a216c1ff46458aea0d5464a800d0c7b458c12245e186fa09c22bac00d04c60ac228ec53311350b2e82082cb204d098e028826321350f4e2998bc084c701447078051095a098c02883d321f20b3a1e9c05104c6001c0d9800d244e1c0c6218007056e0f143aa8645071d0ade15b866284c7014484d80511c1e01441318cd5095a087c08888dd1e350b3e3ac91d5056f42d445a4263800e098c02883cb0ea2186430b82b71ca219fc90742b7801a0e6a131c0511c1e001c028926b04c60b3c0749295056e0f0a167c65d0f8a1d441e542b780a20034003825f056e0d5418f8359079603a452a42b7848a1f342f087c51e29098e9358051001a001c12f8277056e1d4437a826322010ade1e58c9507a6091215ac2b7121a0ad458042b7859e0adc474446184f20db2164c8e708c10146006805105920b3c15b88ec8593249c15a8b14858f2ccc16782b711ed075e16382c909750146006805103ae12ee7178ac483af003415b82c914ed01460068051252a12ec0068b0d056e075c4bd44bb962e0adc60c44919b1e0b3c15b88a288d739dc57c43ef87de2be46c781371421118648482b515f90fbe16782b711810c3e6a180bf0792232c5b9838e858f0c3c16343d386aa097a1e3c7951a7a192c3268faa862b1e9c11e430f958a0adc4fd8a7d1d622a0a163ca73056e2a4215ec21b0395098e00386f50dfe055a102d0cb1d65055e13b831f06b203a4385404f991607ac0274061820a03f41014051801a0812027d0d70b6e3aca006c04f00c20284006800702ae46648c481ab03d607e418782bd04c6275c1ca851d192a44f41fc8ad9058e014215ec751057a1bd44f2430f801a055c8c480db00c23e5432f4263809e055c31a800d2332098c003830f062a08e41e283c706ce220c48282cb058e30c21e3c7550d2e391218ac04f00c2325489e430f801a055c8c480db00c2466464742c58b8e04fa0abc8c7058a0f1c03090f9001a055c6cc82e7197d0b160068061118e055c02782c5123230fc65f42c5801a018446386212106036c0ab8c8f197d055e8cf821f08d603a431e83f90e4d0186006800700c2055c16286350eb21f148c481eb07f21cd2162c2c5078e055c16282e721f20034027919f2106232441680db062a04dc0038cbf0aea167a173c703000d0b160ab8061170603a40069083233e036c3109187197e0acc94e42bd8c6a0f6c30b87510c321bd415dc1990e15098e24882c5058e245a0abc00d02ae466415e415780c20034027800710ea467c392815701d23ae433f83c505ce212a030c00d009e001c131830f0eae0aec65f83d30c6a46241f780610dea466a1e9c00d009e32fc003870307a50fbe1ed908300c21aca1e9cc7d123241f21c1c06104850aee003804f001a098c15d83830c6a1f148c48061017a43e48cd4383800e013c00682630576461c832878e861f013c00680e92106018412185af0b72098c0f583050d1d0aee1ed80d7043e42bc15783d3002606cc25d4263801a013c003826310ea462403082430b5e16dc15d8755113e43548b642bb801a013c13188752312018412185e10b7216bc00382bb078a0f6c00383830dea2b3a15dc04f04c621d431a800d2312018412185e114aa0a4e2dc85af0d1d098e006804f07b6001c06b919f055e055c00980651d72098c1e184dd0366316a131d10d031612ea006c04f0576098c187800705260fbc07487c50356003407487c5000e022400a803f00820a5c23083bb21f2216c13a4461862a23e4416431591560b1c16488b8801b03a4050800701ae)) (q (ReplayFast.packedGroup 6 0x1a5e34b878f23a91a5e3c7865f03da42f433187510eaa3254220805f069a090c63b909311064bcc34b4585a0c6161248cc0e5040524567a28fe3053a3b0a489c0071dd63c4414e8e94921b2fec5f4849b123d24267818f4506023ec2199d0ab06650c9e7038326920b093480648fb86922f4247cc3430682277a235c46b139d1b4e36988f913260cac4d148f9866a0d0459f48f78252080a464c8c912d50cce4d88333133923d61a58333133d23ce312851a91db084c4d848eb8a0e049c04748e9824e2562472c75511c9239e43185690ad62942472c8f50cb9238e35084048b3318643a88e8f1c6a1662324c7510c924a6c4fc8867165923761a790da91b7041c07f8202846b1d4413b8234910b221438548c78eaa27e2087c3d9021e0ba417344918cfe1242451c9ed05d9205e31a8df89027403c376870a8b830de417744dd8f4e0902256c0b3016a009a252c3cb102e0f12251c16702c911de1e58fba88df10b481c44618e4a1c22222c8330b9e1bb431144379aba0f2a1c5c68b07150f1e11f839384ee432a1c5c68313350b866ef8dce84f748d41e2426d8e821b8c8e8926883db09b425689450716426c13d81ed09a2379430c87510cc63944319844b2446112477d89a884f709b41c5909b095a0b8491380d704f611142f184b3130d0b8613684ad03da25142688c43071611dc877909b078e001c32180e723320e341708393043602cc05a84dd192a2f8c013844925fe10dc22585d112ba106a170cddf05c109b6230838b0206040423b826d213511868cc807d0716040c463438b9c1e1184256889308ee0a1c84d92110922310c8eb867307151186256847721360a1c30086230ba2110484d8c9508ee0a1c2568c431126020c03e846f08c243bc1e388a31bbe035c17483930716099c75b446f88ee12b484d846f0c321d441438601230239448eb8673168d11be23b80071e863b0401a909b050e18043118c950b8217447e68ec10c86039c25692ff1fa622a42528c230fe61fac3b98813094611b48448fd1012611bc0588fcf033637244d5859d1fa916168e3858491b306542a948d3989a07321c4c38d031e48841c445658b9e369c2b248d1980e2ac2467c2f110e12326556833515310ad615a8ab28b3f2b7c4ba852915d115962cf87ce896b2e1425a4477a136159423b84ad118312cc00cc5cf00311596381909a8a1f26d46068bfb0aca292a127c24f1cd111de46084770a1e12b41ec810d09a2251413d8de5118f426c1e38cf5215224f4331450f88ee143a460c3c711821d6449948c1878e0d948ad8477000e190c0738e7b1f923d0444890651f7d22d601d8e92858f058c163478f8c6a39b223bc8b50f1e01f408180fb007e426c1e391d50cc61c843a88c9508ee44f23c7c78f116b18d41e38e6c9157423c63b478fa13611841e384ad23aa198c3a88c9500fa020c451878f2365228e1e3913c91430f5c101489f8d0e106a44dc55d14d112962528c229123171c01782531cdd1fb63f690ec910311bc25191cb110110ce219802691130f2c7ec451d800e1472416c60904e1207e304870a901b0a6476a47b985360a74769478f81ae11da1d0cfbb1e820a6c7e542898512234a1c9c3a10725147628e8fe28f13001c66942e19e863f5c73e825305c1191640487c489572ea45cb83a317850e861d683b907422e8211ac2350c890f1e04383c70956097c1ac8277095a13444a28149219e37943e644ab878e021c84d84ad0f1209ec911844925ee1e3c47284aa8f1f178c8af881f1cb91e26043850e85c33d0c7eb8e7d1f9e171c0178e6e84db0b841364735800e34ec1408cfa8e4f001c7a082811f051bfe0038f4b05023e2a37ac3a707660ed452046e7800e48a2143c0070dce1bd414c82871e511bd60038d7688c34b6c23046e7800e497234bc0070c9b3eec75f82991e81191630b86191c6a0aea2f0c00710ca3d0c760829d1fb1167e37a85fd0c4515d6350816a8a3b001c5eb44bb800e2242248c7510c32394223bc2e9079511ae4e889ad03b62672230c0071a76497c650444f8b8a170c7f1440f9e36316a1f7c03b1dd50f1e0438e0e87372d844c5853316b90dae5fd81ef176d0cf60bb817d1cc5089e113840e861f028c6964305865e2e4a167c33d06922cfa165c21d13ad0b260518274858f132c28c42b592ce14a455742b1930228c459742979c0e0d8a148caa30d862ba213cc1c1116d095604e849483ab20cc30f419380ba4c2c397914282cb02cc81541578c121782074c3bd06c101463128202801b1b646f1400780a200340b28255000e33144758e6d0f89001e074825502ca003400392a302ae3542003c1d500a200340c9800701d22a9412a81651229001e0748051001a064c1ad8aa502ca124412a800703aa11ac1e48007197e11dc1ba832f13fe0b220eac05101d200340c98aa5056903a612a8165001a03a40ea8cc50f8a23aa0eac0e904aa09e40ea827f8ea219720eac27900a2021412a8165001a001c0c984911b9a43e41de846b07de0d240ea8355167a001c67882c704fe3c5a13cc0e904aa09e43e282b084f30144042825502ca00340c984911b9a0a5c2358349167a001c16382911f3209e47af429185223762163d08b01360eec13742b582ca02f214bc051001a064c1ea81651b9a0b1c0428255000e0d541f582c908d6) (q (ReplayFast.packedGroup 6 0xc346bc478f83fe27e23b3c05f092215940ff84851935182e4588554890b17fc8b242b98f1e017a050c703226d017e40580a100be159424282b9170627fc47a448580be15940508441085a12141ea82b90eae2a8a15cc0a11c821102050c91d00be12445cd87670881017e15c81ff0142124402f82b90f52281406c88a9234e470444984b90436039c2b2846d08823544889842d0fda0ccc90a88a71bbe461c30590bb20ae162c26c85548fdb3ef475f8fcb1f9200dc32387ec8f53017c15c80d91152469c63b40a181421ea2502c5650bfe017c15c80d91152469c8e081ff18ee173c971845b8b9e19fc1008812857312442b281ff13f24224441405f83fe247415c90bd09221594220805f085a02240208a0510da282c824845b20ae277c558833f868a0cfc4d84ab19f7a13c477f4aaf9e823bfc1808fac8573028493082b8913f1a8c1ec8a1090931a1c30d46078c0e1a52248c565113e212424846078c8247ca301c6030c0d124644f849106ae24744ff92a8954f180c31d905694fb153c283484987aa22a4449821f097221240698a7c8923001c2484a8181b2212253ed089241a35e248ec1ff093b247424e4491913e0d8c3b3849108811d9e3b390fb1bbd1d9e0ff8766913f001c44f47a9a4c21ea2493c0432501227e49383670f1e07fc2b28043113e174c20d86871501227e2e9889f061927564ea803b006e3a52493c35d06ce249c45480831126110402f83d90aca2a9c2f18ddf01ae0ba45578a7d02a6423c642860b20ad2abe1ec90d91bbe2abc0538d78955f009c8248c3b025e153c3e74aa78d460f640ff8a10924f110402f856503fe42f40448041124d2a8e8f98802954308a4775492786ce0d7435183d9124e284447a4927941611041b3835d07b230ec95385e321b2242449384650f9e116c2a790571e4a277a493c54d0f9d247648e892709362fc212bcb5516be12645ae424984ae09247bc4a99951e2a2424c8a9094f33dfc7844a698a3e186a4b6c8a706b915964b6856514d243ec5c192a894d329a44b68a791507010c5414a979c8a1aca541c6870bcd29e653c8565150322a46bc85e1094a016406980d720ed29e6534896d03fe1744021889f0c4129a6220896d0aca07fc8e090651bbe035c45485e30d4625945348a7894fb048c8b84a799af217847c484a514ef1a144db4a698d4628424b6c00712d924164828f5a92db25b45344a738ba2134c30f496d892225b2534c56503fe29a46ef844094d343ec8428367069a3f0c7e48abb11c217a468b4565800e159252ac52516e1290655f8ac28acb1e3c520856503fe110402f80890052010452a46058c1218143e74a55985224545b48be513f610444368a0b13be1fa411486870fea3a7c7a98f491bf6044c323921a948307fc3b38440947b23243264a378e02075a518c8ad139a127c4e54a2387b21a8c4194a0b96be23f424f8b5c93531aec4d44565888207fc47290bd00be18843b3874f22d2282c1ea8b8305e2296c6988a110e564c4c83d81eb050e15948624a1183aa1882505ca070d464c4c1ae833313fe2d32503c621080a0d741ec81d48ecf0e6c63b909f045210ac7a887671e9528161b3834d1f863f2468b909f0bd24932269c5b709a646ca4f6c03d13d9243e0f5849485770f6415d41aba54e06ac1ca926e88cb243c23384650daa1f3a4ffd06524c1235e01e88d692db010c02e896d011127ee48a84f1122527e6938893906962aea45ac037116927b601a80391d2d12764928bef093a304a47ad0dd1af1232646488f516fe0ce44e249e79f7a3bfc2758fc486670ccc54b49df97f6247c24f8bfc90271d3c40949dd973e3baa4eacec300663c0a46bc0371d3d21b656288d7093e2b0a3b3d24d0ece21b42f48bf10936304a4dfca4d1486126452549b9949a17a452741d58b9e1bdc0ea49ab97fe2af42f48bfc92db22a48a78c76855f4aac02e92a901ae0aba472c017227d21b649385e91251124621d8d6c83ff07b485e896d03fe12443ac87c522da21b2248c49103fe10f44d5875511ca197435a82a9136b1a948708c050a4a272a4d5c36703fe268e1a68b3c93033c3c7a883011f6d07fe248865703fe26044d141ff892207b44b690bd1a6206ac96d8659087a35b435981ff227926965ac8b5d0a52262a4b6cd7912da1d544d286bd22261a8c4f249a5934a0a1a4d4c6b91066415a4d2c96d0922195c2b249a38eaa4aac02e86b30bfa0baa4c0c75507b21a8c2228e4492db0174955896d055e07ac1b189d71c1125b6248843d1ad91dfe7e38f411d7e3ef47e48eff0b8e19341ba8fad022e0c043bf496b83d207224afc00717651096639842492bb0eb4619469b89321a6a264c00717b90aa631884c8809f0aa4027425b8af6096a4acc007176119ee00389be8307001c0c142a1800e0a822e0c67b0b81255e2a484f50b6211a401085b309b52556042807f004d0f9e00383e6928712746b946518e7a194238fc3d50e3d0c461d78310927b0efc89249338c5235223c0c74323150b5e16b87809183129c5a046979dd63bd41418e94892307b485e8c8f03da42f424891d50c6a21b432f82870e06197c248875925fe0f54419835289231a5c32f84910d2e230432f469786ce1a5a497c92f09362b745f9492f915a14cc494492d92221d745de469783da1a5c3c7c043228d) (ReplayFast.packedGroup 6 0x55400d9171205242f402f843d01a631dc27f85190a2e07ec354889c8117015c0108015011e055426f91710336029485e805f087a039c21f808b03fe1ad463b89651482134c61480c9067e1d1a064cebf1c163ef2047c0a500ae42f401081ff011e032482681911736444c3bf8a690dee27920c8c691112a0d3432687030659032604780a500be10f421f81ff0d6a10348898d510ece229c534408f811e029402b90bd00be10fc01081ff032241340648b9b06662abc4d24191811e029402b90bd00be10fc0ff80c917361a8496583330e42284459e40c988b60d1a047c057217a017c08383d9004210fc21e86b5014a07fc6b686870192023c439832109a62cf44498b68819307fc02f8057217a006c21f843d01a6029435a8d6d07b2137c4ea8107002a40a4872820309ee290419084d31af22cf45b480a7044d029602f8057087a42f4083801b01a6008400a80a522e206ac81492b10191029602b90bd00be10f408380d3004207fc05283d503220d8c3d9846309ae12d40518d7889af017c02b90bd020e1d5c1fb843d03220f5403c80d325521e3c92289e504ce14e436483c888c7029402f8057004242f421f843d03220d8c3ab83d50952041c069868708c6189c25a88730312023a231c6870d021ae49378079010607c405486052552279413386da832325946b640a580be015c85e843d020e10fc1ae86b50322118c1ec810700420c5c18e88db10e602942c184d719ba269435284f11211118e1b3835d0d6a0f640108687011e0c74439419186ba017c02b83d9217a041c00d80d3002a40a4064c31d0405020e301846280af015c020805f0192041c07f807d0322147c19983d50105147e02f80c901fe041c02b807d087a06440d580411aae020a0d5c04106c60d741ea875707ee1cdc894889902aa1a849378991239d0646064805f00fa015c020810701fe0f64041c737004d015e02f843f113e21240d580c900ae2e6c3bf4057913e212402b81ab0192017c1ae83d50d761ae408380ff010601f421e84a908ca009c4a881270d4a147c8728f8f0a1e06442a9451f87aa049c1fb87050a3e161413a8d78913f212402b805f087a1d9a362c6c50b764412424c057035603240ff889f0f662e6c42483331561212651e88c9232a220a3d9c6b906ba0f54508474793160d2c5a440578356032403e80830f66017c0138747087a03fc08388490d0e1a0452080570a0e228613b812680af137c08380ff09ee015c45082ef025204941eb88da914330a44ea890908261fa440c82290119015e1ec8e0700ae080c0c3858690932d744c580270a521d1c5ac47b3835603240ff84d389a621220d5c05f087e06ac02f81ff019210f434887a906c622541a68ab113563f223d4c6b50819116e51b85cf115e1c0c8fd8367069a19320d5c05f03fe032408380ff087e020c03e843d1ada06ac1968409a09a19cc19cc129024a228417741ab86c606ac3d4830d869a355a0d5ca370a0e049c01340c9a2a2102422d830d0356032419c478fa27a27942d785b90dde1a52064c75700be10fc472904d087a07fc035878f0f66271455e80c9068a2cf23d9c90909da13c427187b31e1a3c2c26d854b13c9032635c875707aa125c4e28abd123e2ff410780c916221a9425791cf0c7e26f4504478f93f62d5a19cc3630d221d4c89b86f113c9023e2c3808e8357239422d904d03562604204830d065a1d5c19c92cb11262cf219cc05f087e116c18688e5209a0cb4344868108120f5421e81ff095e08043e792a914124a9c2a68a7c83570c3402f845b087a125c0ff806b150e23f459c8b5f13160ce41078c9b01922bcc2578b5d141214a40d58b58865b0d8c59e878f13021adc4548973065a269a454c351065e2a7a3c7cb610d6e2da21a3c3630f1e2cf484f8347222e2e3a3d9c5b92279153e184854e861b116c20483d500be10f421f81ff0f521ecc454830d095d22a61ea85fd0bf6147c3e780a08f671d5c1ea88490b6e17ec2ff89a9218a243c25747a98b9e0d8c51b80a1145d02367a38f4d011a3cfa3c7cb69150e2d842f48b5e88d345a4349445b80be10f435a8409170631da204d1510811089e3d98e8904a23a7c7a28f471e923cfc7a680930bea089a204c05f081211a421e843f08b61d9c3bfc33316791d9e35a876688b7017c204845b08d210fc47286810f1e1ea41788d792176448c6638c990af60ccc3bf47a98f1e102422d86810d121ea2449ca4104a23bac79f817705f6262a3f6cd7906ea17823d4cd7921ba08e48a4478f80be102421e81ff095e28248d985b70c3709cc6bc454f86023eba234c40908b60d7402f843d0d6a10fc30d835d0d460f6423286bb08fa180c3e784690a9e153428387668c37017c21f8409087a116c0ff835d0d6a186c3b3c9fb0d49186e1ae83d90d021a242578d791412080424a860521ad116e1b389a28813116c906805f087e10f4236840908b617fc0ff8277061910261b3834d1f7a3f247df88d7173a10445d185d908121fa22b2c7010c41124627684f11e19116e02f843d03fe12bc50492ab255246cc7368a5d0b5e16dc63e881318ed0c3622d861a80bf017c0ff8e3317ca4654373405f800e017a15cc43b0aca27e202fc05f0876124415c8767061a2a042b2d2251aa20d32186c7670572017c248856503fe1e3c87d889521ba)))) (q (q (ReplayFast.packedGroup 6 0x1d6e1f6875a89a706dc26942b1856228cc4058984903f44e417742dfa0f61272156c2df20660ab4451480d86aa4bda405c5270a6625fa3fed18721762822207cca5081e321a3dcc35925ed0bfe17f854f1e7d1ece852811f94ce047408f80608f2f0c7c1b0478f8f4e0c7448c477f83e607ac0e4476786b23aca3a3c4e11fb91d162258483088d103e0a5814d081d1cfe6ef84468e4f22fc7a58ff504a639fa390cdb521050e167a78ffd04a63a020fbc31906360e140fb82028deb413c85885068dd7037485b46db841e2c720ddc52f23fd06c60dd81b104051abe00a92d2870b080c1c282ba8a8742442a146a58c5230822aecb5b0aba2d721c6c71b07191956847840c8c8306342a9456394da158c532438d8e461cac4424347868e0e26177864120650d1e1c6838903e619041a3464d8e461cac397888486730ce4178460b891616fa290c49f0a4214bc45941bf84ee06fc0da87a70c15189e0db8bc68c1706fc0da83e48b3f08fc1c986cf04ee08fc11e83150726006c00e903c866f1b442ac433186620cdc1a1832b17210cc619b8b7f06622f422c2c925015e292a2c1c2170f2d147e47389c1182d0cde5b08b4b066e2cea04fc09f21310e861d0898a84ab025c12a4513a5ba207c04844d783d640b40e542dd85ba1bb42458e8e89a7052c0d68067004d13364e18ee712f5118e5de85331361116e1da83a717851096341868b0b7d0cf619e8b3688032914057891e8763144c13543a1a22a26721bbc0af1d810da63938fba868f06ac1784345a3e6482a174c2e9088d0cfe3b186470be10cee0f680bc865b1c2c24586ae855f3a14733829d1cb10a7e14f82af101a3d7a186ccb9177d0ba6254915e853f0abc3dc829e856b406c866816c8523001c82c426d84222e520bdc55f2426346441781dd104e456202fc24f00bd023e2548a7480bf427c127830d00be2a4c54789610a5e14a45458a8d09ce4b2c3508a910eae477c3098a8508560ebc54c917d1511017e02f824f09ce290202fc24f061a023c136805f12de25c44b38975074e0f9c3ee87e1109a214c56b859d05d1017e02f817b06820ad455a8ab31572297429783b50c262aac556849924562342136c75717064b2c19f8968811f093c047826d067625ba136c08f000e444c127826d0a520a446908ab518e22bb456d885f15c6166c23b4291849e0cb43508a07044e001c7e5426d800e2b945598ae90c260e9c1088b9504da1f7438882910d8221343f28ae115ae125c0cb855b0c16112a047c24f12d21d5c965824f127618842cf84df17060d142948adb0c26023c74581751e2e413c6568505200a404480592bf22c221ba1a2c7572596093c49d86210b3e2e0c57286131d1605d478b850522f1023e310901280bf017c047433f865e2a742948a9a867725c44b3831112e90cb615a859f0623001c85c87dd109a0ebc188859d15ad0c8638288b0861b101434386a112750ba61da81830e221baa171c0cd047a377c11f8167214d0b6606b90d6857706ac17942b9800e0e82157ced31eb20a7480442279ad22b120ffcb9507d21d1462741fb857e15a444d40239e4a1954277802283a730041d58b56827704f409d894e831f1bd45a48a1b07622d8a0b0c2111ce605fa0a3c8ad124a14a4490410f86320ddc10141078dee1bb415d408983e225aa03ec1bd0366080a02bc07d00ae00fc02e80890202041c3ab83f907ee27946f782ae820f001c03e8057007e017404480fb0202040c95581070882043c6a8911325ca051c95482af1c62109409389410aa2015c081816106663f0a0b0c057020607b415c8fbf1f8a3f1c7e0850b03a5051e03e805d021e35449559113152e1d3c02b803f0112040c07d810105d2371c0c88027013604ae1e5867a821f015c01f805d0112040c07d8101021e0d72083c0fb0202040c02e92ab007e41946ef8107063a05846a88e30820f377c4658203004e063c095890a80fb051c21f81fb07aa015c083810100fa07fc86288950e36089c02b80fb0876040401f86b503220b6401381ab064d0b660f6809b15b2133426487950976191c74441ff83f60f5402b810701f6040403e8147087e00fc1b182e9063a07fa0fdc00706ce0c3402b810701f6040403e81ed028e10fc01f832106764aa4157913d1f923d044ff81fb013616dc2ea85c7004e0b6413a90c7024e06ac7e583691f823f147d68aaf05c50c8602b810701f6051c21d843f00fa00fc1b3830d05d220d424781ed017e026c190879513f212ea190c1ed14e507fe1ec82e6828f041c0ff814706c62254113c2932279051e08380570206202c1a68057020e07fc1b18fc91aae03ec080807d03da00fc7a083211f76051c89482271dfd051e7de803d1aae066c81484ad0406045408e812703563bfc4f39021028d0c8602b834d020e040c0ff83631f863f240f68d170c8e1cfc7e5422786122d847a08fbd0ffa17a420041ff820e01f402b8103007e03ec1ec82e919aa041c03e8057007e0f6408080271a96232a0fdc0fb02020f6c6e182ae8357049447b419183da1882087c31d021d041e61f805681931cdc0aa40a58a522c7a047c9630656259a045c60520ad017e1a288cc80af001c02f8057002a006c01090bd01a6041c21e80a5011e45c40aa9029011603245cd833309fe355c8e78e4c8193015c0108015011e) (ReplayFast.packedGroup 6 0xd3e5b0834f16952ace32a8360956303d487e83d6886725444798432955b23445de4aab802e00746c390e49547361c1794a9f8d9e387a399c0910e6523fe1b0823306cd1cce18781ca830b23fc57a8b6b16de06145a244a38946412a0eac72b0e66075423048af848e22ba1d8c3b10405199621e8a7681d7082405780ea82af0f540ab8664953b021c53b4339a38a220a0fbc1f7067129de12f805e93ff42c494c9248923709dc53b45758e0629a21f4ce450ae90b4e169834b07d1245e502891685c3015c02f42258bfe4a1a03dc07b00ad052e8db8057021901461708157043e015c1fb87570296014406b8f1b0246246a028c21f07aa042405981ad00a1052e10f82e107ee1d5c0ab814b1e361154112840c8297087c17083f70eae052c20642e183820b844ff814b081a015c10f8357122d27fe02b821f038204240ab8f1a85c3015c10f81c1021242bc4a981571e36048c170461b82ae015c30d8953215e27fc0918a4105c30b8465d49ff80ae087c78d81088c3709e430d491b85c20d8a30dc21f0c3611540ab821f07aa186c39b8155044a199230dc157043e035c78d812307ee1d5c1b182e115b1115602b81108217021c085429381fa1154030422580ae055c10f83d5044a052c1b18f1b0eae042453283f682af0a4c10f875707ee246c022804107aa32944a984b9215e004c30d931302ae35e230dc0410092111a149c9ff0c36246c54e8045043e01041ea8953215e03dc2f083bd05260d8a4ffc91b008a35e2149c153008201140868049002613fc149908f13fd186e48d8041008a42bc00a9295153e216c30d4a9f843e0f548fd83bd153d246e0f6891b0c412a7687c814d153a4a543484a9d808a053402081ed21f2087c1ea8621153a1d5c8318a9f94ea35e254ed0af06c6033420642258296053410f83d51e36042422a80b3044922ee6bc87ed11760bb245ac9ed116923b647691d3177923b610c88ec95372ef44e5834116b92a6619a83411671118638e846095273ea4548c63b0c6e415a546c087236913ce27992f095131c2c18d9032950b195c2cc4a6d94da3a0a540c31f047d29f63d3839494eb254c08480d701ed27e618f89f894e7035484642f58c7e0bd2536c1751e1d29960e087b2947b01cc83c8dda8c1309cc1378609196d28de304827294671c2c18f91008bb702fc04d867a818303048d5415782ae21fc38540c18bb60302517c31706710e0618c8381040528965f791eb162528762998112940f30743098c18940b1c946f7919e93ff12a48a049fb96ba259c8cb8b48934f0e147c789a68147028c30282748103174c35d860501011f9e0499118870f10dc1c3438181460e043f382ba93f332ac385483d96c620f45ae49e99d123f2c809824d1ebd279e5a783ad14411e0660a878117dd268694c912304ea1b542a8491787aa32948578314896f268451f41a3834612da1ebc1a307ae083c48b49e59fc64bc47a949d5994e19ea4e0cfff1d9a0a2c7c649bb819a0d8a1ebc1a3096e26ea16ec2dd04ba0f5a49bc49d0dfd0f7e3aa83de920b2e747a285c71fc123ce01084cb11e523367a892f11fc10e5e35a83968e6b1d54482460b91ce0a1a2b7c7351ab511a617e8efc87b7173c23443d788960f6c2b785cf119a11a438086ed0dee1c0c2e782dd06b61ae433f8447000e182c1eb8936919b23341ed84af14ba30442b748cd919a36ac2b748cd8ade1a1c37686f707b60b741ea8355119915be1ed8620896f085c2b743db85ba12dc1ed84471382185c30c867f0b7e10c44da49c189662892490cd8713090f6e3438447192a26a41ed87b88a9f3c042a78f42816f009c49080b6896f268c30b86190896195c2238751096e111c2bc92f91109269e4d38fde8c4f02f40228626934f4bc47a742dd80ae0b744d3867f0dda1ae435d85cf088e26ae13b860b9066182a4d3c4b30b9e1a5416e92b1192a26a24d2c3832311268e2e784b30d1d2416968866285bb015c16e48c3943a288424d88c285bb112c16e8366919b45a446642dd85ba0f5431091690dda1d4c0ea8057063e233216ec3d50cb2195c02b844705ba098a124c9a3049224124d1cff51e9609447e14989965a403c7304985808a05524bfc25f00fe25d61c9824492e73d2c7e983091e1125c621f825e8497092c12c80ed1d5d25be8d7892492d72d243d08b5c915322a45b0496796ba2d5c2b48b6292c714046354921a05204ba34bc0070d2d24560038914880f185c203445583ea11522c1c0070b0524762728ce2914707b430f46a98d52228a48cc3bb23d10a463a08290921f140c887404f83e6013a469c21b11a5006600c865e88ab079c22a4563813a434a21ac5cf0869078600381e083f727a40fd8562921718a458d41cfa052073a481c71b22d523de0a6814b004d239e3008b4723ad23960f8851891b7145410148d19206244237fc6ff1fa523362258447095e1204215832c82530bc41778129224d15762ae8b5691930d9c02f48bf9b6a22ce75c90828c9b1c6c32648af80ae093a454ca19069e2522451c4310a2d0626216863b091902a60c480a8913f0bbc44ec3d9063620ca44dd26524a11496292898891331bac100907a912710e435a42cd88720b3242fc6eb092506560ca83369093354c8ba88f283933b8c0e448278dd633b42474087810e015a405c25d00ad)) (q (ReplayFast.packedGroup 6 0x9dc20342eb84ee0baa385c2770f4d17e613b85f880cf09dc033448b84ee122a37ec27720650f9613b83e48d3309dc41944f384ee26f2260c2771c9903de13b80f687a309dc465439584ee367a1b8c27710e50c6613b8866862709dc4db42ed84ee1cda15fc2770e15080e13b820285071e2c2638e22848309dc43384248427132c7ea854f1f9a13cc7a141fb83f628e415f8c370ada30d20ebcddf19ea48920bfceb9233d039613b8c8101ca03220aec0071ea20a6c80041398782001c45b817f03ae260450d898b02ba001c78786870271075e13b817f078233541de83eb0ea6347417684c1063245a443f84c882ff0f0405e926b02b205fc13b83c107d61d4c5438b5f0bd22d841ab86b3140a167a0bfc277078249ac0ac87530de205fc1ab86b282ff1bc41e080bd116e056402b926b0ea605fc84f8277000e08a41ca83931dd61c2c1208f1d0275057645b8159000e075c0ae898083af056402b800714da262a0bfc159000e28044dc8a1b04523d420aec31706c505663a98007048e0d541ad815901ce087c87c83f707220ef40ae89cd133a273c4c589ad0e861a6416d817f1396021c43d8a731386075c3788705255a149c3148fb91cf2271c7918611188e27247d884c7083248ca0bfc98b133a26b416d894f000e054c09d92ad1df905763a98159043e0fdc1de839121f21bf40ae83d1043e0d6c19482070ed62d845278ba7182a04dc0c082db0b1e0a0c189870f06e21f543eb87870f2607940bf81a5018601ac8bd42078426081c525476b86521da4103853316ba2e9409b82db05061daa37ec35b06aa1bf45c7415986b60d540ac8b8f133a1bf62998b8a82b343e43e1898b115a0d6c4e68007129e02f405783b30f8e272c24f918d1d92156c2b089c918ee131c37e88e502b11f1e003815302763a523e1c35b000e1f0c4948b6121f2293c05e80af026e3a540a98b61149e0ecc49480af1832001c60a924d231a3b24294855b181e12bc604842b098e478c87947c38f860d6c1cd47c386aa14cc00390f9017a292c2c283b3026e3a5476083bd174a491c16d8ebc83b7076c60a430b8276054c265428385b60e740c087cb0f8e1e4c3e187d3034a0c2c141836c9103262c195899c8f132a64916446b88d6262a0edcc1717162e940ed8b5c8ed314cc525413b833604e44e2813b131504e609b813916ad181e13b86068ecf09dc47d468f8cbe1272323c12f0aae24c22e5c277178d148e97b908f22bd144e09091f08997001c78044558bb21eba1b7c41b0e8e188a16ccff50bb23f92014c02905b216dc06b80fb01fa034c0f581f306de4c6422a8b27009d10de2e585c720010dbe13b82d90b6e035c0698a3701b207ac0f981ed08aa013c12f876713f21bec42d40738dba1ac43474029800e03ec06c80d701fa07ac07387950f1200a426484551bbe16dc4af805306de00bc129889100e6191c3b4875f1a1a431c7f7436f8052035c6ef895f01fa07ac22a85b70f2a132400380d901a6039c7a98f290c8e22042338f48805319ec069836f01aa03ec06c80d701fa07e40f9825f005202d4256844922be1e7c09784cb05cf179c225402984ee19ec07d87890992091c00380d703f207ac0f980e705ce10dc014804712be38dc482851d00a632c42918a3c886f097c406879f086d09be13782ab0a252b4617890b1003a2b2c20149618c6a33e24a3c947027a2582077ced101de3fda4fec67313f9050627d913a81e700b40ba814081db03b40798ee4959f06747644acd82ea39f251ec053147921f618e831489734b9422543898862111a092c1ed05da21f41c481250971255e38f83ca8d8b19cc693439792ae13d420d8015002e1b1208fc1c3023e47c2163c397200508167788517211e2c1428c82c70e361c8c04c809b03d222fc1024acb9282380253ec6f90b15115622a90528e5f012466542d384220b4a313c72f14f907d60fa862691e7005c4794a7f83ea370a435ca3710d522d625391ba91670d6402b489f877a43fa1ebc40b1169037606e8a7e8347068c1eb478f83da198211ec2430b7216bc459823c8ecf1d9c12f43d987b21e3a0ffd0b903fd05ee24f817a901b203412f4827807e209a269c04509a51ee63dc825e868b174c1a2416584360592156d2af05591ece2dd889e8e5307d43d942ff87220bfa083c5cf020d111639187290e321112562c7510d0640c2560d06301792afe2e884850f7f08046c941e18e7a07823a0c5d10f7d15de2bb874b0e82306a2bbcbbf0e7a2f0a093d2e90a9216ec23f84db0aee049a55cc03f1a8d27ce4f98e19092a1c8c918474784ee186430b82eb0ea21a0c7284305808a02ea167c2cf060915be276874687ab47d423089b683eb001c96e83d9209e15bc96e81f507aa070421b4ab7800e3ab4766829d1ffd13661cb84d888ab035c22a4ab59f4212ba501c0471a8d0e3e0c5838e93fb14048844487890e11022afc21507c21f8c3bd80f501962fd45f7855f17d9236e5608ac2871f10241c7467791b61c2a1cac31f072a0e341b2926b215d07de33b81f6901f203c50189fc901f04dc40741e18c56184c0f04a818c521264874438d8e461c6c1c98a80827f0e3428b406d801601b409f450b805a142c71b41d78e06075a295cddb0a564b2247dc5cf1ca6470c3e781d691f3111c23d844a869f27141a788f911f5) (q (ReplayFast.packedGroup 6 0x163c0098501087201c403a8089180a04fc8e7868c81131c0438283f5051101d62c885930b1e01d43828e9b0112146462040758b0206341cf833680e34a0400b850108be15f44584013800e35d2008c43f0872004400984df0a0213ec0388c651906323471e841e80e301c44ce8073a3263832038c5d30b22164c2c78cd719de33a467286a5256a1fec3338825105614d403985728027225c21c843f0b2a39540098c6519ae33bc65e86a500a6094c2e385d90ffe1d7c27987711082039c03a85ef0a621002009c439112e02b4111801300e20a646e840718d4a1ffc3b8805302ea2354038824b04a635ea009c5e7002e004c21c858f1a2a267448e86a500a605d42778d230ffe34a422f90610ee229f42a5889300ea091c35942238872174c2c9858f044634544ce891d0d4a05d42778d230ff634a441287050a761ac497342238872088c3ff86a5051e3592111c5e7002e004c21c858f0ee2088c70a899d123a014c2778e3f11aa391c22f90610a96091c53e88930d65088e3b88253053a088c70d817505ed088e4678574826b13bc4ce40ad887e31a41478c6e8023225c21c843f136e140472a88e5033a004463d87050b1500460ce855b2326004470683211ba100460ba919307fa26743528053026a1ffc3fc8771100a01c4056916f0022088c1cb49b7887210fc44b8e5511ca067c6948c911c22391c1298175133a04f43b648e58b2a319466b8cef197a094c05784f290e7225c4398d1e8cd726dc44b88e50cd626e68378de88cd719ac4dbd06f1ba519ae8378dfd22fe1fe4402916f1bda19ac70188cf044919ae14e8d0e883f45fc3528c96823719ac08d841e9353171420947e58fca295a4cfc43919ad26762c9858f02ea45cc352498d88721a9a4c4c4f91c2125f60038c6e9193027404d88c892bf319466d80030d4924c6018803b18c922162ca85930b1e14dc41088250ebe1fbc44248eb91d62fea47dc5950b1e30942638c1e91d716442c9858f180a131c60648e984b23582472c4390e2d0e5e68d8d29072e348a467c5950b1e129c5f748cb800e35ea464cd41241237b244bc00719452216396842290e70a3c6b547e5a13a45fa38bc0071ac11a9e0038d6a8d4b16542c991528cdf163c5de434d936a139c414433386520d3419986a3261516e638b8b5e8457015c194805e80ab015426a41d383160eec0e64165842a08aa095c5b9119d02963a786c9057d023e30c86170e6d020681b844680a3020455e8bfb010e0144254808f12fa14cc4a28b231a6e0292028c05103a60594095866f0fc620dc439841518010596095805103a61a94353887302c91a9e5928b19075e184c54046a5810e0364254808f195e283a337c74b05a60f9c4f041658d4e0594337808f811e4382337c7e5075e1a9433747e595022fa2353c1ed10ed19be0f68007075e27841a588770fc9100e1148896843314a45fb412b84320144040808707ba04ac588421980a2020404383dd11910846014811083a707b45fe4165843208444ed412b8cfe1a1475c805f0d720d7411c831281030144588800703da021c8a2808103a618fc6558639045e08c406b83dd0b6a2cb420187670256059462d41d384620f740f6919f0f1e19bc35c870f1236074c35388771fb119be1168e488103451411885d30cde05fc75c8081105119be2e99145045a08c41ee866f233e02041b0466f8ce619bc2dd9145045a0f740f6871d0c7e32ac1b0898914d221c433d487383da34ca3a9c753133e0cac4c6478d938a0d045ab41c984363dc408181c88ea70d0419a8b3a824b04ec522405180a221cc57a8bb7043e27144658885112a47ec3a990f9077a0d545078aff024a2bec003878c910b221434848cb910a2edc0a990f90d2101464398bb714f622bc465805102a5232e4398a7b110a22bc1b18317164607b459085e915ea001c4c0488590e62edc94a8a7b0eae2bd410f8885000e08a41fc83f720c62bec0928aff05b63cfa442cbb7252a21cc57a89c5141e04dc0a98a7b000e2a82439cbb710e6221410f80d7252a015c084875707ee28141fc83f71a86224638586b2910b087c06b929500ae04243ab83f7140a0fe400986b290fb03240208045021121ce5db80d7043e07b404381090d22225409c91fa8bef001c309885689e7379c02985f682c71a8431f90b3085628240b184f3239d1db62f2802f0ed909de18b85c0823f09dc08f412784ee049a433c27710f9081613b8204824b09dc092483384ee34aa33bc2770ced032613b80c887ab09dc1ea43b184ee0ec204fc277013d0a4e13b8292827f09dc09f44a384ee128a409c27715091f5e13b8a648fab09dc544438184ee0e020fbc27703ed043e13b810e85eb09dc17a47d384ee29d23e7c27713f11f2e13b8a32810309dc04040a384ee028a045c2770115137613b84dc839309dc0e444d384ee134a1a3c277068d06c613b81b0852b09dc14a434584ee0d12196c27706590aee13b82ba835709dc0d5416584ee0592302c2770c0909ae13b826a80fb09dc03e460384ee180a041c2770105119613b84648f8f09dc54b47c384ee28423d3c27711d11e1e13b88ea8b3309dc2cc467584ee19d23b5c27713510ade13b82b68e8709dc442473784ee204a25ac2770969098e13b826280c309dc03046b384ee1aca387c2770f9d0c5613b8314880f) (ReplayFast.packedGroup 6 0x13fc3389133008a000c10183b102ce14444248a7f1a2a07046a282811ba1007e091804522ea06b40db84ad1e36059c101400f8b2a163c5f7800324b2335a002c003000a337c66b843d000a33bc0028c6512623394271801f001e05f4666400f8b22164c43787e9103212fc08d81150a7e3322002c071000a004402285950b22164c71f84e325aa36c41af87e90fea206425f84bd0236003c08a85ab1b46428c85284592642150c36b8e2480eb164c2c788231b61007e2c9858f09c6007c29b4071800a34ba00fc5910b26208441288190fde12f42d28412800b0014005c6a7000610f40038d64800b00442c88593000a32342718c691b621fa440c84bf0236045400f8c74800b1714018800508261fa440c800b002216442c98d23097e046c08a8d01003f261499080712099002e2e2803108261fac3b187ef10561fa440c8011015607f438a859103b2078c38685930b1e094c0038d6f097e12f400581150b5232c485190a523e217b40cd90f50ae20a6c6ee40058022138c05640038b26001403a8003083e1d7c3f4801f191a38fc43785f304a6348a00fc003083e1d7c3f480750022007c6e28c89024e21bc66f84ed024647c46df401f824e047c09a801f000601d467785c50111049e001807509e226743f28c96803f000c03a8931083e1d7c3f481270b8a007c20941278006049a09ac00300ea24c420f875f0fd2137c27b84130b8a049e6778c97026a391a08fc1270021000e465811f000a000c6de92bd19bd000e03a917f0ebe1fa408f80050022000c6728d231b6202b627692d51c71000e03a917f0ebe1fa408f800309be13fc6d88cbc8007047c0018011007e4ae465e40038ce201d48bf875f0fd2047c6d884ed161633a40568d9b000600442d38e4a827f1adc128911e823f01d427887e51a5e01d427887e50b9a22140bb880b1b8101d603a80111ba637f48bf87f9100a232408f8c9318fd047e03a80111bfa45fc0028df3023e13e466887ff0ee2014c47488d4823f01d40028df3002237dc08f8c7f026a3344093c0452575047e03a8dfd22fe00443fc88051192324c6e940dd810e2ae2056c01119b6049c67440898022049c27c895e800716542c985c9230a000c3fa84230fd2384a03ac011008e001403a843f058636f203ac5d3000a0044837903709be13ec672899d191900160028011015a137c27084e500ea04fc08d808920de047c6fb40ad800a02b440d87f701ba02b440d87f7028210fc20f4141815a206c3fb917f1b8904fe40d87f7000a41bc06ed17f1bf902b600285950b22164c8b3811b097e12f400581150b52199c21487fb104a164c2c78535015a03746648cef0d6e375c66640dd8a0a36348278071264102b6008898500eb004433e8cd0800b16542c8859309c602b425f84bd000a01d2056c5950b26206c3b287f70fde108421185a30e5902260088d970a2636fa03ac00b0b4a2b54211401f89e213b467440118b2a163c5f7858f0d4e225c00884a90b09004692580750d4e004420581fd0e2a16440ec81e30e1a164c2c7808903a214e41c88c0d180a001c0c688330396249410e866f20be1f8c3f0877b10a6129c2158c13003e194a044d24b0d4e02b43808088815b16442c78c0d24961a9c253855b0022225c38a87130b1e15f405680071826305c3098e290ca2171440040ad8afa15ec92586a7094e156c2c7847b0a92044c03a8011081607f438a87130e1a163c6798e1b08a21f9461c8c3d0c9e21443704089894e188203ac0dd0ce202b4899915501121a9c2ca858f17de04fc03a919103e2050433891330e56476a0a0c1f30b2a163c5f7842b092901d62c79155011204fc8d58ba5015a2fec098871303be07643868c1700ea037433880ad027e163c2ca8bef2266455404486a7235a1c940ce81410929067606e8671015a4874899413f8b1e16545f780dd0ce202b489986a7027e050406e8671015a44cc2ca858f17de455409f858b038a305c2ad8089036214440b48a09092a413c5898633198e304c0f08ba4828307e424180790d2104fe8aa80ad0112496a06ec0ad22aa0224098858f1afe2fec06e813f0dde15640f8858f0b2a2fbc2158518827f04c404491550b1e02b45fd80dd0b2a2fbc6bf858b085627ca06ed1c70b1e2e9438981df03b21c3496c8641182e01d603a8a4a815b455404485930b1e140c27f85510aa61c8c0f8878b180902262ca858f17de1a9c23d847d1afe04fc008840b0112264406e88290d42254402088f881131a9c23d80891afe04fc2c8858f0a2e473c28c872303e215540568c34827f022435385910b1e13fc6bf924b08f6145c28c872303e2155460640898b26163c60286a7249611ec9528503239e20a203ac3a5034d01c62c885930b1e140c27f9299211e3102009c4ff0ce243aa008c897002219ac4398d7f002601c4253808900e902b6625853113d502262c8858f181a304c2be8c170c42184c7014075802235fc038842b10e6225c335801319a2163c6fb85390a3213bc475407190e601c446784ae80e319ac008858f0b2a334404389d302ea31fa009ccd10b2a163c5f781fd0e2607640f1870d0b1e12a42158de9124a001c525819f033a37dc6e587050b16305c26f86e5133a1dda008c8730cd6004400984390ab614e42e98d7f0a3201e40a040138cd621cc00885d30b26))))) (q (q (q (ReplayFast.packedGroup 6 0x7c6c189748077008c8fb800700161c0c00f90f9000a1d1c6c392230076002c30b87470e021c0c52c85cf03321a4c98a89e30ce2390c039855d134d0266011800b0e061c0404c8009231204d204cc023001608b404c41358b9e00248d2908281331c0c00f90f9013200ee1b089970075026634389208047002c2e7922717563a1c339801b84621ef2005c01b0d0e31dc005802301fe178433d801b0d0e43e447980990572265c35a91a114ed026600d802311e6002c07f867b0bc21a1c34190f906c202646eb8e86813308b49664023800e006c343868309be0264123801f21f21c6c8fa8a9f0f2e04d4356899705de2cf425d8095004504d6608801a824f14a42998bd8823f3ee47a983011e21046e3568c768007000c3cc411580060792088c0030f3903fe37d86f1057d008e59e8f411f7a070455792f08037002c13f800701fe026400590f902220454010801b0136448c0e88e9b0df61bc422f8df1057e008c35c8e452596047a011d2190d2609c42e98da9045a008c1988c9a8037008400d80151af219ec0de809d012e1bec37883d10bce3a6c3d382bf00460fa440841158016007c87c81151af219ec37d86f1057e323c05641158222001c07f80990016091c00f90f9033609d489185b70b6216ec36592190c0a3a6c189874f1c8a0f5412f86a10dfa415426a811b023e06cc25a8115024e3bfc5578fcb1f8e3d047e284e9026a2dba093c007024e260a09ac6110f45049e36986ab0ea6008c4ee8521037625c4789411f956e2cf448984ef0ea61aaa08dc25f03ce07a432389548223026487c8e8723ee0efc54f87ed01361d3c90c82731b5208b44cb82b8820735e40e0867a81ff007c07f89210bc103fe357800b21f20efc37d86f1038206e415f8d79015a415417689548173001c90340998132002c37c86ef057e1c1400f90f9015a00fc4ea40ad84be1c3c3cb406392aa10f412a400b8016018c056863f1af21fb44044063815a002c31f8e8700c502b600580ff0b66174c08180ad0222070405c4111815a06f431d8637084a3e8487c811100fa1cc4450826b1d3605a40b38ced04c9044600f863b0c6e10942448e9b1b0e117a081c63f237e47dc00f8aa28173165c00f863f237e47dc31d8637084a3e84319800721f202b41c881c7004602e207fc01f0c7e46fc8fb863b0c6e10947d0863321f208043388597015a0e440e381c101fe19f401140ff8ce619c400380b9869e06145598aae815b18fc048400b817202b4005872b21f203fc18c86350dbe03ea07fc00b21f232ac07dd1c5097502e6005872b080902b604c8e2118ae35e2005c0ad1c42002c00f80891af22f944b08808815b002c04cc7050bc1022624b868e80170ca4003801f21f2002c2ad857d0afe1c1496a92e51b0e117c0448091a37e19ea044c63512c212747ed8ff11e1213ac1b5400b8e4a43e40058639107e36a2005c00b003e46fc257801f093a1e52005c461037a06cc395801f21f218c4120865f00160d84044843d0f51022657583d107b101d603a83ef1e8901d601e80391e0501ce2a782ff08d23baa031c8091af100ee0038368803f018c343801f007603f410d90f900e60d841b380750406061c11984ac80eb43e4031868700e60d8401d80b3016a381a039c01f0076040c02f810304bd018e00f803b020607b403187c307b601c635c8a7680c701c410d893d003e00ec07e80b3016a07b487c80631c0e080c03e8187205207548fa9315064e08ec48d88fe80c700ec038821b127a02cc87c80730e9e018c0d991f504de19ea031c67f0d0a007c01d80fd043601c443e8103039a1bc40314073a4320d844cb8091097501c600f803b01fa02cc05a857f052a1894206801f0076040c05a80b301fa0a54703821b036a1bbc342867f00c729dc3878eb914e100ee01d80630afe07140388c5b01ae17840f6878f22d21bcc44d888f0c1501c601d8063038a15fc00f805701fe0722031c08718b6411c1df821b0fa61c0c6bc403b80760af40438ca48077021c38285ac803f052c01d801f01f6035405a928120de234c38180288077007c07d844a803f086c043811080230d6c12f400b8c92001600580050ee9003e0c691ad0ab215ec667400b80161d5435c86990b9e19fc4cd873680171d5435c869906a500160058005087e488c3438c950ed6017a002c1ed05ba002c02b84070cae173c0f68d830c4617f4002400b801e10fc005400f83da361c32b800b007e1cec39082dd0325002e32b825f05d617f438740058eaa097c3e340038006003c6974003801e002c64b8005000613c40ba8074801f002c002800f02ea25f2007c005000613c401d85930b1e208c4d44003800a000c008800f1bd236ec023843f0bce320c27d8072801f263438b4005800600140078cdf133e3342007c005001e00440db906f00c5003e0028011001e026c38381c120de343c6a082811b95003e0078011008a007c038806325ca174c2829183184e40bc46c407189fe45d2031cdd30e52004200fc00f002201142ca858f035a070c26992bb0192007c6f98dd31bee120c2708c1e803f00442e991830aa6309a007c00313710016002800f002213fc0918063003e06dc81a40638022048c4c880450006025c375802711f6018c2768988803f004427f86712266007c0228071013206b405c40718022) (ReplayFast.packedGroup 6 0x1ce20ccc329001208ac0c38199056e433a0ccc19304bd061e194861c80fb35e403e867a830b086c8f384ad03a205340e7417ba17e112c224841708dd05ae52e8cc282971b7432186210c26029400383b91111050e0038c0b18c2300a0a0c7470d162b12094c567192a221a07bc1ed23aa2442052c94f0ed2293c52580f70252253c2948a470a5e29140528689029605043508329000e1a1c0a181ef146a0d5c04386a120ca477a0a5c497152626fa0a0ca4b129e02940438a4f0a52291c350852f148a04a419480f7000e4a543438a350d12477c0a1842b137e07ba052ca4f1496253c2948a470d4214bc5228129065203dc5268007118a127c0528a0106b628d434381ef0d12050a052ca4b01ee29344628a4f129e14a452386a10a5e2914003806f014a290c0658d190282052a052c94f00de292c07b8a4d093e293c2948a470d4214bc5228207000e472425884c70db62924506817b0c7e0294528414b8d0e050a0a0c5af0b62415a094c129146a253c07b8a4d1496001c0a08a29066a09b43f18837040e1d2452785290a5e291c52286a10d121a1c0a185a1092e26fc5298fa88287156c2b38283098e1aa43684129949e2e6c4628a4f0eae253c8628b0f03ce07a41c88143148a1a1c0944143949614bc4a7412981ee29345258a51212e14a42ad81290acd0506525894f040e03dc5268a4f0a5214bc5238a450d6a423c9158a5d0d0e10742588a49148626fc52885670d8218a490985eb0a8e20ba094d1e1148d03de52787551496253c294852f148e291435082a9057e111495140ef87863eea048c9630e0212ca02dc0f7000a02440a040599a9a016c02c409181221d5400280ef048e31e4577814306b6192495188c70c5e415c21f8d9d0251050e002861c8123001463c8091254504a60f68d87124204a20a0d2a3055204d2077c0ef01ee18bc318905700ae04d622385d3010104a68268128803707b400d80bc825b12442778f02820f47b41b340bb867610e433280bb094e10f407b81ed05ba15e400481ed1b06041c1b385b506c241141238169037e04a4096818b207e06f41f2412da59a0f1433d41299792001c32e91bf109621c42558212820f29bc40689ba8177129c21e81ed008a041c05d915f012e026c8c4825f05c5041e07b8107038204a435784ff23de22ac1b04129808a07b405d410783da299a077c75501dd0406002875501f70aa432e40f7800a1d5421e916d0f72377a077c0050cb903b63a384b281d303b4077405980b201f201dc3fb0fe61e144f78f4d02860bec3dd8f3e8053001c1574023803a47ec01186852089008e33980230d9e3302011c01d23f600ec014801d0e12021c01184b90219008e01181e703d20184014801d0bc100ee3a790448053008c0f481e7003a19cc37b86ed0f1e04a418d89ab005201841434029829604042244023803a07b4339803b00521bdc376878f00460d1c44e88a2805319cc01d801d0cf602640fc80290fda03da04cc381081100ee06b8a2e8047080406c81f6803b005c34586730e0a1bec38186f100464ab417886f506ea007401d817f12e9008e00b87050df61c0c01183bd145600ec18b8cfc8047002400b86870e064ca418b80fa802f02643819219002e021c01188bb00ae08b47938d78802f03a43958673002e112c2238a7709020c5c90f915f193e146a074c0990df61bc407f810714ee0c6c07487d4820f03fc1918703010e008c04c92191175026600b86fb0e061bc43398685013239149568375020e021c01187ec81331c0c37d86850ce61c1400b903104023ae404c8acb143e1c0c6a880871166008c3f692ac820f0bc400e90b1193e4b14223848b0b7e2b445a9860c802f19cc38185d30076041c17880170bcd041e043867301820c5c02f40c18d261a8c1ac88f0813304b483484d90182136a01dc67300760bcc00b85e70ce600ec1779069211e3042031c95b129a0d0c4a4403b80460dd46bc4023801202f200fca552401002687c80090036015c02f835d06ce1ae4342802300c6007c189867b0bc208e4966401f807643e4004805700be0d9c00d801f0c922ad2031c03b21f2002402b805f06ce006c00f86490d9e2ad4387403ba1f2002402b805f06ce19fc1ae803b1d0e0b946eb403b8046002400f90f900ae017c1b3801b0c9221d401d80b91fa500ee87c800900ae017c1b3874f0036008c35c803b057e018c91c882d0cf5018e22486c922bd00ee87c800900ae017c1b3801b003e3e840444023801243e402b805f06ce006c33f86850d0e1ae41df80ff1d72202402b8d791bbe020200dc7030dda1bdc380800921f2006c0e8802306ba0d9c4538a230d0e20fc6408cf480470024170401b8012015c02f80090b9e1bdc87c835d06ce288c002861e80173bac788829b0995002600585cf0e061c0400481d1050e180400d8673209e1ef42ee81068037002c30087030dda1bdc74388e704ea006c15f8f1d0d5d006e2e7866d00350026003800b0b9e1c0c00f8023001201146a380631b06361c0fa80bb03f205ac01d85150e56193424a8617095e24da031c0090016007c02281f501760c9401dc7c30e8e1aba004c023000e002c2e787030dda1c0400f8009007602648d287c3044a229c09a806305be1bfa031cd87095e018c53b41358d5a0c6c0398ce08133026400586ed0dee)) (q (ReplayFast.packedGroup 6 0x19432b826280cb005407086590cae10fc03283ff00e21a6200ac015027a41bc04881d3000e002438181a10149074e09e89a2802b04f400a80e703a507460d081d10149074e05e8009134504f62e883df0ba21b1c81b862124ea04f207bc43b00bd005600a80070ba2188493a800901ee02f409ec703050d03de2e8861f24ea45a43108013010e2afc08684d1206e141438186f724e2095c039833d224e1eca00ac1ed000e004c2e8860f11fa00544958623076a24942fd80f707ce1f7442681d2802b07b42e892110e8e002400a8545123e40dc052813d0d2d074e2ce86e8802b17443d592750c0200541b741cf878a00241e141cd8ade3fe42718fde839348b43c48880815b256c1a08a3e807b02b41b34035807a3b8401a8f6e807b00f4702403393da3a940198eee83630024052419d86aa0b2a0aec6d10b3504fe00a861521c904863028b2c822f05d478840b9800e05747eb406d891e2a9c2494049800e004a00bcfbb0d6e3f5a009c06d039e01242e980b9002604844b9801d13ee1ac400b84fb1fe2137c7fa8f4b0b8e045c09f8e7f08763f9488d88451bb504fe02485d30172004c0908973003a27dc3588a791f863fd47a585c71e1200e408b806d225643647f2412180263c24024801709f63fc408c84df1fea3d2c2e3811703a64b1a08bc06d00263c240ba819c802f01b402b80b900da01242e980131e121c9c08b8ff309de2a2c00b8972822f02e402485d30d8a40dc37340b99e963fd402485d300263c247da8117060202e40908e7f0e4e05d42f282c50f4a1dbc81b8077015e3b22090cfb501724adc02440b980da137c02b8f4b1fea004c7848e7f0e4e3442036c0b9048e3fd402485d300263c247a580390b8e04fc73f812102ea3f4c4b988390f4a1dbc46a807700da40dc567413f80263c2401c82471fea012421d825d05b23f0c35b83071b7104867a580b9048e3fd402485d300263c2473f8175002e3ed45f584ef09ca3fcc1908ff0802f19cc00b8694817302e422480131e1239fc0ba804909f63fc408c84df048e3fd42e985e302423d2c2e38beb258e3ed44b986730f3e0c5c6c485c10b7e3ae438781b08243097c05cc0131e12012427d8ff10232137c1238ff51e9609742e38fc302ee0a32024c013039a202c2254013a0de004c05c879517ca0f8c7e9401380923f6c7a581d325e2004c0908fb505fa3f4c3818190824319a4009c5cf00923d2c7ed81d325e236c43f587631fea3f0c53b86b7027e0be41818013008217c42ea82d91f6a3f4c32181210ce6465440181c883a7091c0e7c0570e4d01267a580491fb613b42718ff31fe2073c0248fdb09c63fc4276879b1fe5012626f80490bcd004e978830300263f4a0e7d2a51fda3fdc2fa89910a7a24d43f487f508ae024c27c8ec8839b09247848fc31e9623bc7ed4191832241bc16e41c9913222fc29141bf82a611cc04741bb831e11da05dc0bb088d06c64fb92ad1c6a00748ee41a3835e06e4101419d80ae39fa0ccc27b03a105fe2428d590919057e1e88aeb0c950526004815281c345942fe862108723c1c242812f029212bc1668a0901c21bdc3e54149825e45942fe91690c421984783843f0b9e05fc0a487c30e0647ec056414982860e3433a91fa828725b41b3412f887e29da06fc0090c4101f63aa863522da037c31a8143025e2e0c0a4835b00f9052609781430eaa45b431a89d71be207ac4c3412f82921d548b689b30c0204bc31a806507960014143414982861d543b5916c82871d548b6863500ca3252097c63502861d548b68065025e325482b4143825e18d40a4875522da001430781ed00ca16dc2d885bb0d3218045118739134a07ac06d902d252215ec3bf80190722001c0d1855b0d42125c0cc8bbd07c21f7c3e48b8b02be050a0ccd1970f6d04be3aa916d0c6a037e03282b70291036e0f984d6816f08740e9408f800e3bfa03ec7550cba2694300905680cb023c324404b848e015c02f8247033a1d5c03283bb00fa07cc0d8804a80fb091c3ab819d07d601941de83bb00ae001c44886d900960b4405b404b848e1d5c0ce83eb00ca0ef40cc83bb00ae001c03e88910e161c941be86d9122e090c841839f016e0de402540b78ace0e12025c1f909ee14040978db5017a012a03ec6b9077a0eec1238057000e1d5c1bf8197057e21742c481fb070901960ce83eb048e1d5c0dd8009037e06641238009033a0fac3ab82ad20ca01940f981f901be035c1c180db1122440c1cf857b039601f401384cf016d01f61238057008e111a032c0090392019438580a323121d9c03e41c980121acc121823d0b6e440c1cf857b0e6506fe1238757033a0fac0dd800920ca06bc448870b0c4e0c541219103073e49bc81684c083770f242cf81b58d7203fc33f86851d7106c68fc87070d66428411e41a7a55a01ca0cecb0f048e1d5c35c819d0b9e1a640d38df10e6e32542df41a78b9e1c9440b8df9107e470a0cec75707ee087c8b580bd0bc1066611f8315127e0f1a0c3c247118e45b411f401980320ca416591c48033061c00c85bb065226ca00cc187065200642db89b280330ca498586a30e461d54115897f06520b2c0c3801926161a8c3698497033200144c381f303d61dfc0e583910ab6001c8cb922c8333061c3aa822b0652066412f86bd0d121a7c34e8193205a) (q (ReplayFast.packedGroup 6 0x7e425140cf843e055a066c045052502de2c1841503ba06a441840a981b2021c21591a9234e110c41a8b34804b03344e6813b13a202a40a5813b13a202a44d8819d016e009413080a91362272c09d89d1019a2734003919d13b2465c3ee88ad019e1eb410d80d901b602ac30982a0816f009413080a913620f344e580cd139a04ec4e8873d000e156c8d18569138a02dc2368629093242248d6864123561afc26389ad138e0e648ce87e30fb61f643e8811106e614340ee8478816f04ec4e880cd139a184c08580cd138602dc51888ad027627444e580a91362273439e8007233a0b5c3ee8711109a1b8a05bc9cb027627442b489c5234606342ad8087095205ea012c0a911da26c44e580cd139a04ec4e88007016e078c012821b0342156c8d18569021606344e2919d03961f840a6885318aa2db406d89c302d2358a0d0c0250436078c05b80a911da26c44e580cd139a001c49989c301b2036c42b81698c5605a2012c0cd115a078c05489b11396273409d89d1000e042c8ce8025225e05a44e1410b82762744054819d1361036e24b810a816f03344e6813b13a2184c05488ed136203344e68007016e270c93886290342358a05bc0ab015223b44d889cb0276274406689cd230e25ec59888ad043602d405980d9075e0a9414889ad0fba38ec4268e0718562724939800d038e27fa054c9cb0276274406689cd000e184c0f288ad03ea25ec0f080a901561e448c389c28153272c09d89d1019a27340f288ad13ea029410e8613016e26b41d186c322ae468c92189c50ab606340e580a90e1623da054c9cb03ca22b406689cd0276274405b89ad0746490c4e286130d86455c2ad89f5014a07d44bd80db03c2468c054844d08ba28ec4e141e1939604ec4e880cd139a079445689f5014a184c05b89ad07461b0c8ab855b2346262c0fa897b043a18840039123235a1c640f0925712d102de0fa897b139604ec4e880cd139a079445689f5014a07ec13381f70ab615a405b8919138a360c47b41f7939604ec4e880cd139a07940fb88ac83f7272c09d89d1019a27340f288ad13ea029462991a303ef0b544c541f5939604ec4e880cd139a079445689f5014a28c430980070c561ec443c8ad304c226b462991a283cb04ec4e880cd139a184c31089cb000e087c0fa929503ca079c052898b076a3f641dd89ad08d621e4116897a83eb04ec4e880cd139a184c310800712d2495c4c541e78772385a0f2c9cb019a125c54680ce83c704ec4e880cd0c2627320f0c13b045a4a44831846a83bf084408641a1827627440cec3ab131505a68c3897a827704ec0ce898b034225a40ef8361139606744d88007139e149c4e386ad02d203341d3919d0fc61f6435a90b3083a49c411684cc83bf067400391c51362262c1d380091f7600743818aaf116e2cf20d0c19d238a262c0038247045245da09ec0a502a604f20cec0cd033a25a40ec81a1115a04ec4e789cd000e056454a80a5017a02bc4e5869b1d7e270c0b583a083b3056444a41a180120294456813b139e06744b480cd000e056405e80af0d6e3afa0cec8af033a0d5c025419d931608a406689cd139e17a40038f50827700240668007014a06744d6813b13961a1c4c589c50ad648ec4d883a9232e438424b92711f423ea209dc0a50d0e262c0a9813b03420ecc26541a1814a1a1c09d8153138a1c1445680a5017a02bc74c856b1395067600480cd139a272c3a480a503021a1c33f8685131604ec4e2839d0ad636bc5189271034210ac870415d86160292066c15d019a06741e081ed017a0ef43818d7904fe29bc404419d931605748f780a5076605748f781ed014a22b400380bd06ed033606689d1131605743ac81ed000e49548f789cb0392029493683b71faa162c2c3819d12d207644e78b83030d07663588363245631da0cec15d019a47bc4e8898b014a0edc00389cb24da3f542c381ed24aa0724839835514de452c23540cd939627440ae81ed115a077c4e180cb0936160c052821d0776076463b846b1346067453780cc83b307640ae41dfa23a05720ecd29112d20fe402541c9802a0b720aec15d238a0ccc57781c882bb272c4d8800721721f8c41b874d03da22b410a815d18ee20a40ec81df0b42125c49788c10856005422041df8ab6468c91584c7253211aa0ecc15d10520e2c0ae8c770ea219743a886190c2e1bb43a1415d939626c400390b90fc620dc0ae90e10d0e272c4d8800721721f8c41b815d21c20aa44e881d90ab649b48d18541031a0aa43aa865d192a10d20ecc7550fba21343f188371362272c3a681ed115a08542d084970cb6183c1d786e882bb26c44e5874d03da22b410a81d902ba168424b849b138618cc7d441d98d421d54364867f0d0a266c15f415d93a2468c2b489c50d12131c35491a302ba49b2097c07114ee10ec00a812f0cbe001c0ec805d002612746c3882683b301c400a812f0cbe001c009806d193628c49268349141501c6043807083a70954257406d825e01b20d0c2012585024628f886280db012400a8d510ba646e403880870876010c229849d141601b442f81eb14620684048832f1706241c5c5849f17190686493906f011e04dc55580a4827b04ec047409194162a6c1a088d080e341bc003833d04be22bc4b44065800e27ea00ac01501c2101c00a80e10cb2) (ReplayFast.packedGroup 6 0x21c0f68fd9022614bc0518051004e103a067c02500f601cc07183cb014a04dc26588b70bc1033601388b680f701cc24b802516ba033441e913512ce14cc2ad8b610a5201ec5ac40cd92d62d241d78b6280f701cc350878b098e01ec94c83c480e701cc043825f019a049484f4073819a049484f821f010e01cc8578109024a038c0f6815910b6435c6bc4073819e01cc00387d701fa0334092821f01c607b409c839b213e0d542048105023d033e0398025000e1f5c043833c80e703f410f83f100e6009c067407381fa087c03981ab0a7e0fc2039c007024a01cc1cd40cd810e038c123800702663644457812506c60c74066821f07a2018418b831f03da052c62881550e3e43dc42d415585920c3c52d80730b71052e092808701c6001c0998d91115e07b433d8139020904ce1238071010e42bc39f4125a52a087c1fc808700e245e208bcf8510aa396a087c62b160503e601280871cf63eec0e080f881bf037c4858d62820b07b405fc025143a281a04cc025026e0292038c0070ba610e404380710132106427d868718ee14641028952813341bc2e980e3010e40dc041c0f5004901c603885d30952038c0438083206e254c2f081ed0d22049485780d70949020e038906f087212a4071808701ce140427d80990146020c02d8e8520023c447fd850b1fd5020e04381ed01ce044c01285b914da14cc2e18a070d02473c0418eeb1cc63c1401782531479020e35d86b9010e05d47408e67060239e404183cb022e0f144f8821b01fa043c1bc838e81070fac1ab92950096020c40f88da8147132c5668024813310e4071808707221784082809907ee1c6c3ab91df18ed026607180710722178408280fd08322564280906f0136026405f818514b2182450b8e3b046e08bc0518364824b1aec303411783320f2a02dc05b1d21020e041860308ce192c1b84107822e3a12056c0ad1432252419a8a14815b02b44a6832b129502b61a0832f144d018e4548063069202b207cc175011d03d648981750051035625780d4815312a405440d186b61632063d1ab235a0f0a037c49d085605fa036c657002501460368bfd00a201bc4148107069901b6028806f0c86277a028c829010e07b403784971a66014487380b505cd0146028929503da01bc6998087092e3874063806d0895031e94a815d0d720f2c062cfa101fd01be028806f01a22ff407a80a517f6079c60080c5031a038c012814b0bae156c287874f136a1b3435088e30e120afc1ac83c313fe3e848d5819721120e1a062c0d117fa03d40528bfb03ce30040378051000e247c05e8401024a03145db81591d7d03165ff8bfb041a1d240288247111622340b883ad12ba03e429987e303ba031406390710ec21e4c0d2813316ad049605281e718021d243a78125176e38747c88a5f17d22c440b190e0824b0144003835b1d7d03d607a8bb701a22ff40378bfb00120c4460040f590520874948805081a3014407a812517f6009455280d0824b2edc0f6891f000e004c00484a718022fec5f483af019620a403e8b110c5a0a9a07ac1ed123e01bc00380a5017a10041048125176e38741f087e30ef603d40658be9094e004a092c051000e2fec0128ebf06b603462998bfe80df1e345db806f17fe2e0c5c3815716ad01be012834916ad0146012805700a2204455e800700de2edc1a58e7b01a20d7409281ed01c60552092cbfb0e9a00941a58007123e041c6aa90e114ba2fa2083c1c913be22d4486406f80ae01440378c0101a30024003812480df2af440880d10eae057c1a68b830392061a028c811157a0094037891f00a22edc068c9650095014655e802500de247c0f68bfd02d21f6c8688051054620445fd806b000e377c0688be90952251403c8218802b0054083415f8dba247c55e800700ae0094037862102ab21dc7424125824a054c73140bb8176112a096c491025a3f7a06ac49d009102de2b680b681a7086c0f980d301aa23dc0e5410785ba038e0718a9c8207203c4a340e383da1f0c07186ed0e061c040ea870f23f61e5a071c1ed0ecd037e31582c081931a84888859a800b188400289a28103091c11e405b9ace09641268e70804f041c06f81b7035a1c2c12e802702aa01140af88f70192016c081836101c61ee412285af0101040e0db81ad0e16057c02288f701be0d64081405b836e06b4385815f008a23dc083815500b606420afc10701be06dc0d6870b04ba009c0aa83d102be2bac0c9805b06c1064e04d84af230e10ac3e681d2820f037c0138155038206dc8f7835507ee1c74083861525ee074a0c8c10306c1041e013830482074ae432a402782aa06b40db80450166018408e870b004d037e0aa81ad008a037c08180611c0e0a5c083804b06b9041e30d835c82070c1406fc09b02aa040c02d80de820706dc083819281bf037c0814155838206dc0e1815523ce06b40ce83950012064c0c8865e833b06dc0e181c102aa479c397844a8327002404d8621020505560c98045257205544a089b48327011495c8ab3081a0704022890322b9041e0e0810681b7036c12f418d83da076206cc1f110cd01ee0f480d880670f5c019405980f601620bdc01d13ed05a63a582d282af0cbc012414d800e1e020a5c00706d504ee2e2930881d7001c0754111800e2892085c3dd03fd036e03e819281b3)))) (q (q (ReplayFast.packedGroup 6 0xfc055832915221ae408a849500ae10cc061835b0aee1edc0b280ec810306248428178808f02f401381c70a0e06f404488f9008e2284040848681130274232885b218d020612d847f1141016600b80bd038e009c0968050808f01646764017802e10fc01b80bd037a071c009802708760164077810b104d005e00b80bd037a011c0788aeb01c6039400a808108724bdc00991870111020605e81bd01e2038c06d81b30e1600240e38027002a112404081150f8a04fc5e4812b048902060878978802f02f400481b3038e005400b867d0102039c00984390226039411381151ffe1c9405a88da810302f40d981bd0e16011c07280e301e2025c18e8080802f02f402381bd012a0394078809723120362006c00d002d046e0068aac822f00346474115801a074a089c00d140502260068088821f00344b0410d801a2b02085c00d155504260068ab0820b003440a40fd801a25ba07cc00d11a103de006858481e300342e540ef801a1272076c00d028d039e006886c81cb00341594095801a0252071c00d194d037e006914c81b700346c340d7801a37fa06ac00d19cd034e0068470817b003405e40cf801a0882064c00d1171031e00689008153003445240a3801a22f2043c00d125101ee00684ae809300344884031801a248a011c0d5001b003410d80d2801b008c0548049014600c4006887b182a05ac0068361153900360188087001a112421680c68063028c03d80c9006213ec1168522819300340438945004601ec8af92f70896011c2e98efb1d724c32063ca9d001a031a024c0250192028c01180ab009214a443d80cf014a2ee42ce80f116b1031e82b86b90d761a2434080c6819f021c0068d5e819307b40249271019214cc47040c983da012493889bf019e2a74051802301560d6c343893904ae032407840cf804602a633e803081472a74067836701b6021c0678007004602a445b80d701be063c05140df953a00343a78fa10286364c8c786cd0a9a158a06dc00d153a033c1ae8007004602a41e183cb0d9e1d3c93580d705ea075a06bc023116e01240f689bf24e2100c12b40d3953a0054043800d03bd033e0068087043e2a7400a81de819301240f689bf0ada4a3a054c1ed00922aec0548a40818f180c3df40b382fa0092032c3cf00c9029e05380b2816b49f42ab40b3934242ea058c0052545010e071804281270014324407f800a187203dc087001a1122039c33f0fd50126006804880df46ac435882d246d010e00280428033015c002807f00321d548898c7915de25d200cc019006e10f421f8643000e20a426f80571f7a3f247df82470bb204ea036c00516d101762e9817a806f001432f4035800a188200bc6af01c900160028497002e01cc220401b9d7e3ef401b806e800b00142538005002e18cc50986630ea21d042204005809200d400d8004806b00d4038801505c201b42e7801505c21c0495986570cb217e4391839300ba021403d88830032161c27b819480f7162c00c8882806b01c402b806d000e00d2036c0150cb2195c2ff867926220d4c366823512fd00d6038801501b601b4042805d048e173c21f80170c8601ec01a8407025101ee00a801900124acc441406d810a10fc32c865703da006c39d8d8706a632543908699023618f201ac03500d901c600a807b00bd01b67fe8fe904fa3f7a00bc01722be005c253842f0e6a31da00bc07103da005427384310856024c30c86170b32204c907806d226e0024902892d002e0e9c1d688c28127005427389a280e301c4381801501b612cc883407b802a097a037cfbf1f9209f47de4043892e1884021806f1821010e24b85d1002a127420d817f0086097c07b40738ba2005453b843f08764bfc985845301da1d1c9294071802a0b82032c181022900c6043800d0895008e043810d001b00c4038868700e60094028800d0a5e2a6a006c03100e20024052868700a201940038073092e04f459480230d722d74049820b02ba30343788705078603fc0638cd9001901c605881ed000e019403d807311da042c3f088530fb61f443f187d9092e12a401880e300e2021c63b839b10520e9c34580b317de05343148ac3088e0e2420e84251c6a3b9c23a8b13089a3c74116860d00120d8413480ee81671a2c01281ef0a66156c5f98629088e0e2420e84251c6a3b9c23a8479162e11340ee8f1d0c1a09841348a2b174e4a141b682db171d02c60f68d1681270e9c4f3407ba45e01960398bbd004a01cc1e980310a5e018634380508063001c039803100c2019454d807303da01ec1948497004a23b45a4845b238a0c342978c071baa2edc0648bba80f701cc5e14065806200941a08b63006201cc54d8025075e00c41a088dd00c20ca424b91970a5201cc24b886900ca03245ac406180e600c454d80610062125c039818f232e00941a0883c80c301cc0188a9b00e607b45df80a500e6125c0f38bc2806301ec039845b00e6038c038808701ce01847e58fbd1cf606ec01885c90336086c07c811702123afc3f980d705161dcc7c180b121ba024c7e0406180e6033c07e83c50316034c03080b3016a01c4043862505d1034e03988ed010e125c0f6895318b620cc06b80df01ae0094082855b01a614bc02840df977a304c08980de820b01cc476849703da1e841868bbf021e215a07ec02501c6) (ReplayFast.packedGroup 6 0x5c079804d062e09dc8af80970e1d005e7a98f1100020c247ec811f003a27f47ff8019033e005c7684001803600347a9805b20023c44742802d013a20e47f587a50f061dbc46a8077000213bc7ff92e5087203a200dc00d020d00660068f111d0a3f2c0b98024801b3c44800800d08763fac2ec880b1f9600647a9400d801a3f8a00cc0390d6e2e22006cf1100ae091c4058fcb11de3d4a002c021004a0034002801b20de03d2006c01900fa003439f4019801a111c00c8ddf01020d9a00cc021003100ae0d180ce8037006c010c00d00ad006e05d801b001a00641b380bd0032003c8f7401b820219f200cc05f001b006c010800d000a255404d8019001e19ea010c0210036045c0064019801a006405e401b806e006c4b8801b001a003c00280950cf5006e05d800d801a020400d807d0b69006e01b843d0036001c019401b806e25c4006807d045a02041b0400d8092091c0028643001a001c00d804b1d0a3b4401580531fd63d4c2e38cff1082211c3af876f0f820bdc7fd906b01e9012e00d8007006e012402585d920ea01242ec8053053a3d1a029c439006d012e02485c30096006c003800d006e091c32185ed08722104423875f0ede018412385c30bda211c3b788410fea1d7c14e8f491e8e399c3f38053084e1f0429e88d50a123d3477584fd00a9018672c8ec50f82014c76588d520d63a5200dc01b0097001447a401b801a001c03d8447000a006c05a824700e201b40308fe31ffe012c276879f0a46279427f811e80e3003422387b900f620a427b852280c30034003844700da01841c881d10f720034036869100f6111c27f852280db024c0a0882880c30034223880d006e125c003807b000a006c194800311da0f843ed90d100c227040f78261022101864768037092e000c03d80b5009602240308567135e15442638cc280c30f843ed90d1004a46b4050828b022214cc7ae404b812246b45fc401b84be003601b843f006e01241238643001a10f4003825d0032006c03085d900da012c761406d8a5a04ea030cec500971adc03840338092091c0028643122a235c13e8ec51e8e0a747f5400d800a012400380b10c661ac41238643010a0aa42f888470fe200cc00685e08067113c01984111229006e123864300350126024806d001e001405c404984be009400c80bd000e01fc02480f71d9d012605e80071d9e14cc038400d82a606e4006400380062ef42318bc1004a14bc044805080072ef45df87490092012c10b8007004a177c6ea852f00c2014403c85a11a3220ec0ee800280f31a843438bbd0ab62b2414184c70daa1aa482b4061804a01ac0ba8bbd1baa1a84012852f00a21a1c5e18bbf0092012c003830d00c202a43be800303ba02b4084841d0156111c8e78079083213d427e81e902ce4392056c6a1177a1d240218049000e0ad45da842b2392111c27e8f1e81532ef43a480490096085c003883b10b2484c80d8bbb176a10ac937406180922ef402580a5016e2f0c00f85de800700940308b0302362efc0248bbd042e177c6ea852f0d42014400180cb176a10ac93787fc80071df4024800314c22dec1168aa880c32ef40128bbf023614bc02885df0c561a1c5e18061109e060a030cbbd00922efc6ea80a9100e05b45da842b00c102a620e8061804a2efc315811b00922ef410b85df1baa14bc350805124de1a1c5e18ac90bed012e3ae807b01f1007e05f8a77015a02a4021889f1706030c030874f000e012c38486c9034e007a025c0ad06b6001c35c80a90086227c5c180c300c21a1c00481b501fe202402581031dd63c441428ef4815b030c0548061008602b437880070bc2207409640ad817e010c34286870e9e02b4060825f072640dc0908d788183030405480bf00861d3c38480930d0e031c35c80c500860d746ef87cf026a35e2063c0bf0d0e238c127893a818302a405f80430e9e1c240da8a76815b030c05480ad00c102fe05480610d0e00240a98a83015b001c09640a981521a1c004870502b902a633f8685015a266c75c820100c21a1c00480bf003e095c054852f018e28845ba8b6515ee030436d8a8e8183031c06880c1169e1b4c4a140a9817e1a1433f80ad0402266c12b8eb90ab600244a480a9132a264c4bb810521e21d243bc40bf876606c2056c7050dde1c3c056874f07e502b6377874f057e1a843828e45017e1c3c380806100120364056898f075a149206cc0bd053d030e3438148817f0e9c377874f0e1e39143438009076602b40df40b5800a2f22050c55f01f9002e003800a813b094c3b64071814a02bc0434043800a00540218035001202f42e780a124ea0ce2021c0430d0e00d2021c007000a010c2b280e1013a01440e6812d024601c40208150813b002401a4043800a004c07780130086110421589b4812f18fc3e640898eaa001407d406fa1ba01ba040c00514dd01ee253803680b3015c30783bb00b229bc3228d7880b30f0455280be808f002405e400f800e005c007880b0175003e00b80bd001206cc0e38027037a016428380470102111c225807b0e8a10b421587871142003c8d58def039e461c40684dc8103008c05e8009002e01640238027038e020421e801501121d6c04b810d1456015c1cd8355004a047c0ed8533140d025e6b68360811302f400b80590012011c040843d092e)) (q (ReplayFast.packedGroup 5 0x6200ac011000e023c77582f906063bf400e84ca802300540088047122500860438023041e0d445638021065205bc8e28009045a44dc1de8b2f14d6034c5d7923d00ca1ed2011c351158e00840048329093e14a4011822d226e0ef45cc82b1175a4734531402391ba2d8403181270b7a0ecc8c6922b096d00865b0832f00120ca406b8997145a44dc1de813707660b3c5bc849f030205f40754005800a266200dc005019100660028c1880230334001c0151af21784008800900061abc34890a118a21c3a001c0150bc200440dc8007000235e45b48865002e04c4194850509fe006404f815b004a006c035805902c2000a00dc0050a0a111c011842d0856022c63b4019800e245446b84df13521fa440c85e1038a2adc0dc81af1af223dc03380270119004600a80070bc235e45b48017003200a40a98041257a137c2828503029e1c1c4d08915023a428446b89a90fd2206400881eb07d600aa008c015156e17846bc800710fe1c3c0088ba31d7a4afc7654019802a2da400d872b0e361ae41a285e1121e00b46bc806b0042027c48a88430fd2206455b84ed1af2005c003815309fe268401380188037001401680150bc235e400d83eb02a60f2c34180ff0d160804655402d802a17846bc8b69002e001c08e872f05a21c1c0a98915156e137c27f884313421fa440c80271e9a3cfc2618e4f1e91009e4d0800700020a7475e8ecb0986393c76340218d721cac39183eb0079006e00a8d790bc2027c43f80ff12ad006674f8011814a03dc2b080af0061003656684ca800300040088fe28003003474280010032138c95e8ffa803300647e58f53000240044f48c2f06060be47ec8fb904f2005a00cc00d10163a12006c06b14ee0034008d06f000100360068f53086e00bc035805b200200047f189350bc235e43f487f30fd61d7c3b887630a563fac008837b06fa00640108ddf0f72006c4878ffe80430c7c1be8267055608b438f870f06cd006e2ad8001002e3ee46bc8f5300de23d44c88fef098a3fea00cc0690bc6090c027824505561c3c2da83ed07d637c433b832c80233d4c01784371fc624d43f987710fd21d7c035805b20021fac3b1852b1fd601a42f18001001a005c7dc8d790bc2448c0e78fef20aa315c46f82430022243c7ff84ed098a014427f8ffa802f1fb4990400d80d6000453b8027008a09e42ed4001a0020064000811f0ce600343f68cc0801b3c447a9800106123f64007801880033c440008fe31ea6003474284f10941000600c8f11001a3a140168f53200210dc02d801b00020c2408f8fd90ce6007402e85d30d2a22c435884df1ff62b2c89581191fd6) (q (ReplayFast.packedGroup 4 0xc002867b0136045c00280030cf6038c022800b000e0004012800d02ea0a6c7334005801e000c40e8004801f000c00284df1a26001c06a812c800b000c00780110026000c21f8007120a09e403a8057048e00fc06e843d01aa0004004801500a200142838017058e24244c084130f5e1fcc2ec87851e0a05147d940158022000c0098057000e09e421f8075048e00fc21e8015002e05dc7818f0f08aa3c1200bc00304f2001c25d8aaf01be0dd4339905505750056466801502ee3d046178fbc802b3bac6178f028027004c001401180060044009c00f14ed00460018279000600540088057048e00fc003801300ea038c0038001099212ec28e89a90d6e01ca00ac12f0023003c001c009006a178400880070002002448a8d7900062cf400a8e9f0032005c4898177007602bc05186130035005e00380151d3e004448a800100320fec3f48819000635e400b82d11e7e2adc00e92bd1e9a130c0538f48803b2cf405980288033004448a84ed09e2006455b40158006004448a800700020a7400a84ed09e23b3400cc2d1122500561708247167a24544308913000e000414e91d9002e3af2001c0031016020a008c12f0022009400180f48023202c0974009803e0e6c0088009013100460048011002a1c1c93d8043003e2cf401283490042) (ReplayFast.packedGroup 0 0x9006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33990 : (runProg 6 (evenMask 217) (s33990,get4 s33990 0) p33990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h83 h86 h88 h90 h100 h102 h108 h112 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s33990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R (R Z7564 u88 88) u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R (R Z5064 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5801 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6562,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z179,(R (R (R Z4085 u38 38) u76 76) u102 102),Z179,Z179⟩,⟨(R u22 Z1081 22),Z5220,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2009,Z5994,Z2009,Z2009⟩,⟨(R u122 Z2994 122),(R Z6802 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z390,(R (R Z4822 u90 90) u112 112),Z390,Z390⟩,⟨Z1296,Z5451,Z1296,Z1296⟩,⟨(R u122 Z2179 122),(R Z6183 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3220 122),(R Z7084 u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4962 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5604 u112 112),Z1490,Z1490⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6396 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3417,(R (R Z7290 u82 82) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,Z7728,(R u65 Z28 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5111 u90 90) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1786 u36 36),Z5822,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6608,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4734 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1100 22),Z5247,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6046 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R Z6905 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4870 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u83 Z1381 83),Z5491,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u44 Z2243 44),(R Z6210 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3252 127),(R Z7155 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4985 u76 76),Z690,Z690⟩,⟨(R u22 Z1508 22),Z5662,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2478,(R Z6438 u116 116),Z2478,Z2478⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 (R Z966 u81 81) 83),Z5147,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5853 u112 112),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2855,(R Z6664 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4753,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1191,(R (R Z5280 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2107,Z6112,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R Z6948 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,Z4901,Z481,Z481⟩,⟨Z1406,(R Z5518 u90 90),Z1406,Z1406⟩,⟨Z2305,Z6311,Z2305,Z2305⟩,⟨(R u63 Z3268 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R Z5011 u76 76),Z714,Z714⟩,⟨Z1542,(R (R Z5723 u38 38) u102 102),Z1542,Z1542⟩,⟨Z2541,(R Z6483 u116 116),Z2541,Z2541⟩,⟨Z3563,(R Z7504 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3868,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1023,(R Z5179 u112 112),Z1023,Z1023⟩,⟨Z1917,Z5956,Z1917,Z1917⟩,⟨(R Z2909 u88 88),(R Z6731 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),Z4782,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1259,(R Z5303 u112 112),Z1259,Z1259⟩,⟨(R u44 Z2137 44),Z6144,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3198 u58 58),Z6997,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4923 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2352,(R Z6363 u88 88),Z2352,Z2352⟩,⟨Z3319,(R Z7238 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z738 15),(R Z5041 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1627,(R Z5748 u112 112),Z1627,Z1627⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z6522 u116 116),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3617,(R (R Z7528 u88 88) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7641,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z5071,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5805 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6575,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4248,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1085 22),(R Z5227 u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2019,Z6003,Z2019,Z2019⟩,⟨(R u122 Z3005 122),(R Z6826 u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4835,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1305,(R Z5460 u112 112),Z1305,Z1305⟩,⟨Z2189,(R Z6190 u82 82),Z2189,Z2189⟩,⟨Z3227,(R Z7088 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4968 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,(R (R Z5619 u38 38) u102 102),Z1495,Z1495⟩,⟨(R Z2399 u102 102),Z6408,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3437,(R Z7402 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7755,Z35⟩,⟨(R u22 Z875 22),(R (R Z5118 u38 38) u102 102),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1791,(R Z5833 u112 112),Z1791,Z1791⟩,⟨(R u63 Z2814 63),Z6623,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,(R Z4739 u76 76),Z244,Z244⟩,⟨(R u83 Z1167 83),(R (R Z5259 u38 38) u102 102),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R u100 Z2063 100),Z6056,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3061 127),(R Z6909 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4874 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨(R u44 Z2249 44),(R Z6219 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3256 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4990 u76 76),Z695,Z695⟩,⟨Z1512,(R (R Z5679 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2515 49),Z6444,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,Z7472,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,(R (R Z5160 u38 38) u102 102),Z981,Z981⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5860,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2872,(R Z6692 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),Z4765,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1195 22),(R (R Z5284 u38 38) u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2112,Z6119,Z2112,Z2112⟩,⟨(R u127 Z3151 127),(R Z6952 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z485,(R (R Z4907 u76 76) u90 90),Z485,Z485⟩,⟨Z1410,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1410,Z1410⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨(R u63 Z3272 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,(R (R (R Z5024 u38 38) u76 76) u102 102),Z718,Z718⟩,⟨(R (R Z1551 u86 86) u90 90),Z5731,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6494,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R Z7509 u88 88) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3876,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1064,Z5186,Z1064,Z1064⟩,⟨(R Z1922 u102 102),(R Z5963 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),(R Z6752 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z356,Z4801,Z356,Z356⟩,⟨Z1277,(R Z5309 u112 112),Z1277,Z1277⟩,⟨Z2143,Z6155,Z2143,Z2143⟩,⟨(R Z3202 u58 58),(R Z7038 u82 82),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5566 u90 90),Z1447,Z1447⟩,⟨Z2360,(R Z6372 u88 88),Z2360,Z2360⟩,⟨Z3351,(R Z7242 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z5045 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1631,(R (R Z5789 u38 38) u102 102),Z1631,Z1631⟩,⟨Z2665,Z6535,Z2665,Z2665⟩,⟨Z3632,(R Z7535 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7676,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z5099,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5810 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u22 Z2766 22),Z6587,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4600 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1089 22),(R Z5232 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2027,Z6015,Z2027,Z2027⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z6881 u116 116),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4850 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1363 u19 19),(R (R Z5474 u38 38) u102 102),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2230,(R Z6196 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R Z7093 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4974 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z5636,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6414,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3455,(R Z7409 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z950 83),(R Z5134 u112 112),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R u100 Z1799 100),Z5840,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),Z6639,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4744 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1183 22),Z5263,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z3071,(R Z6915 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4886,Z459,Z459⟩,⟨Z1398,Z5506,Z1398,Z1398⟩,⟨(R u44 Z2258 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3260 127),(R Z7192 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R (R (R Z5003 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨Z1516,(R Z5704 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6458,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7491 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R (R Z5164 u38 38) u102 102),Z985,Z985⟩,⟨(R Z1892 u38 38),(R Z5871 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2881,(R Z6703 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z320 15),Z4771,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1199,(R Z5294 u112 112),Z1199,Z1199⟩,⟨Z2119,Z6131,Z2119,Z2119⟩,⟨(R u127 Z3162 127),(R Z6957 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4914 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1414,(R Z5539 u90 90),Z1414,Z1414⟩,⟨Z2342,(R Z6340 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3292 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,(R (R (R Z5028 u38 38) u76 76) u102 102),Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5736,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6499,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R Z7514 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5192,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1980,(R Z5976 u88 88),Z1980,Z1980⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6762 u82 82),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z369,(R Z4809 u112 112),Z369,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5420 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2151 44),(R Z6160 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 Z3210 122),(R (R Z7050 u82 82) u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4934 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1470,(R (R Z5573 u90 90) u112 112),Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R Z6380 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3359,(R (R Z7254 u82 82) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R Z5050 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),(R (R Z5793 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2672 u36 36),Z6543,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,(R Z7546 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z7710,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R Z5104 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1753 100),(R (R Z5814 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2790,Z6594,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z4637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1093 22),Z5240,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2038,(R Z6020 u116 116),Z2038,Z2038⟩,⟨(R u63 Z3025 63),Z6897,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4856,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5481,Z1370,Z1370⟩,⟨(R Z2237 u108 108),(R Z6202 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),Z7126,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R (R Z4978 u76 76) u90 90),Z669,Z669⟩,⟨Z1504,Z5655,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6424,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7432,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z961 83),Z5141,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u100 Z1845 100),(R Z5847 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4748 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,Z5267,Z1187,Z1187⟩,⟨Z2096,Z6096,Z2096,Z2096⟩,⟨(R u122 Z3101 122),Z6939,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z472,Z4892,Z472,Z472⟩,⟨Z1402,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1402,Z1402⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6228 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3264,(R Z7196 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z5007 u76 76),Z709,Z709⟩,⟨(R u22 Z1520 22),(R (R Z5719 u38 38) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3551,(R Z7499 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z5174 u112 112),Z989,Z989⟩,⟨Z1897,(R Z5898 u88 88),Z1897,Z1897⟩,⟨Z2899,(R Z6717 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z335 79),Z4777,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1207,(R Z5299 u112 112),Z1207,Z1207⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨(R u127 Z3166 127),Z6984,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4918 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1429,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1429,Z1429⟩,⟨Z2347,(R Z6356 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z7227 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5037 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5741,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6512,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,(R Z7520 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3886,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1077 22),Z5214,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2002,Z5986,Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R Z6793 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z379,(R Z4813 u90 90),Z379,Z379⟩,⟨Z1290,(R Z5428 u90 90),Z1290,Z1290⟩,⟨Z2169,(R Z6176 u82 82),Z2169,Z2169⟩,⟨(R u122 Z3215 122),Z7071,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4955 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1480,Z5596,Z1480,Z1480⟩,⟨Z2380,(R (R Z6390 u88 88) u116 116),Z2380,Z2380⟩,⟨Z3395,(R (R Z7275 u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z5054 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R (R Z5797 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),Z6556,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,(R Z7553 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7571,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5066,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5802 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6563,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1082 22),Z5221,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2010,Z5995,Z2010,Z2010⟩,⟨(R u122 Z2997 122),(R (R Z6803 u88 88) u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z392,(R Z4823 u90 90),Z392,Z392⟩,⟨Z1299,(R (R Z5455 u38 38) u102 102),Z1299,Z1299⟩,⟨(R u122 Z2181 122),(R Z6184 u82 82),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3221 122),(R Z7085 u88 88),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4963 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨(R (R Z2396 u102 102) u112 112),Z6402,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3418,(R Z7399 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7730 u116 116),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),Z5823,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6616,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4736 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R Z5254 u112 112),Z1129,Z1129⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6047 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R Z6906 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4871 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u83 Z1382 83),Z5492,(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u44 Z2245 44),(R Z6211 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),Z7156,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R (R Z4987 u76 76) u112 112),Z691,Z691⟩,⟨(R u22 Z1509 22),(R (R Z5674 u38 38) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2509 49),(R Z6439 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3493,Z7438,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 (R Z967 u81 81) 83),(R (R Z5157 u38 38) u102 102),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5854,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2859,Z6667,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4754 u90 90),Z300,Z300⟩,⟨Z1192,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1192,Z1192⟩,⟨Z2108,(R Z6114 u88 88),Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z6949 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z482,Z4902,Z482,Z482⟩,⟨Z1407,(R Z5519 u90 90),Z1407,Z1407⟩,⟨Z2312,Z6312,Z2312,Z2312⟩,⟨(R u63 Z3269 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R (R Z5021 u38 38) u76 76) u102 102),Z715,Z715⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5724 u38 38) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6484 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3564,(R Z7505 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),Z5181,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1918 u102 102),Z5958,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6734 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4783,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1260,Z5304,Z1260,Z1260⟩,⟨(R u44 Z2138 44),Z6146,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3199 u58 58),Z6999,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4924 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2354,(R Z6364 u88 88),Z2354,Z2354⟩,⟨Z3320,(R Z7239 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),(R Z5042 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1628,(R Z5749 u112 112),Z1628,Z1628⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z6524 u116 116),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3618,(R Z7529 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7650,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z5072,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5806 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6576,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,(R (R Z4593 u38 38) u102 102),Z194,Z194⟩,⟨(R u22 Z1086 22),(R Z5228 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R u122 Z3008 122),Z6827,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z401,Z4836,Z401,Z401⟩,⟨Z1309,Z5461,Z1309,Z1309⟩,⟨(R u44 Z2191 44),(R Z6192 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3232 63),(R Z7089 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1496,Z1496⟩,⟨(R (R Z2400 u102 102) u112 112),Z6410,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3451,(R Z7404 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R Z7766 u116 116),(R u1 Z36 1)⟩,⟨Z888,(R Z5123 u112 112),Z888,Z888⟩,⟨(R u100 Z1796 100),Z5835,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),Z6624,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,(R Z4740 u76 76),Z247,Z247⟩,⟨(R u83 Z1168 83),Z5260,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2066,Z6060,Z2066,Z2066⟩,⟨(R u127 Z3062 127),(R Z6910 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4875 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,Z5497,Z1395,Z1395⟩,⟨(R u44 Z2252 44),(R Z6220 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3257 127),(R Z7189 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4991 u76 76),Z697,Z697⟩,⟨Z1513,(R Z5694 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z6450,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3527,(R Z7486 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3813,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z982,(R (R (R Z5161 u38 38) u102 102) u112 112),Z982,Z982⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5864 u112 112),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2875,Z6695,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z309 15),Z4766,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1196 22),Z5289,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2113,Z6122,Z2113,Z2113⟩,⟨(R u127 Z3152 127),(R Z6953 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z492,(R Z4908 u76 76),Z492,Z492⟩,⟨Z1411,(R Z5535 u90 90),Z1411,Z1411⟩,⟨Z2327,Z6328,Z2327,Z2327⟩,⟨(R u63 Z3273 63),(R (R Z7208 u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z719,Z719⟩,⟨(R (R Z1552 u86 86) u90 90),Z5732,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6495,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,(R Z7510 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1065,(R Z5188 u112 112),Z1065,Z1065⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6753 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,Z4802,Z359,Z359⟩,⟨Z1280,Z5310,Z1280,Z1280⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨(R Z3203 u58 58),(R (R Z7039 u82 82) u88 88),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4930 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1464,(R Z5567 u90 90),Z1464,Z1464⟩,⟨Z2361,(R Z6375 u88 88),Z2361,Z2361⟩,⟨Z3352,(R (R Z7245 u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5047 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R (R Z5790 u38 38) u102 102),Z1644,Z1644⟩,⟨(R Z2668 u36 36),Z6536,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,(R Z7537 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7685 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z5100,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1736 u36 36),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u22 Z2768 22),Z6588,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1090 22),(R Z5234 u90 90),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2028,Z6016,Z2028,Z2028⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6884 u82 82),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R Z405 u88 88),Z4852,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1364,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1364,Z1364⟩,⟨Z2231,(R Z6198 u82 82),Z2231,Z2231⟩,⟨(R u63 Z3239 63),Z7100,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R Z5648 u112 112),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,Z7412,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z951 83),Z5137,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u100 Z1800 100),Z5841,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),Z6640,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,(R Z4745 u76 76),Z275,Z275⟩,⟨(R u22 Z1184 22),(R Z5264 u112 112),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2084,Z6068,Z2084,Z2084⟩,⟨(R u44 Z3079 44),(R Z6932 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z465,Z4887,Z465,Z465⟩,⟨Z1399,Z5507,Z1399,Z1399⟩,⟨(R u44 Z2261 44),(R Z6225 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3261 127),(R Z7193 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,(R Z5004 u76 76),Z705,Z705⟩,⟨(R u22 Z1517 22),Z5705,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2527 113),Z6460,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,(R Z7492 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R Z5168 u112 112),Z986,Z986⟩,⟨(R Z1893 u38 38),Z5872,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2883,(R Z6704 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z4772,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1200,Z5295,Z1200,Z1200⟩,⟨Z2125,Z6132,Z2125,Z2125⟩,⟨(R u127 Z3163 127),Z6971,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4915 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1415,(R Z5540 u90 90),Z1415,Z1415⟩,⟨Z2343,Z6344,Z2343,Z2343⟩,⟨(R u127 Z3294 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R (R Z5032 u76 76) u112 112),Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5738,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6500,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3591,(R Z7515 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3883,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5208 u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6779 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z372,Z4810,Z372,Z372⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2154,Z6163,Z2154,Z2154⟩,⟨Z3211,(R Z7051 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z579,(R Z4935 u76 76),Z579,Z579⟩,⟨Z1471,(R Z5578 u90 90),Z1471,Z1471⟩,⟨Z2371,(R Z6386 u88 88),Z2371,Z2371⟩,⟨Z3380,(R Z7255 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5051 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),(R (R Z5794 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2673 u36 36),Z6547,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R Z7548 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R Z7715 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),(R (R Z5815 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2800 u102 102),Z6595,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4716 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1094 22),Z5241,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2039,Z6022,Z2039,Z2039⟩,⟨(R u63 Z3037 63),Z6899,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4857,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5484 u112 112),Z1371,Z1371⟩,⟨(R Z2238 u108 108),(R Z6203 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4980 u76 76),Z671,Z671⟩,⟨(R u22 Z1505 22),Z5656,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6426,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7434,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z963 83),(R Z5144 u112 112),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u100 Z1848 100),(R Z5848 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4749 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1188,(R (R Z5277 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2099,(R Z6102 u82 82),Z2099,Z2099⟩,⟨(R u122 Z3110 122),Z6944,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z475,Z4896,Z475,Z475⟩,⟨Z1403,(R Z5514 u90 90),Z1403,Z1403⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6294 u88 88),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3265 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R (R Z5008 u76 76) u112 112),Z710,Z710⟩,⟨Z1529,(R (R Z5720 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6472,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R Z7501 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z5175,Z990,Z990⟩,⟨Z1911,Z5906,Z1911,Z1911⟩,⟨(R Z2906 u116 116),Z6719,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4778,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,Z5300,Z1236,Z1236⟩,⟨Z2134,Z6139,Z2134,Z2134⟩,⟨Z3175,Z6985,Z3175,Z3175⟩⟩,⟨⟨Z512,(R Z4919 u76 76),Z512,Z512⟩,⟨Z1438,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1438,Z1438⟩,⟨Z2348,(R Z6358 u88 88),Z2348,Z2348⟩,⟨(R Z3316 u112 112),(R Z7231 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5038 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5742,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6518,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7524 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u76 76),Z173,Z173⟩,⟨(R u22 Z1078 22),Z5215,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2004,Z5987,Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,(R Z4815 u90 90),Z380,Z380⟩,⟨Z1291,Z5436,Z1291,Z1291⟩,⟨(R u122 Z2170 122),(R (R Z6178 u82 82) u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3216 122),Z7080,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u44 Z584 44),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1481,(R (R Z5599 u38 38) u102 102),Z1481,Z1481⟩,⟨Z2381,(R (R Z6391 u88 88) u116 116),Z2381,Z2381⟩,⟨Z3397,(R Z7276 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),Z5058,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5798 u38 38) u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6558 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,(R Z7555 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7576,(R u1 Z5 1)⟩,⟨Z758,(R Z5069 u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6564,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4112 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1083 22),(R Z5224 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨(R u122 Z3002 122),(R Z6804 u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z394,Z4827,Z394,Z394⟩,⟨Z1300,Z5456,Z1300,Z1300⟩,⟨(R u122 Z2182 122),(R Z6186 u82 82),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3222 122),(R Z7086 u88 88),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4964 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,Z5606,Z1492,Z1492⟩,⟨(R Z2397 u112 112),Z6404,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3420,(R Z7400 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7751 u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5824 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6619 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4737 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,Z5255,Z1153,Z1153⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6048 u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u83 Z1387 83),Z5493,(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u44 Z2246 44),(R Z6212 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4988 u76 76),Z692,Z692⟩,⟨Z1510,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R Z6440 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,(R Z7441 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R Z5158 u38 38) u102 102),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5857 u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2866,Z6668,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4759 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u22 Z1193 22),(R (R Z5282 u38 38) u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2109,(R Z6116 u88 88),Z2109,Z2109⟩,⟨(R u63 Z3136 63),(R Z6950 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z483,Z4903,Z483,Z483⟩,⟨Z1408,(R Z5525 u90 90),Z1408,Z1408⟩,⟨Z2313,Z6315,Z2313,Z2313⟩,⟨(R u63 Z3270 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R (R (R Z5022 u38 38) u76 76) u102 102),Z716,Z716⟩,⟨(R (R Z1548 u86 86) u90 90),Z5729,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6486,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7506 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3874,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1049,(R Z5183 u112 112),Z1049,Z1049⟩,⟨(R Z1919 u102 102),Z5959,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6749 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z349,(R Z4799 u90 90),Z349,Z349⟩,⟨Z1273,(R Z5307 u112 112),Z1273,Z1273⟩,⟨(R u44 Z2140 44),Z6147,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3200 u58 58),Z7020,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4925 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u76 76),(R (R Z5562 u90 90) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2355,(R Z6367 u88 88),Z2355,Z2355⟩,⟨Z3324,(R Z7240 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5043 u76 76) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z5750,Z1629,Z1629⟩,⟨Z2654,Z6526,Z2654,Z2654⟩,⟨Z3619,(R Z7532 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3686,(R Z7670 u116 116),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),(R (R Z5093 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5807 u38 38) u102 102) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2750,Z6579,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4595 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1087 22),(R Z5229 u90 90),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2024,Z6007,Z2024,Z2024⟩,⟨(R u122 Z3012 122),Z6837,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R Z402 u88 88),Z4846,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1310 u58 58),Z5462,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u44 Z2197 44),(R Z6194 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3235 63),(R Z7091 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4972 u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R (R Z5622 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2401,Z6411,Z2401,Z2401⟩,⟨Z3452,(R Z7407 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7830 u116 116),(R u1 Z37 1)⟩,⟨(R u83 Z948 83),Z5125,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u100 Z1797 100),Z5836,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),Z6631,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,(R (R (R Z4742 u38 38) u76 76) u102 102),Z249,Z249⟩,⟨(R u83 Z1174 83),Z5261,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R u100 Z2075 100),Z6062,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3063 127),(R Z6913 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R Z5503 u112 112),Z1396,Z1396⟩,⟨(R u44 Z2254 44),(R (R Z6222 u82 82) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),(R Z7190 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R (R (R Z4993 u38 38) u76 76) u102 102),Z702,Z702⟩,⟨(R u22 Z1514 22),Z5696,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),Z6452,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R Z7489 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z983,(R (R Z5162 u38 38) u102 102),Z983,Z983⟩,⟨Z1871,(R Z5865 u112 112),Z1871,Z1871⟩,⟨Z2878,Z6696,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z315 15),Z4769,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1197 22),Z5290,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2115,Z6123,Z2115,Z2115⟩,⟨(R u127 Z3153 127),(R Z6955 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z503,(R Z4910 u76 76),Z503,Z503⟩,⟨Z1412,(R Z5536 u90 90),Z1412,Z1412⟩,⟨Z2329,Z6336,Z2329,Z2329⟩,⟨(R u63 Z3274 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z720,(R (R (R Z5026 u38 38) u76 76) u102 102),Z720,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5734 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6496,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z7512 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3880,Z146,Z146⟩,⟨Z1069,(R Z5189 u112 112),Z1069,Z1069⟩,⟨Z1977,(R Z5974 u88 88),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6757 u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z365,(R (R Z4804 u38 38) u102 102),Z365,Z365⟩,⟨(R (R Z1282 u81 81) u90 90),Z5311,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2147 44),(R Z6158 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3208 122),(R Z7042 u82 82),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4931 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1468,(R (R Z5568 u90 90) u112 112),Z1468,Z1468⟩,⟨Z2364,(R Z6376 u88 88),Z2364,Z2364⟩,⟨Z3355,(R Z7246 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z5048 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,(R (R Z5791 u38 38) u102 102),Z1645,Z1645⟩,⟨(R Z2670 u36 36),Z6539,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z7539 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7695,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z5102 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6591 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1091 22),Z5236,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2029,(R Z6018 u116 116),Z2029,Z2029⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z6887 u88 88),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z406,Z4853,Z406,Z406⟩,⟨(R Z1366 u19 19),(R (R Z5478 u38 38) u102 102),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2235,(R Z6199 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3244 63),Z7111,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4976 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5650,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6420,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,Z7421,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z952 83),(R (R Z5139 u38 38) u102 102),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z1808,(R Z5843 u112 112),Z1808,Z1808⟩,⟨(R u127 Z2841 127),(R Z6643 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,(R Z4746 u76 76),Z284,Z284⟩,⟨(R u22 Z1185 22),Z5265,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2087,Z6080,Z2087,Z2087⟩,⟨(R u44 Z3088 44),Z6934,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z466,(R Z4890 u112 112),Z466,Z466⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6226 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3262 127),(R Z7194 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z706,(R Z5005 u76 76),Z706,Z706⟩,⟨(R u22 Z1518 22),(R (R Z5717 u38 38) u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2528 113),Z6464,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7494 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z987,Z5172,Z987,Z987⟩,⟨(R Z1894 u38 38),(R Z5886 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2884,Z6713,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z331 79),Z4773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨Z2130,Z6134,Z2130,Z2130⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4916 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1425,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1425,Z1425⟩,⟨Z2344,(R Z6352 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z7216 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5033 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5739 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6504,Z2594,Z2594⟩,⟨Z3593,(R Z7518 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3884,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5211,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1998,Z5979,Z1998,Z1998⟩,⟨(R u113 Z2952 113),Z6782,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,Z4811,Z377,Z377⟩,⟨(R Z1287 u81 81),(R Z5424 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2167,Z6164,Z2167,Z2167⟩,⟨Z3212,(R Z7068 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u44 Z580 44),(R Z4936 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1478,(R (R Z5581 u90 90) u112 112),Z1478,Z1478⟩,⟨(R Z2373 u38 38),(R Z6387 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3392,(R Z7263 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5052 u76 76) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R (R Z5795 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7549 u88 88) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7716,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R Z5107 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R Z5816 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z6596,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z4724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1095 22),(R Z5243 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R u127 Z3045 127),(R Z6902 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4868 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u83 Z1375 83),Z5485,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R Z2240 u108 108),(R Z6204 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),Z7133,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R (R (R Z4982 u38 38) u76 76) u102 102),Z688,Z688⟩,⟨Z1506,(R Z5659 u112 112),Z1506,Z1506⟩,⟨(R u44 Z2465 44),Z6428,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3467,Z7435,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 (R Z964 u81 81) 83),Z5145,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u100 Z1851 100),(R Z5849 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2850 127),(R Z6662 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4750 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,(R (R Z5278 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2104,(R Z6103 u82 82),Z2104,Z2104⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6946 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z478,(R Z4898 u112 112),Z478,Z478⟩,⟨Z1404,(R Z5515 u90 90),Z1404,Z1404⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7200 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,(R Z5009 u76 76),Z711,Z711⟩,⟨Z1530,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6480,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,(R Z7502 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3861,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1004 83),Z5176,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z1912,Z5922,Z1912,Z1912⟩,⟨(R (R Z2907 u88 88) u116 116),Z6720,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4780 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1251,Z5301,Z1251,Z1251⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨Z3177,(R Z6989 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R Z4920 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,(R Z6360 u88 88),Z2349,Z2349⟩,⟨Z3317,(R (R Z7235 u82 82) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z5039 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6519,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3615,(R Z7525 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4044,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u22 Z1079 22),(R Z5218 u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,(R (R (R Z4817 u38 38) u90 90) u102 102),Z383,Z383⟩,⟨Z1293,Z5440,Z1293,Z1293⟩,⟨Z2171,(R (R Z6180 u82 82) u88 88),Z2171,Z2171⟩,⟨Z3217,(R Z7082 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u44 Z585 44),(R Z4959 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1482,Z5600,Z1482,Z1482⟩,⟨Z2384,(R (R Z6392 u88 88) u116 116),Z2384,Z2384⟩,⟨Z3399,(R Z7281 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R Z5059 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5799 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6559 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R (R Z7561 u88 88) u116 116),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7586,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z5070,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6572,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4212,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1084 22),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨(R u122 Z3003 122),Z6816,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z397,(R (R Z4829 u38 38) u102 102),Z397,Z397⟩,⟨Z1302,Z5458,Z1302,Z1302⟩,⟨(R Z2184 u108 108),(R Z6188 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3223,(R Z7087 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4966 u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R (R Z5618 u38 38) u102 102),Z1494,Z1494⟩,⟨(R (R Z2398 u102 102) u112 112),Z6406,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3434,(R Z7401 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3733,Z7752,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5116,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5828 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,(R Z6620 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u19 19),Z5256,(R Z1154 u19 19),(R Z1154 u19 19)⟩,⟨(R u100 Z2062 100),Z6052,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3057 127),(R Z6908 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4873 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5495 u112 112),Z1390,Z1390⟩,⟨(R u44 Z2248 44),(R Z6218 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),(R Z7170 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4989 u76 76),Z694,Z694⟩,⟨(R u22 Z1511 22),(R (R Z5678 u38 38) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2514 49),Z6442,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,Z7442,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R Z5159 u38 38) u102 102),Z970,Z970⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5858 u112 112),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2871,(R Z6691 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),Z4761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u22 Z1194 22),(R (R Z5283 u38 38) u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨(R u63 Z3140 63),(R Z6951 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,(R Z4904 u76 76),Z484,Z484⟩,⟨Z1409,(R (R Z5528 u90 90) u112 112),Z1409,Z1409⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,⟨(R u63 Z3271 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z717,(R (R (R Z5023 u38 38) u76 76) u102 102),Z717,Z717⟩,⟨(R Z1550 u86 86),Z5730,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z6488,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3574,(R Z7508 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5185,Z1063,Z1063⟩,⟨(R Z1920 u102 102),(R Z5962 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R (R Z6750 u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z353,Z4800,Z353,Z353⟩,⟨Z1274,(R Z5308 u112 112),Z1274,Z1274⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨Z3201,(R Z7034 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R Z4926 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5563 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2358,(R Z6368 u88 88),Z2358,Z2358⟩,⟨Z3327,(R Z7241 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z5044 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1630,Z5752,Z1630,Z1630⟩,⟨Z2656,Z6534,Z2656,Z2656⟩,⟨Z3620,(R Z7533 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7671,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z5095,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5809 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,Z6580,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4597 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 Z1088 22),(R (R Z5231 u90 90) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2025,Z6008,Z2025,Z2025⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6866 u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R Z403 u88 88),Z4847,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R (R Z5473 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2229,(R Z6195 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4973 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5623 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6412,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3454,(R (R Z7408 u88 88) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z949 83),Z5127,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u100 Z1798 100),(R Z5839 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),Z6632,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4743 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),Z5262,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6064,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3068,(R (R Z6914 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z455,Z4881,Z455,Z455⟩,⟨Z1397,(R Z5504 u112 112),Z1397,Z1397⟩,⟨(R u44 Z2255 44),(R (R Z6223 u82 82) u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),(R Z7191 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z703,(R Z4996 u76 76),Z703,Z703⟩,⟨(R u22 Z1515 22),(R Z5703 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),Z6456,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3531,(R Z7490 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,(R (R Z5163 u38 38) u102 102),Z984,Z984⟩,⟨Z1885,(R Z5869 u112 112),Z1885,Z1885⟩,⟨Z2880,(R Z6702 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z318 15),(R Z4770 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1198 22),Z5292,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2116,Z6130,Z2116,Z2116⟩,⟨(R u127 Z3154 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1413,(R (R Z5538 u90 90) u112 112),Z1413,Z1413⟩,⟨Z2338,(R Z6338 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R (R (R Z5027 u38 38) u76 76) u102 102),Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5735,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6498,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3586,(R Z7513 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R (R Z1070 u81 81) u86 86),Z5190,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1978,(R Z5975 u88 88),Z1978,Z1978⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6761 u82 82) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z366,Z4807,Z366,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),Z5312,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2149 44),(R Z6159 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3209 122),(R Z7043 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4933 u76 76) u112 112),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1469,(R Z5569 u90 90),Z1469,Z1469⟩,⟨Z2367,(R Z6379 u88 88),Z2367,Z2367⟩,⟨Z3357,(R Z7253 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z5049 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1648,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1648,Z1648⟩,⟨(R Z2671 u36 36),Z6540,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,(R Z7544 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7703,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z5103 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1752 100),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2781,(R Z6592 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4616 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1092 22),(R (R Z5238 u38 38) u102 102),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,(R Z6019 u116 116),Z2030,Z2030⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6891,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4855 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u83 Z1369 83),(R (R Z5479 u38 38) u102 102),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R Z2236 u108 108),(R Z6200 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4977 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5654 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6423,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7423,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z960 83),Z5140,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1817,Z5846,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z6644 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4747 u76 76) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1186 22),Z5266,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2095,(R Z6092 u116 116),Z2095,Z2095⟩,⟨(R u44 Z3091 44),Z6935,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z471,Z4891,Z471,Z471⟩,⟨Z1401,(R Z5510 u90 90),Z1401,Z1401⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6227 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3263 127),(R Z7195 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z5006 u76 76),Z708,Z708⟩,⟨Z1519,(R (R Z5718 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z6468,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3550,(R (R Z7498 u88 88) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z988,Z5173,Z988,Z988⟩,⟨(R Z1896 u38 38),Z5894,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2888,(R Z6714 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4775 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1202,Z5298,Z1202,Z1202⟩,⟨Z2131,Z6135,Z2131,Z2131⟩,⟨(R u127 Z3165 127),Z6983,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4917 u76 76) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1427,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1427,Z1427⟩,⟨Z2345,(R Z6354 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3297 127),(R Z7225 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5036 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5740,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6510,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3595,(R (R Z7519 u88 88) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3885,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1075 u81 81),(R (R Z5213 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6791,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,Z4812,Z378,Z378⟩,⟨Z1289,(R (R Z5427 u90 90) u112 112),Z1289,Z1289⟩,⟨(R u122 Z2168 122),(R Z6174 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3214 122),Z7070,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4952 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1479,(R (R Z5589 u38 38) u102 102),Z1479,Z1479⟩,⟨(R Z2374 u38 38),(R Z6388 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3393,(R Z7270 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5053 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R (R Z5796 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7550 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,Z7721,(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z5110 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1783,(R Z5819 u112 112),Z1783,Z1783⟩,⟨(R (R Z2802 u86 86) u102 102),Z6604,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4733 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1096 22),Z5245,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2050,(R Z6036 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4869 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u83 Z1376 83),Z5488,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2241,(R Z6207 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3251 127),Z7143,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4984 u76 76),Z689,Z689⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨(R u44 Z2467 44),Z6436,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3488,Z7436,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 (R Z965 u81 81) 83),Z5146,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u100 Z1857 100),Z5850,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2852 127),(R Z6663 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4751,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1190,(R (R Z5279 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2105,(R Z6104 u82 82),Z2105,Z2105⟩,⟨Z3124,(R Z6947 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z480,(R Z4899 u112 112),Z480,Z480⟩,⟨Z1405,(R (R Z5517 u90 90) u112 112),Z1405,Z1405⟩,⟨Z2300,Z6306,Z2300,Z2300⟩,⟨(R u63 Z3267 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R Z5010 u76 76),Z712,Z712⟩,⟨Z1536,(R (R Z5722 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6482 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3561,(R Z7503 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5177,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1913,(R Z5942 u116 116),Z1913,Z1913⟩,⟨(R (R Z2908 u88 88) u116 116),Z6729,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4781,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1254,Z5302,Z1254,Z1254⟩,⟨Z2136,Z6143,Z2136,Z2136⟩,⟨Z3197,Z6990,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R Z4922 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2351,(R Z6362 u88 88),Z2351,Z2351⟩,⟨Z3318,(R Z7236 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),(R Z5040 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1617,(R Z5747 u112 112),Z1617,Z1617⟩,⟨(R u113 Z2634 113),Z6520,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7527 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4056 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u22 Z1080 22),Z5219,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2007,Z5991,Z2007,Z2007⟩,⟨(R u122 Z2992 122),(R Z6799 u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z386,(R Z4819 u90 90),Z386,Z386⟩,⟨Z1294,Z5447,Z1294,Z1294⟩,⟨(R u122 Z2172 122),(R Z6182 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3218,(R Z7083 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z586,(R Z4960 u76 76),Z586,Z586⟩,⟨Z1483,Z5601,Z1483,Z1483⟩,⟨Z2393,(R Z6395 u88 88),Z2393,Z2393⟩,⟨Z3413,(R Z7288 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z754 79),Z5062,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5800 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6560 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R Z7562 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33990 ok33990)
