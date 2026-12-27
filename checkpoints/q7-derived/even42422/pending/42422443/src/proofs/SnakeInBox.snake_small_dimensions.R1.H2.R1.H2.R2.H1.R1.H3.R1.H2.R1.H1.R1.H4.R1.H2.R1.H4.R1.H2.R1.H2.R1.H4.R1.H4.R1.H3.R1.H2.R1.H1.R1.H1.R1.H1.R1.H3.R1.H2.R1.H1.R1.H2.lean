import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34823 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 9003002010946742485066) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 85771570872336) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 13825065036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052578913616040) (lf 8707908114877520871436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 127554691580040) (lf 12214255640) (lf 127554691580040) (lf 127554691580040)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 108856349163556) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244966473436872712) (lf 783715955829489692) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1089971177395601554) (lf 954848888547278876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 630578717843881992) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905574121656) (lf 846770192460939306) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3959660571) (lf 16643981347) (lf 3959660571) (lf 3959660571)) (node (lf 1540256) (lf 8265123222106065813544) (lf 1540256) (lf 1540256)) (node (lf 1876069) (lf 8559955859918876213260) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1098993765584617520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3162439) (lf 9003074078436385194076) (lf 872488965)) (node (lf 6778331173) (lf 8264925050528321617936) (lf 6778331173) (lf 6778331173)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 7453250299084138692628) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 2885984269) (lf 1116994970222805016) (lf 2885984269) (lf 2885984269)) (node (lf 117112149942421) (lf 14966489108) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 891820483057057828) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 11275624488) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277846) (lf 7822203205952626606120) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103053766813) (lf 882780298319003656) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 8707755008982864412714) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 954870335869190202) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 131953073193006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560036924712169029644) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 129754318340146) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322021408760414342) (lf 900799095412162576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174932169) (lf 8265042165009354391606) (lf 16174932169) (lf 16174932169)) (node (lf 7584211051) (lf 108861583835156) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865973654683660) (lf 1117012562409111576) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 118211661586583) (lf 122608700391472) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498644) (lf 990907372917112868) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981044251920580612) (lf 13087653934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94902964506261946789871642) (lf 138549740404776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 846751500763267080) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 909828284765110320) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 131954482479180) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 8043735274921919152174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 891789696731316236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 120958896275516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 1008892084880637976) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 7822347338732888768584) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913457) (lf 1062940778772611108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 3288719377) (lf 783712102170083356) (lf 3288719377) (lf 3288719377)) (node (lf 120410684874907) (lf 1004418179181199434) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 909818389160394790) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1597516) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 954855485617045544) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1098986069003108400) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 109963645616186) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 128108608430249) (lf 9002893890470824935436) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506477) (lf 8707908145663846449220) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 127557442535506) (lf 1335429)) (node (lf 15100813469) (lf 92368640737296) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 15033172044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 828743699055018004) (lf 7181262891) (lf 7181262891))) (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959808043) (lf 13825064984) (lf 3959808043) (lf 3959808043)) (node (lf 64327135158341) (lf 122604673597448) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 127550328537124) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 10469531676) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 7822347314543632957468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 76974940848136) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 1044928579018031146) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 76969035464716) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 16375513136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 102264245534736) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 9002776801278559600660) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 7315218445) (lf 1135017065582231576) (lf 7315218445) (lf 7315218445)) (node (lf 134705007206549) (lf 122609103093796) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 990899676335603748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 900812289282998307) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 9297942731852075089960) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053717661) (lf 1044909887320260616) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 129753781469226) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 1135014320964337722) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954873085387358340) (lf 7379517380278345973806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 6936741460621285212172) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 111063023042616) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 954842291477512208) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174932113) (lf 8265069186607118663734) (lf 16174932113) (lf 16174932113)) (node (lf 7449731119) (lf 115458653700116) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 878297594512916496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 1135043453861691416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999917328870719638) (lf 127550328922160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 16375513124) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 954870335063883822) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 837761894768394280) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922204) (lf 990866690986606600) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104127525053) (lf 882808885621522480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 963883583041880142) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1044912086343614476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728186064937) (lf 11274616856) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092925651) (lf 9298239987019668127816) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488510992432) (lf 846770192460890148) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222795) (lf 1597464) (lf 11745222795) (lf 11745222795)) (node (lf 3288670225) (lf 109961632350236) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 1062940778772693030) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 1080956277062467624) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 120955406614536) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 1044943972181000240) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1117015865977405536) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 119859250413626) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 111060070252556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506479) (lf 120959567364166) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 9003056058540317540434) (lf 1335431)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 116562057658446) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 990873288056274964) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3539313) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1053944579064422562) (lf 16643981336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995510293) (lf 1004418174752014344) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 11945787428) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 107212853313564) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995575837) (lf 666607514862911496) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255135803) (lf 101166478721066) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 891789696731217932) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1062977062656868400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 116557896908816) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714443) (lf 136354072559706) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091621) (lf 990873288056373268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 4094042125) (lf 136347495530520) (lf 4094042125) (lf 4094042125)) (node (lf 1098999269653364884) (lf 134155384815652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 13288128548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 963877533915988008) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262908968) (lf 11274911784) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1135030266232520860) (lf 8117315064743311228936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 8707908131370195288106) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 900815588086579246) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 93467883945996) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 129754720993336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 9298113855443775946768) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079569) (lf 9150593966940080570422) (lf 16175079569) (lf 16175079569)) (node (lf 16175194287) (lf 134150351650836) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571798148) (lf 13087408144) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403384971407) (lf 756690504405811228) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 1004410481660166204) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 1099005860212703268) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 1080971124630487086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393243) (lf 7600959370658021179432) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922144) (lf 6936777487219280986120) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 1062952873400696880) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 1135020368882270286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 113261912113206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 8707691942095406694412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 8707773037675025088580) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 954855485616750616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605361377491) (lf 1117009263874179148) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 990885382684229668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 113262784528408) (lf 13892968591) (lf 13892968591)) (node (lf 11216124826914795094032) (lf 119857237147676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555817037) (lf 15571083368) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554793) (lf 8560118003799113007142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198940) (lf 8855364989270316662824) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 9003001974662858768392) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 13556596784) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 1044945627757707400) (lf 13422395464) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803241) (lf 115458116829196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 8117513259410799607882) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 129757942218856) (lf 1597579)) (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 136353267253326) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 747678905225494548) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 3288686629) (lf 100060658843672) (lf 3288686629) (lf 3288686629)) (node (lf 121510330785989) (lf 1004410478438940684) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 1062950674377408548) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 95668786282536) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218715) (lf 74770012209160) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 107763548586026) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1044912086343516172) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 107764085456946) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 131951059927056) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714383) (lf 138553498501216) (lf 16040714383) (lf 16040714383)) (node (lf 138554573168874) (lf 101165002326036) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (node (lf 7315365925) (lf 1117005965339246616) (lf 7315365925) (lf 7315365925)) (node (lf 1761367) (lf 1004423674323501094) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 13556596772) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944596496403) (lf 1080971124227833896) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622825) (lf 119858042454056) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 6936741458422261956616) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 11945787440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 117660831105100) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 8265042160611307880494) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 9002776796880513089548) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7748542341442337062972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 10469212184) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406352) (lf 963880277192048712) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911023) (lf 828753594659684388) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 5301739535) (lf 5301739535)) (node (lf 130853629149326) (lf 8264898035527627112476) (lf 130853629149326) (lf 130853629149326)) (node (lf 104576584825608357357895706) (lf 1062972120760156228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 8707628905994274553894) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 13087752250) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450842) (lf 8855337967672552390696) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 8560117987306438590472) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 13153894448) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 7453367388276404027404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457321) (lf 127556503011396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 11677319192) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 1080987063388209228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 97859890708516) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26939175837705) (lf 123158389325848) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 138548935098396) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 5460866824533992112136) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905708437736) (lf 120957419880486) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330428900450345582600) (lf 16107044899) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685090977) (lf 8855392010868080934952) (lf 12685090977) (lf 12685090977)) (node (lf 1990851) (lf 666609713886167052) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1098989367538040880) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 954842291477086224) (lf 2214830105) (lf 2214830105)) (node (lf 43435877294091) (lf 123158724870216) (lf 43435877294091) (lf 43435877294091)) (node (lf 9150666052579048063144) (lf 129751768203276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 129755928952906) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 9003056054142271029322) (lf 1106053)) (node (lf 6509830161) (lf 7379400270195359711248) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 14227767372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 9003074034455920082956) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 12482723864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 8265123247394833252438) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332435) (lf 111055640854564) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035244966473436856328) (lf 878297595318222876) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1089973376418857106) (lf 981870486714155036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555767885) (lf 6936606350433440595976) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056315) (lf 882798990016774186) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 16644333688) (lf 6107144219) (lf 6107144219)) (node (lf 1507488) (lf 9298140890235679752232) (lf 1507488) (lf 1507488)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 14764703792) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 9003074085033454960744) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625468941) (lf 136353669906516) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 93468420816916) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 7315218469) (lf 109956263641112) (lf 7315218469) (lf 7315218469)) (node (lf 134704470319253) (lf 14965669924) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 909834881834975268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 8264925063722461151272) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218709) (lf 891787497707962376) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 8707773023381373927466) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 136351119769646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008067021611204) (lf 8707610877302113878028) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326229) (lf 103366441533496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7822320286348798918672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181585) (lf 9150485880549023481910) (lf 13893181585) (lf 13893181585)) (node (lf 7584211047) (lf 7748542319452104507412) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 1117015860944044056) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 778288) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 14764703780) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046450943836164) (lf 878304193596047406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 819747496258879528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 882780298319101960) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 12348489776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719763613) (lf 136352529055820) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393167559) (lf 8265096203806836424750) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 909804095509233676) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 127555966140476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 1080949679992307736) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438002440724053245970) (lf 8043735289215570313288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 93461709930532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956871) (lf 107212852920344) (lf 9731956871) (lf 9731956871)) (node (lf 7583703087) (lf 7822203199355556839452) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675210) (lf 14966931530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9150697582724241866934) (lf 11140464678) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 963862685006004264) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 8707745983091911983112) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 945864778902454320) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 12482871354) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 108861046964236) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 9003074065242245660740) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 129756465823826) (lf 1597573)) (node (lf 1319057) (lf 7379454313390888255504) (lf 1319057) (lf 1319057)) (node (lf 1053955576127045770) (lf 16107044940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 882786895388770324) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649227) (lf 14227767320) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 1004396184519131144) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 129749620228132) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 13087506460) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 8043735265026314502172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 8559919828922833928200) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 1062942977795948586) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9150666016837537234984) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 828739301008506892) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1044956066809086000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 109960827043856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 136353804124246) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389501005) (lf 846758097833033748) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 4094042149) (lf 116553870311448) (lf 4094042149) (lf 4094042149)) (node (lf 134704470204565) (lf 122609640030244) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250566740) (lf 1044942872669356068) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 900812295390167080) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 100066832859176) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520916) (lf 1062924286098178056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366077) (lf 134151828045866) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 109964249628744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026930679425286276) (lf 819750794793762862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 7231889365801174908940) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 115461069619256) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 8855364976076177129488) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079625) (lf 8265105215404137693238) (lf 16175079625) (lf 16175079625)) (node (lf 16175194347) (lf 120956211920916) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 9663963152) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943849737030778894) (lf 6420223628153316507676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 129749620351024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 1062970465587003428) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 963877534318641198) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 7822257249148155150376) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457348640) (lf 1044909887320358920) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1139548161054703836) (lf 12616958000) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121508719730829) (lf 981897981551394894) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 102266795671606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139051561) (lf 1062926485121531916) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326245) (lf 7748542345840383574084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128457) (lf 837761893560287256) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211795902611) (lf 981901273039798348) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242032) (lf 882798990016725028) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892706443) (lf 107214866432024) (lf 13892706443) (lf 13892706443)) (node (lf 7583703081) (lf 10469605404) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 1004423677276291154) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 1098969576328527910) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 963870385950048390) (lf 14228676692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 1116985074618302504) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1062958370958917680) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 1135030264486920288) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 123157785346106) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899561) (lf 8117477196528920117260) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 127556637229126) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 127558113624156) (lf 1597575)) (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 119860592590926) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1044916484390027284) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294115631238) (lf 3178869) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1053937981793255562) (lf 16912449560) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045589) (lf 14966390792) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 1044932977064558628) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 927848736091652124) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 8265123215508996046876) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 8707529810309797806088) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 8707691958588081111082) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 109962840309806) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 909804095509135372) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 1099005860212703280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 117657408552976) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197967) (lf 138553095848026) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416036) (lf 1044916484390125588) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315365937) (lf 138546787221528) (lf 7315365937) (lf 7315365937)) (node (lf 1098995421161226388) (lf 122606686961702) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 1044943972181000228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 981891932425502760) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 113260972589096) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471708) (lf 8560036922513145774088) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672121417788) (lf 9003074050948594499626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 1080973872671359048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 7600959373956556062766) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 8117333081340843999244) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 134152767569976) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429406408) (lf 9298167919530025418806) (lf 131956429406408) (lf 131956429406408)) (node (lf 16040943823) (lf 8707908119275567382548) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 107212048007184) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 7822176177757792567324) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1099008059235991588) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 12215148598) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 7822320299542938452008) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 8707664918298619166728) (lf 15101304993) (lf 15101304993)) (node (lf 1056887) (lf 1098981670956531760) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 981901280086278228) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 116560447045686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 9002839847275296391180) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 9002920942854914785348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 1008898681950502936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 133605092909203) (lf 1135023662652096588) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194349) (lf 1044928579017981988) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 117658683621400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 15839518828) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 107763280150566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330320810210796666888) (lf 15033720928) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 9150512894450206359592) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 990902974870536240) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 756683904919994384) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 113263120072776) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 9002956940865608237068) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195187) (lf 8707809069770579001418) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 134155988795496) (lf 1597587)) (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 138552290541646) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 8707610881700160389140) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 3288686605) (lf 1008906378532012056) (lf 3288686605) (lf 3288686605)) (node (lf 134705007206611) (lf 1004413776973873164) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 1098979471933243428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 6862972514117985091624) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 801715503818375176) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 8117450191423830261802) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904130) (lf 117659421818926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1062926485121433612) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 111062620389426) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 136349106503696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 136355548954736) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817700) (lf 103364025614356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315169293) (lf 1080981565829988376) (lf 7315169293) (lf 7315169293)) (node (lf 12618104422856248672278) (lf 1004410480452206634) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513108) (lf 990902974870536228) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46730922074131) (lf 1116999921246863400) (lf 46730922074131) (lf 46730922074131)) (node (lf 136351858475176) (lf 123156577386536) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 93467615510536) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1044932977064558640) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730843) (lf 119859854393420) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 8855337970971087274030) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 828739301008605196) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 111063291478076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 819740897712504856) (lf 31339370061861) (lf 31339370061861)) (node (lf 1080987069697294480) (lf 1080973869248512072) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040714415) (lf 11140382756) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 981891930814890000) (lf 5301723147) (lf 5301723147)) (node (lf 130853629116558) (lf 8855193845887406506012) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439179) (lf 1004413780866187334) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 828753594659766310) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 13422362659) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486385306) (lf 9150485872852442087464) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942183) (lf 103363220307976) (lf 942183) (lf 942183)) (node (lf 1007679) (lf 990899676335603760) (lf 1007679) (lf 1007679))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 131953610063926) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 107761535320076) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522857) (lf 129755526299716) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 819750793317302296) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929188018558074372242) (lf 1135030259721961548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 101158828245028) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 131954482479128) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 900805692481929244) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 630578717038575624) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 127554489745446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 12617973920) (lf 9150539916047970631720) (lf 12617973920) (lf 12617973920)) (node (lf 1990819) (lf 6789068428839538032652) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 14093533232) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 1080943082922508304) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 131954818023496) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855486620552901755048) (lf 134149814779916) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408183) (lf 134153975529546) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 1138821) (lf 3178809) (lf 9003074068540780544074) (lf 1138821)) (node (lf 10805813393) (lf 7822122127965194256400) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 14362001484) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 765693303332306964) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499205) (lf 3375473) (lf 110510650499205) (lf 110510650499205)) (node (lf 127555698237576) (lf 13422362648) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 9298240000213807661152) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 393252) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724190736521) (lf 10469269532) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1008892084881031196) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 7231754255613330292744) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615731) (lf 891806189405732906) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 16643981379) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 8855446054063609479208) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 747674506507878412) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 15570108464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150368766067990708240) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 138552693194836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389533805) (lf 8117333085738890510356) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 4093992973) (lf 954873077803057176) (lf 4093992973) (lf 4093992973)) (node (lf 134705007206597) (lf 122607492284452) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681428) (lf 945863679390810148) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 878301994170105896) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 8855220874082240544808) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890928797) (lf 9127100424) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298289549712696230074) (lf 115460130095146) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 1008913531397734458) (lf 51131384569877) (lf 51131384569877)) (node (lf 117111478853765) (lf 138550143057966) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 765688905688498188) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 107764488110136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 8265042144118633463824) (lf 1384489) (lf 1384489)) (node (lf 16175079631) (lf 954863182198439990) (lf 16175079631) (lf 16175079631)) (node (lf 7584211023) (lf 111060607123476) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 878287698908119056) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 1135030259721961496) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 1826864) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982748884) (lf 15570108452) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670547) (lf 107214061273134) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 8855256902879259574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 909801896485978120) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 1044936275599491120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 138551552344140) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 9150539919346505515054) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 9395634188) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 129754989428796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1116978477548142616) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020455122562727954) (lf 8855392028460266979400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 801734195516096548) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 286744) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 8855220867485170778140) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191345281055680184474) (lf 1004423676739420234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 990883183661023270) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 981877083783921704) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 108860778528776) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 13288128560) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 113262180548666) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 8707754992490189996044) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 8117477228414757322822) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 134154512400466) (lf 1138823)) (node (lf 15100813457) (lf 756683907336044560) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 16643981388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 945837291111481364) (lf 16846266603) (lf 16846266603))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167055019) (lf 15033171992) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 122604673695752) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 134148203610148) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 878301993364799516) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8265096193911231774748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 8707493781512778776584) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 1098971775351783466) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 9298239969427482083368) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 846753699786424332) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1062970465587003440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 9664299024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 123159932829786) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623630630988) (lf 882786895388868628) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 3288637453) (lf 123151745384472) (lf 3288637453) (lf 3288637453)) (node (lf 1098999269653364932) (lf 1826852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 1062957271447273508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 900812289283219496) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 102265856147496) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008927827197329564) (lf 1098953083654012936) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329235005) (lf 8707854088174666743850) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 927851487487967304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 9150404811357684154414) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 7305676342096147333132) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 120958627840056) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 8043735258429244735504) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101141137) (lf 8855401025763917086774) (lf 15101141137) (lf 15101141137)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798154) (lf 10939924496) (lf 85771571798154) (lf 85771571798154)) (node (lf 96218744414351) (lf 92369446043676) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 14966734898) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 1098999263142838308) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747794) (lf 981891932828155950) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 8855274917277769089064) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 1062924286098276360) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703804) (lf 990895278289027120) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6936696433977169445004) (lf 1008919579315667022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 109963377180726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1098955282677366796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 111063828348996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999369) (lf 900812289282998296) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 1008922871206674508) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209264) (lf 891806189405683748) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 11745222791) (lf 10939367448) (lf 11745222791) (lf 11745222791)) (node (lf 7583703057) (lf 113260167282716) (lf 7583703057) (lf 7583703057)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 8707664934791293583398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 14362894422) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 1134999473396219944) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (node (lf 137455464202462) (lf 1098987168514752560) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 131953878499386) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 8707773006888699510796) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211569) (lf 129755660517446) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 129757136912476) (lf 1204363)) (node (lf 352291) (lf 9150341744470226436112) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1062930883167944724) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294115631236) (lf 3277173) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1053944578863022218) (lf 837769590141796376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135043605) (lf 1099000913752653832) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 12348489764) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 954870333855924252) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9298140883638609985564) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718491165) (lf 747672307484622856) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599019) (lf 103365502009386) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 11677564974) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 9395535884) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1099008059235991600) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 119856431841296) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714439) (lf 131956428636256) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399416036) (lf 1062930883168043028) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 7315267597) (lf 1008919572671741976) (lf 7315267597) (lf 7315267597)) (node (lf 9003002017000365523092) (lf 1004413778718703654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 1062958370958917668) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 116559507521576) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8707610875103090622472) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 846774590507466800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186389) (lf 113262784528460) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151028807) (lf 7822320302841473335342) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 8560054939110678544396) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 7453367414664683094076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 123159128375440) (lf 7822320309438543102010) (lf 123159128375440) (lf 123159128375440)) (node (lf 16040943791) (lf 765703198936973348) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 927848735286345744) (lf 1140973579) (lf 1140973579)) (node (lf 96218677297294) (lf 7895963154052764991516) (lf 96218677297294) (lf 96218677297294)) (node (lf 67626206978131) (lf 1004413780731969604) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130775) (lf 765703199339659302) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 8043681228427855724584) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709958095008) (lf 9002812823478508863496) (lf 123709958095008) (lf 123709958095008)) (node (lf 1056879) (lf 891820483057057840) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 1008922877850550356) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 103363488743436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 115461874925636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 1080956277062172696) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 1008926169741606988) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194345) (lf 1062942977795899428) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 117660831105048) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 131951865233436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 16376389748) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 8707745999584586399782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598996) (lf 15033172035) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 8043735271623384268840) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 9003074032256896827400) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1044946171204288560) (lf 8658034801) (lf 8658034801))) (node (node (lf 999887088542466190) (lf 9663873040) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 50033081294923) (lf 116561655005256) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 120955675049996) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 9002956974950468698186) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7379481334988652527632) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 119860995244116) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 765693303735009300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 7315267627) (lf 1080963973643681816) (lf 7315267627) (lf 7315267627)) (node (lf 121510330785941) (lf 14966423564) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 12616957988) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 1080971123422527516) (lf 3422773267) (lf 3422773267)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766869) (lf 828737101985251336) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315707) (lf 8707746001783609655338) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 900827140340645946) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 119858445107246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1098955282677268492) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 115460666966066) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168868) (lf 7453367392674450538516) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5167521805) (lf 3408255) (lf 5167521805) (lf 5167521805)) (node (lf 7315365901) (lf 1008926169741606936) (lf 7315365901) (lf 7315365901)) (node (lf 12618104422856248573974) (lf 14966669354) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863588) (lf 1062960569982205988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496389) (lf 1135014319756378152) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 131952670539816) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8707628889501600137224) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 1062947375842476080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 123158389325900) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630151012359) (lf 9298059828740921819182) (lf 56630151012359) (lf 56630151012359)) (node (lf 9076870068535266164902) (lf 846753699786522636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 9002920938456868274236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 900805692213133336) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429357200) (lf 1117002666804346952) (lf 131956429357200) (lf 131956429357200)) (node (lf 8855513644349823500462) (lf 990883183660941348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 5301723143) (lf 5301723143)) (node (lf 1071952929991475342) (lf 9150341751067296202780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139091) (lf 14966898758) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 882796790993518630) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 13422362691) (lf 3691175955) (lf 3691175955)) (node (lf 1126002723126591642) (lf 9298059825442386935848) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942115) (lf 8707709954294892953608) (lf 942115) (lf 942115)) (node (lf 974959) (lf 1044942872669356080) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 136351656640566) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 8117450174931155845132) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391789) (lf 134153572876356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 101166412513416) (lf 900815587817930776) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 1117024657037197388) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 103358119936036) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035244958226898321416) (lf 136352529055768) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 837769598262853778) (lf 7822320292945868685340) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605901) (lf 6124949611188743929864) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905708437688) (lf 134151559610406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1946378259) (lf 16107044931) (lf 1946378259) (lf 1946378259)) (node (lf 1540280) (lf 9298113868637915480104) (lf 1540280) (lf 1540280)) (node (lf 1597603) (lf 7231790286609372577804) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 990907372917112880) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 6198808649475800924176) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 136352864600136) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150634525732254580904) (lf 8707854071681992327180) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 8560280153176907939914) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1204357) (lf 3211577) (lf 120960372670546) (lf 1204357)) (node (lf 1319069) (lf 6420223621556246741008) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 14630469708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 81367081975828) (lf 8255266891) (lf 8255266891))) (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 622616) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 1826879) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 120952453464100) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 10940022812) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 1134992876326453276) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 7305541231908302716936) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615723) (lf 11408900138) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361555) (lf 16644595832) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 765688905285795852) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 15838576688) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 100065222246416) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601103884) (lf 123159664394326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584194637) (lf 8707628896098669903892) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 7315365931) (lf 1008916274136809496) (lf 7315365931) (lf 7315365931)) (node (lf 121510330671253) (lf 122608700391460) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724918087124272316500) (lf 13153894436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 878304193193394216) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 990866690986508296) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 120957688315946) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276696404162) (lf 6863008546213539004462) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 108863999754296) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 8855337954478412857360) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190289) (lf 1008906378532192310) (lf 15101190289) (lf 15101190289)) (node (lf 7584210991) (lf 9002920916466635718676) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 878294295977984016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 1135039055815114776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553951430) (lf 127550328660016) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 15838576676) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 927848737299611694) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 7379535391378320605224) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 9127198728) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 1062950674377408560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 954876383787122766) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 9150593962542034059310) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 990868890009862156) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260709) (lf 134153036005436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061833) (lf 1134992876326060056) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953392339) (lf 9150539933640156676168) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 828755793682972708) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892722831) (lf 548888) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688721) (lf 100066027552796) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 1062972121162809418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 1044926379994775590) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 14227767331) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 1008898681950797864) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 8707754990291166740488) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 990900775847247920) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 116560715481146) (lf 13490512009) (lf 13490512009)) (node (lf 132506789388457) (lf 7748542315054057996300) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 115462009143366) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 8707854110164899299410) (lf 1204359)) (node (lf 1843361) (lf 7822176171160722800656) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 16912449612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 9932406804) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199679471754) (lf 16107044888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 891810587452260388) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 900827138327379996) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 9298113862040845713436) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556749) (lf 666607514057605128) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255266875) (lf 8707664936990316838954) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627475) (lf 107214598144054) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 882782497342259212) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1098999263142838320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 113259361976336) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 131956025983066) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091627) (lf 9932505108) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 7315267621) (lf 131948912148504) (lf 7315267621) (lf 7315267621)) (node (lf 990909030104334484) (lf 122610311200804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320661) (lf 1098986069003108388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 107213658619944) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (node (lf 9298167940976811344028) (lf 91268592222216) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 9003001993354556440618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 981894683016511560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 9297978763947629002798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 7453250294686092181516) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 127555697705016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061863) (lf 8265096187314162008080) (lf 31339370061863) (lf 31339370061863)) (node (lf 16174882961) (lf 8265123229802647207990) (lf 16174882961) (lf 16174882961)) (node (lf 16175194319) (lf 129752305074196) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 9664225296) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971431) (lf 7379454319987958022172) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 14966784056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1062977062656868388) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 1008913530592428078) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 900812289551695912) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 1098953083654111240) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054572732) (lf 1044938474622779440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 12214435894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 101164465455116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 8117477227315245695044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 92364077334552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410819158163) (lf 1080980466318344268) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132188991536) (lf 11408850980) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 13892706439) (lf 13086851096) (lf 13892706439) (lf 13892706439)) (node (lf 62125695639569) (lf 116558702215196) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555817045) (lf 14967079004) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259417144) (lf 101166210285606) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 14631329882) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091037) (lf 7822347321140702724136) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 945866977925742640) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 1135039060579942512) (lf 1826971) (lf 1826971)) (node (lf 15638012041) (lf 136351925076026) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803273) (lf 9002920912068589207564) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244337) (lf 134153707094086) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 134155183489116) (lf 1335435)) (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 131955220676686) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1098959680723779604) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 900819985864507416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 122604942032908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315699) (lf 1044936275599491108) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 8855446047466539712540) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890978005) (lf 765686706262540296) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 8707709972986590625834) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 990868890009763852) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 101167015591986) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165199) (lf 136354475212896) (lf 13893165199) (lf 13893165199)) (node (lf 131957302051044) (lf 1098959680723877908) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (node (lf 4093943821) (lf 1080977167783411736) (lf 4093943821) (lf 4093943821)) (node (lf 1098999269653250196) (lf 14966636582) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205973) (lf 1098987168514752548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 117659019165736) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 882803388063301680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 116561319460940) (lf 103914386186381) (lf 103914386186381)) (node (lf 43435608825863) (lf 7896107279136445759534) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781959) (lf 8707628891700623392780) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 107764756545596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 756690501989793816) (lf 57728185999399) (lf 57728185999399)) (node (lf 131955221397648) (lf 954873077803089992) (lf 131955221397648) (lf 131955221397648)) (node (lf 16040911055) (lf 91262686642212) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 3154255887) (lf 3154255887)) (node (lf 130853629149350) (lf 8043537106642709839900) (lf 130853629149350) (lf 130853629149350)) (node (lf 104576584825608357357961242) (lf 14966882372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 93469628776486) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 12483584058) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450858) (lf 8265042157312772997160) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 909834881834975280) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 1135023667417153620) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 119858981978166) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 8707709956493916209164) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 120959433146436) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 1134999473395925016) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 1135026961187029068) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175177961) (lf 1098971775351734308) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854089) (lf 119859854393368) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 136349911810076) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398294605) (lf 1099000919389798492) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905641238713) (lf 8707755006783841157158) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598984) (lf 15033983072) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 8265096200508301541416) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 666609713080860684) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1062960569982206000) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 79169937670160) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 119860189937736) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326259) (lf 120959835799626) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 9003056064037875679324) (lf 1089541)) (node (lf 2751766533) (lf 783705505100316688) (lf 2751766533) (lf 2751766533)) (node (lf 51132458639373) (lf 123159530176596) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 7231889370199221420052) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 4093992997) (lf 1135007169977434136) (lf 4093992997) (lf 4093992997)) (node (lf 134704470319301) (lf 1062972117002059788) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 1062952873400696868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675685277862) (lf 783718699239850024) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733455517) (lf 846751500763168776) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250203) (lf 9002893906963499352106) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 927848738104918074) (lf 51129237069845) (lf 51129237069845)) (node (lf 97926681079912863791333380) (lf 123156980039726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 747674507178983436) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 120958225186866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 7379517363785671557136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101190345) (lf 138555109113976) (lf 15101190345) (lf 15101190345)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 5167620109) (lf 3441023) (lf 5167620109) (lf 5167620109)) (node (lf 11068532865974057385996) (lf 1080983764853276696) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 135804116164807) (lf 1062942977796071466) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863572) (lf 14093533220) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190542357) (lf 11678277678) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 136350717116456) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843423) (lf 828737101985349640) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 882806686598234160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 131952334995532) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 1135002771931103278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 882782497342357516) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 115461338054716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128485) (lf 85767007469592) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1135017065582264392) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1044926379994693668) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 3288719401) (lf 95667980976156) (lf 3288719401) (lf 3288719401)) (node (lf 121510733439131) (lf 1004423676470984774) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 891803990382477350) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 13423370312) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 927833887450169384) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9002857859474782650376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 1062957271447273520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 516119) (lf 1135024766928781398) (lf 516119) (lf 516119)) (node (lf 1477220814650114056) (lf 138550679928886) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136904835915977) (lf 8707745985290935238668) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440941) (lf 8707854102468317904964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (node (lf 127555698237606) (lf 1116988373152940056) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 8265123246295321624660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 107756703318052) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035244966473436872716) (lf 138551552344088) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1089973376620322978) (lf 9150485866255372320796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398229021) (lf 6272523563778688778248) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905708339384) (lf 8707908129171172032550) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1946378251) (lf 16107724912) (lf 1946378251) (lf 1946378251)) (node (lf 12617973920) (lf 8855401018067335692328) (lf 12617973920) (lf 12617973920)) (node (lf 8929278100447367282850) (lf 81373255860236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 1062964968028782640) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 6420169578360718196752) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 138551887888456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579047833768) (lf 9003001976861882023948) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473719) (lf 8707854105766852788298) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p34823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe3e2877d91561e32268c10d07de023a021c0431f5e3a542cb90a688c700ec0a44115806a043406440438b02010c6ab90931d2a084413281151dde118c7d28b5b0efa1f3411183dd0f8a1dfc3c6887b215d118e2cf8fb10086355c08a8eef008e169c74a82650422424c2b485630546426478890ad05261f0c161877d0f9a08aa08ace9509a2010c6ab8e9504ca084484985810446010c6ab8fa507ba42a484984631f520e2c7d985810f921e1440e839f074210542088481092a20846e78fad1c72018401d81c7022a052a410c0431aae3e941ee8e9504ca084484985811f4e01245ad877d104203d403b878d0efe1f141114b5b84221f0c11148218086355c7d380490b4a16fc1f88fa507ba42a42d18e9504ca0844380909308c63ea41c58fb30b022084438905f0852115c3188285169e2d745ad83f70d3e157a857c2130b4e0964023822b00ee175c1738f42a1571c643b65093804a3a52231d0930ace158c23183891f4e10bc2054463a126010c6ab85810ace158c74a82650816118c852c2110445428607a80ca88c71f0c3be8821214210bc1ed8fa6837b213445d87a48087010c8558fb10b3e3e940de90a51e2202940588462a14b42bc74a508f8e9218e20ded0ab1f6216048548fb30086167c7d281bd211e20743c287c91d2a084485d90a4a15742ac74a508f870e0e6c240908ea16b159c2b083e7079d42ae84c80428f431ca424986a880873a540218fa509a3167c8534043a15642a47d985670ac642d43e1877d107e010c01a80371b9e38e420a841f092a3ea47d684d10819010e85a87c90f0a20748558e9500660e1c02190a91f6616042b485670ac2007408a8e39092a0e841ea83d71f4e02341e7810d085e118e6e784151f51045608a87c90f0a20743e1877d107e0e1c8548fb30b02049c0948f971f561a042448463074212e43d050b59d2a00cc1088581214942ae74a8033070e08448548fb30b0242ac01b8e39216a4232855ce950066084402190a91f6616042b48567003a42ac85ac81d0f0a1f2485250ab870e42341d18e39091204a47d547a18ace15841ea83d707a23e9a3c0c81b0f021e840a14043808642ac7d185690ac6333c74a802b1b9e42d478890b9052942d602190bb216a3ec285dc59f1d2a00cc7d250ab80863a540198fa50b3e0ae47d84043808642ac74a50b980a6014400190b711030d340fa48199032226c44050b7837e042c06350b5853a3d0a859c1b703e942ae02a8eef0426160485550b19e2242be14c8f42a15b084c2c08e952157093411140439d2a010c02b8fa70f861df43e680551dde084c2d2824d045642ac78882c51e8542ae02b8fa70b4a015477787c30efa1f340218213049a08ac16185690ac60a4a854ce950b3a429e7d882af1e8542968518222837b0f540de50a384be3d0a850c429085e3e9c2d28049077d424601a9090a13f1e0444a86a8a13b0aec74a509b8dc205a419041bd837a3ea4849c0b1014e20ae7888dcf05423a520ded09d212606f440a877d10560e1c2b08097003200341eb8fa7079e10a41ff86091e2202946e78e95055a3d0a849c02d004e424a0dec1bd1f66167484d41bd870e16041d18481211a123c2448e391f5a3eac0de909f1f4d424e6ab90931b9d06f600c8565002a11f40ca847b0ac200340028ccf079e130407581f5037a054284fc3d7213b3ebc2cb909b9d2a3ec484cc2a305763c440528dcea12f0034002808ca12b006400283aaa12700340029091821a0232847c387211a38e400a800507360e7c247802d1f5a373c0e3814aa11b164401884950745422e246811b0285422637081690995421e0fe81e10a9a1ee445d886289a3134426d8fab071a19fc08d8464a10b050c3e388830f41420e378876ca10300f41d547ad8f5a21b4452507f83ce079416d8767064541f632882daa0f70dd40ac86cb061a1bbc3fc88bb1139054e38b84e6829b054c003814ca0f341e415782ad1a1941e667d82b51a55025605280c6812702540018092824b0e4c09250778b6209dc18a805d048141d60918148824b186c058840a8247049409181f4a0e7131437150718fe222a4449506f8bb2418e83187cca0db151432d843ca06b087481a47d58c7a07d23c4c7890fa920964308824a0d71d7c33688b920d322ec4425067915220aa832c77d1041418e4548878a0b30e3c82c482d904620b2830c4171eb521163c08844a0bf16941df505d8efe21ea82dc59b20b5208e3bf88228f9f22ac3e7505b871e0fa41d550598b4212ac1d750578eea1bb282acd8f0b363662829c8a90f994146100853700de153c827c103209b21a43cdc88d0f3518f60b18167003918e631e85630c7105960b281610039412e38b818d09cd412631580bd0849411e0308240a08b0da4821c2070701410640488bb11591b1603e808300391afe36285650d7d40fe6db8da505763c2a6dbc2af055a0a646db503d84320b34147503b9d8e3a1415a8d94a0730aec1578dcca06f3e942418faaa06b049c3478300a06706240c6840ca0630864009856f048507460f381ed03a135961eb83dd1ac940be20884d3137540b602c805d03e940ae01e83aea05300ec0a84cf9a05233e401080251aed33e68148d0f005633e2814c023005200bc67d5027854e0acc15c8e62a04b40946fc841f20294096210841d1be9) (ReplayFast.packedGroup 6 0x22c440547dd91621f72439c8bb10e51e1e45d878690ab22ec42a484d9176213241ac8bb1069202645d88088ff322ec3fc488391062252417c89b105d1fbe44d87ee900f22ac40347ed91561fb2438c8a910e11dee454877a907f22a441f475f91821d7a45cc8bd0ebd21de461875e90eb22fc3af487391721d7a2afc8730abd21c6438855e8f8321dc2af47bf90ea157a0f0c7bf03c11ef63de81e08f731f040f047878f720782000c78700011e0e3c180008ef71dec000453b807e129c1d7434186e60d021a1c37306850d161b9834489af14e426b44bb8a7612ea25ec53b097910b629e842c88030e2c2004465871a11928b1c5370a99152629b85488a9714dc2a5515b871e458a0a9c54102a5447e10c911ea0570e3c815512f843644ba894c3952251153e101854ea1af0e4c86b50df8d32437a85ec393217942361c3908ca127082484950b580ae42d2863c393218d1e161c487849e230e3c7885081871e420285dc5412175412e290904a887b151421e428f84360a3a149c21b05250a4610d8290875b0e3c1d643ab871e0eaa271c54109c50ea61c783a8875f0e3c1d743a7871e0e9a207c393081d10261c98408880f0e4c2034477872a11da120c219048108f610c823c84870864121429584360a5281ec0a920790bf610e82fc86030874180447f872a11fa23cc39508f108ee10c823a87a30e441e844cf8a86133a266c5430999132e2a184ca85ff087417f4303843a0c0a14bc21b052d0f4e1c883d2879f0e441e743cb87220f2a1e6c3910799102e1c9840a881b0e4c206447d872a11f2263c543098d13262a184c88aab14fc2aa44eb8a8213aa273c54109cd13962a084e489d315042745033872640ca896c39122b544761ca911ca227086c889457d8afa44b2876c20721d942262a1908890430874410505b807a416a83bc21920ed416601f9058a307166435e47b18a6e153443288b10f620dcc0c09087035e034c05a8112a303082c1c1517f8a1230328bec17522f7219c3d4c8a30f5145e659f8bfd1d0a0ba41758a3b089e30ea8bbc23b048216d416c51758a2a30328b9c65105b145c60f9876ca2df0b5407680e501151eee3dd81e0a2db00c41d0516b8b3217e48b4c56d0d791f5e45187d690a721b442947fd91461ff28b3c05903e945963288678912f1a9c1d0881d112d050608c8140a2c7167c1d751618c5e18c42bf4153832a054a8afc05500c20fc28aec76d05a607d28adc0610b760f4a8acc0ed01d200721d0c3870741455e2b78013047d455629185549e9b38c47a681a11b8d454e8a9848d091238fa8a9ce49092a3f5223dc39508f54546072907c909f065407081f483ab1ddc29d914b08c2215442b88bb1162218c427854d03aa12ea8a7c7770a0e45048a6c1fd10de06b43dbc8130f6d452e0c2871108c2135a752c71906ad38367068ea51c16121c75445518a6e15428a4c5b10bf9451e7ec8e4d0922404a8a2c64d0c9615fa8a1c8671143228c45051418a6e07f4283854ca27f16c42fc513d80aa00dc045513b882610846f751398ec21d2a0a0c3870062050487e83a088f71a6423d5137872a0e3c25951358a861b741e384cc88f704cc23d5133a132446c2bf513187e210bc1e9512f8726186c2bf512d8ade004c120512b80aa022a894c12908f9449e00580130115449688d911ea247003c04551219d7e120c753511f80aa090288ec5410a8611da88dc5b90b6a1db217ac21705e9446615982bd1b11445e1ca812908f53b0638c83589c1b3b0470684831c213b06248848b1d8142fe1ca847aa0d321f43c7c8610f1d1f9606b83750c8e1de485f866d20d21f9288ac0d70591444e30d80b105290dee103837aa223161c2ec510f85ae442e32c86550afd0e761c3839c9fd70fc421a83d295f7290405c8afa9b9f373c7ec83db1f91373e1ee83d91fd535fe6e781711afd37f661d8c3121e230fa6f5cdeb221637742098dfca21737ac88584111bbd44361ee85870741442e20b8deb9bda37ac20e8dd8a2131d8437f4d739a6a35341298d72a20f106420a8fdea20b1afc34684aea20716341d1481d90c22072880c59d0e8a1af287fc387083e068c846814321fb207c3d1c8110f4543ee2b5856d0e4943e62b185650e49411e2dd9046a1ef165c2d890c8a1eb083c1c050f38c8e0ddc17380d7058d43c63b887090c4613f4399866b21df22bc4588886a1db0dbc1c050eb8c8e1894335454f8a6e1de42a750e984160e02873d0c90ed9439637a876c8fe322a43f850e38c4a189c63d50e1a1c2164c2c78fe2a1c33ab42c58eaea1bf04cc23f430b86ea0c2a86ec77d102d436e013839ea1b30e4402d80f107a5435e0538408a1ab150c31e801d030e07d2869c8bb0fc94346703824b1c31433e29b854f0356433643290cb91621ec2864c7150e2615fa068c6130cb90336066800501a108fe10c823ea18f029c20550478432411a862c3350705430e30b840b080e005c38d857ea183166437b85f8a17f191c11382c8a17b029c20650bb8e3611b427350af8b2e42b6307863690d721b443550a98076048c00e50a78e424266325876ca12714fc2928554a0bf1504391876c9e2300fc1d54b5b8bbe1be243dc20f0705208634c813306011f36072820b02251e36344857f0da61b020a1c4950232050a111c58904451e162d4804f0781)) (q (ReplayFast.packedGroup 6 0x434c4048343058d19f60cb872309d119be3ed8833231a2cfc61d82eb17fa17446068627017e19a4447879d0cde28ec0fd8073020519be1b58bef06be2cfc61d82eb181a189c5fe85d10cd2221c3ee82bf05122e8c143888521a619f416c86550cb619642ff8f911b921d2431b90c71f16167c7ba84111eb919a633787550cd120ce59f8c3b0fb62ff42e88c0d06be30fc3b8862305d619bc447888710d620cc44a90db15ee452c61b85090e661c2c1b48beea29730343ed8bfd167e30ec2e88c3f05d6188c3b8866f111e21ac4198887112a436c57b835f041218e48ca87330eb2467c6fe50db987630fc311877106be145439987030eb21c2c6fe8bef032e02fc213842507320fcc61184e90a2e30dc0fe91628fb7303461d80b7167e1f6c61b877921b630fc8a5918d86de2bda8a5c35f03fa142c8b188652196452a86dc77906be188c28490db22c643de1008a90a1b72194434889511161ccc3ac866b04be19923edcc0d18762cfc8c690f70fb645d457b47db86be113451d81fb0176436c3cb90cb06d6083c5f787db2261436e86d8102a1ef30ec8c6835f233a082487b519f8a363e328cecc3b181a30fc3118771231a2cfc1af8af70a2a2a440fc844d147602ec03781030f2e1e7444a888f0e661d64335518d967e0bbc2268a3a8cfb034c0728ba30c8e0a2416340b7816e0dbc33e517981ca0b628bac52707c144962a790cd035d441e07291728cfb2bdc33e8c37220e19f461b8af7224a02da8a5c36b17de02fc898c181035d44960fe854b03fa0d7c43290cb06d62fbc0c081af017e3032883c50b181943be0d790cfa19a458a414c71709d119f657b80b70cfa083c3edc8bd18461444606467d8fb62bdc5488bfd1052024c51d8b3f00ea02dc33e90cf1a9119f65488af70a4619f2414c20d167e01d405b835f105243bc2288c3b05d63a1a877c1f90a4614646118c31027e060c0bc81ad0f4f432c3d34829864e0e0a3edc0b7167e083c5488af7089a22f433ec14d184604fc51d8af7181a02ec06682e91af1055e1398550816f055c61f912502ae13b405b83e1841215521a1c1db068909be31d916482af02dc1038c3f02ae30dc3b98a91040245e48b18865112a218c40488670fae1ea459f8075016e0d7c1b48bef0e161ccc1c18a91167e0c9c19d817702aa07640ad8343068a30ac179829d0dc209bc112832482af02dc8bc8b3f152201d41ea8383064e0f840ab8a3b012644c20abd179167e2a4403a8157187d0f8617483e08b97458c139c86b111d02de57b8c3f22ea2cfc5488af703f202dc61f914b04e630dc3b9916310d21e6c1c1820b231a28ea164c65b05b109ce05b887a83bf1924164415788a2111c61d8c19181a1dc42e886230c8a09cc33387db1121045e2cd83a6816f0de41938af7187e0cec8ba9179167e2a4403a8af703f230fc1af85cb186e14dc3b9916310ce218c43287a910521f5c42a90cb112a05dc0bc815503b2077c0ad811702ae04f409f81af1856308c370919d099e0ec405b870521de1cc439982730cfa187c2df85d110e630ec31f8678a1df0d7c38282b50e65172e8bc8b3f187e0d7c2e58a9115ee1554877814d220d43be03a81f90a2e30c460681830e1243bc51d80bb035e040c422c79b0f65172e59f90cf07c328ec22882eb18750f7e422881a816f26144c08c0d0a1a1dcc05b83e107be1dec2e5842111261a9c39a519d88be119c618870909ad43be2288447187630643b885d10c46191433290ef0e65466e8b191998e66465e44a8864a32b13b42aa5193903a1efa8c8c87310c5463e3c38862a31b01bc05c8102a317081c1c1504f840602f48279162a313014402981f4a263349c0e5913119f5461e2cb85f8a1ef155421f844b0a3643da8c2d04f0a9d45fe07f866b0f3f1e7c4485177801a022a8aac591112d157e441855ea2970e0c10582e9147544ce06c8100a26302f46065125a2fe30da88cce7f0b223a3288ac50d22c5443607482d4a20f308c09f8e2ea207222c33550ff8ca20b5a87bcc19181a30ec3228dfca1d704cc34c8302a1b701bc54850cf85d22cfa861c7a902ed1ec60fe87b0a173086489950b7872644c2843c537210d426600690b8a0f708648bb41d58d9207525adc2192249230e0fe90ce8fcb0bbc3f2454d8eee1532460c77121d51e862c587a0917f0cb483d48bd8a7e4552427c541109d22ee29c914a9163106c88348af804e443238ac715213122ae15c911891530ddc88a48a3843243da44dc387220522361c390da90db00c487f42238422088a430c035216d21761c990c2828700c40a148138da62d6a268c03509a10b1e1bb82c688070e2c20143c187120f02186c375061908b6109822c8457084c11542c986ee0b221ffc38b07fd0c261ba830885970ddc16542f7842e0bda1cfc387073d0e6e1c3839a87470e1c1d143bf87120efa26cc53909b110ae29e842a8f73204c3dc480f9026203a401c81310051f8e40987e28fb7204c3ed479f90261e7a0f0c86d03c11ed643687b4906721b4419483d90da20f2408c86d10b91e76436879c8003204400047cb90221f2a3c9c8110f251e4640887908fef20443fb478390c21e0a423c861108d222e446888a9077223441d47d9911a1f62425c8a31095214645188509053228c4144895916222ba42bc8b110ad20c645888309017) (q (ReplayFast.packedGroup 6 0x35405b90f481ab188406a8b3f181a2bdc61b850b147602ec0fd80b707020df40f381e9064e2a4419d86cd1746194483e822504720c5c3b682e900de261c4c1905102061dcc3cc8c3f0fae1c4c138916118451b3603782e502061e6c434854a8c43035459f8c0d15ee30dc2858a3b017630ec177877920a22a4206acc3701aa303457b850b147607ec05b898713060e041be8a9103ce07a4193833317ba056431082e11746194483e8225046609dc8b2861f0d9a30fc31890c90eda1b1c186880110d6152a366c1590a1602ec0fd8773236a46f4433886517fa1ff4418889508820c342128c190d8e1d5c1fa876d0e6630c4391836517dd188654880b706fa0ccc5ee8159064e0e040f381e3181a2bdc2858a3b0176188406c80d718322e8c220907d17fa09d403880cd1a0118861ba853703f602dc07f87990f2a1e6c3fe878710d206048da916317de30fc3a98ec105e60c2a06acc0d15ee30dc51d8c3b08b211741ea8245016e0e041be8a9103ce0c9c1998bdd05da0564285854f10d2222c3cd88670ffa1de405d81fb130a26048c280ff00d6019c0ed80d501ae230c5d181390cb61dec16d8879044a0c343ae86cd0cd619b431085d8a36b14343b99162916b06041dec70b068904f63088290816f02dc45a8c0d08a230dc09e835f06de0da41de8c3ea32b1c2c6fec201209102de51d80b71bf9308e2df9164816f02dc45a8a9110f60ccc5ee815903fe0c9c2258c0d17fa02f403891b5184537f651d8dfd186d430e14483449bfb080c09e835f06de0da48ca8c3e916b470451d813d237e08241b78369187e2fbc2238dfd1832074c2aa870b187630343118771237e04f41af84ed0a361ccc61888b5102221126fed1c1147630ec6fe813d05c62e8c05b91bf152208241c1833317ba05641b78c3f181a188c3b88327218615528e1c8510979430e09e836f187e0da45f7870b06be13b40e587330f9a22cc03290c29bfb470451d8c0d027a46fc1048c3b06be0dbc2238c190c8a37f428d8554a38330ec176813d06de30ec6068c3f0c4604f48df82090c7202f46e581cb0aa946fe09e836f187e30dc606813d06be0da41decbef0e160ef20abc1570cd546f61018071237715448bd8176a35f1de48cc854e910f0fcc2154855807a0ea209ed1af186e221c2238c19027a303457b80bf06be08341b58bef152207e42aa818109da14640d78c310f5e215442251af827a2bdc0fe835f06d62fbc0c08c0d0a1602fc8d751b18a1602fc877518d85aa0b6c32a8294910f221c61d91b1186e2bdc51d80b9016e21ec5488327066646340ac8bdc910f04f48d88c37181a189c44391b98e9246de1078554a36b05dc8d9c7a90f3146c609e8a3b15ee02e40fd835f181a142c1b58bef030246be0d790cb10ca152a8d6d0a523571f2c40f51a980e2040c8268550a34f434c3ca51a58a321552422c71107ea13623aac0df085905fe2868754827b30fc57b80b706be211461b8371234a30ec548813d1476082c1c1832706662f740ac817e98571c8c275417f95ee30fc61b850d0ee607f46159163181a2e8c433904901ca1ff43ab907d044a0c3209ec35f017214343b981fd130a26048b18865219620c444a81b3027a3034315842702fe164439a51a586be1434312877303fa26144c0916310ca21a48658831112a222c39987350eb219942c28c0d017e109c0bf803103651d560fe82ed0172153c3aa886903b61e6c07f4c2b889e11245fe8c1915ee30fc61b850d03fa1dcc8b18863106a303432480df085610b41f983f5076630c46158723032e468e27584e908ce14ca422caf7016e303442280bf10f60c9c1998a9117ba05642288a3b231b07e42258c2317fa1e6403890c2a1ef00ec06442fb8e3a063c17d835c9847112c2228bfd183201c445bc0d901f521166068c3f1876188c05b835f0c720dc4107838306662114443cc0d15ee02fc51d80cd05da372a422cc0d0c462bdc2238c190f6630c43918197108a13a4273812510420d72422ca9115ee145c611814d027e393a3d9c6230ee214540c1870907ea1ccc44384d88f2f1ccc337c7b7116d087e0d7884501fd02de10f8c0d231a1e5c61b850b03fa19bc10f80b706be0dac5f780bf030206bc3d787b3219620243cd886522c61d441a2828705320a245d1865105b2034c07280ff1475100e0aa81f4843f30fc10f83690f2e30dc1af8bef0e1630341ded0f72091087e4c0898506be1e5c61b8c3f15ee02dc59f8221043e30340bfc77303fa14348b18865112a20c48658863106a02fc3159049084e06bc0d984250e6a1d6438387090e0a076c0be817f092a1a9c449906710e21dec20183bd0859468602a823e9dab0a8c76a519597de1c2c60690498ee61424315919a8f2f41241b78af706d62fbc0c0820f0cde2cfc1af84510896303451d8bfd017e0ba40fd807302061e5c8659195035d467e2d8823ea093412461f514b8b3e0e9a824cb3f0cde30342288a3b08962ff42228c1901b2412457b8209017a0ba48a58554a33b056c0bb514b83963712824c07306be14540fd80bb01f61e5c8658831035e05ec0c1818118622fbc391862b2092109c1f9839909d2145c6115125831a13a286dc645085523062dd83d0910f204445a483381b2191408082650cd91f6e3a284b68eab07f489243438e1623043238289110a) (ReplayFast.packedGroup 6 0x102a985c2930ad608fa984c61b08194ba697482f6a60f14ac0c68532a6074c0c6c18d77055e35e2953c265254d4c0e9818e4ea60b0d1c18153038576383a980d08906014bfe15d8d6c877f16941ed8049077d4bf61878240a3f7169c8fd52f7a5ee37ea97dc5a507b6176297cc447079d4bde80e82bb1d914bd61878300a5e7427480c52378dc248da978c5630ac210bc1e7800d08151fbe01580251a091f463f787d0a5df005406743df87be0e8a3e7c7cf0f894bb600a80caa5d7164c34090a505ea4ba63f887c2a5cf04843438464a5cb1d0c3e0c59d0d85084e17b87f70f81012e109809d00960002971c4d308c94b863c4881ea5bf00340655293806a4a4a96ec00725b7005406452d98e9218ea963c597258d4b5e24486a6a5ab155422d52d380ee41a42eb52d18b4a175a416c82d07fd4b3e34690bea59b42948d5839ea597071406752c9804e0e8486e8076a58f19dc2fb52c58ad618ea94cc29125320a3a961c56b0c654b060e4814aa57f15cc31952bd82b648c43d6c7ad02e94aee32f85d6a573183c8634141892a0502957c033255e429203cc04900f14ade31992b58ae61af2959c68d0252128c85f52b18006003c0a752af8f8a444682e91109847308c85252ad809205c403c52ab85fe0bf42b6800f04854aa6176917ea54f009411147538ea6175a952c60907fd4a8e00383aea54315ac20547d78b121f5c111529f8a7a037c0f0529d8b760184121529b8bde1be294cc56b001a090a94bc60f21794a562cd83e91e214a4e0469291801a0322947c05707a1100604f860908014a362d084a520554a2e01c83aaa5131a3c17f5287802a053a93cd27921494a1634692838b321b02814c1c720514a06052828ea4ff0f6c2d28049078144461eb85a5222149f62d783d0a4f704a40a752798d4e49de44187c6a4eb00e41f683aaa4e700e41d752718d021a9a937c3730e1621ca239c56d079e11ca267c21b04320b5a239c473099d49b62f886788d271a5c349526b8e161cca934c0bb03f606ba933c5a12101499635886b92215498e3088632930b037c4c252618ece19e28f5c20301b247ac2a8525f804a09842c980790eff1dfc852525d82b61ddc92dc20124b305d43d488670aa1495e0cb872309cd495635a86fc8e631dcc398525381c2038c00e52518dbe0c92927c1fb10c621a43c3879b033a03ea618c203186149361018550a497082c924c3390705491e822918ca48b0d9c14488b4a48714340d7524182b61b2425d4d5984c23a2268ed1970e691e5e1b2879690df21bc68e8e9704ba3d1268ec26b04ca39ea437cd3f1ab2097c68e48038aa2438c401886ea47f01d46a350a9814a086c854523d83fa060c27a90eea45f0cb491750e3865a0564365830ca13b427415d82b51d1142766e482af1b31374684e8dbb055e362a642cdd1055a3a6263cd0e3190a18ac63c503ba07648ee91d82bb055e371291dcf87055a37e291cc6250e6948de0b484cea46b1c248cd5233840205da918c6c90dd948be0ac9218a45b37ac4588fcf08423ffa915c131025a07d2914c70b2091489e0ad92189ff33fe46fc84151fb52c56284850b09e22c52911c3eb00720242563d2230c4e2b1a912c467098d299e53385090a1a297a533cab30a16299a911c62b0c4a2aba812d0251fad48861f583a8a43f0fbc2ff521d8a12142c2818b0ea43702fc52b4b1795b20bac58b52198eee46ee10091baa42f000c00680cea42b0ccc43d5213831607d2908c18b06b52cfe0388b3ea41f1de4312870909e61cca906ce7d1b7a0a8478051d782be475a905c16b03e9482605292078c220a4a902c18b1d81221617480b91b11180643988848bff17fc2b08600a36b03640fd91b5209a03fa901c0ed046e0b6a3dec7bd01fd480601a80c6a3ff119c265518f8a6e056c8c78550a3e347c40c882fca3fb167435e51fb808e08b28edc65b23b547c641091f105fd47e630c8294a3ef18947c351f583fa46d28f9c7090e6547c634b84e6a3df00dc04651eda31202328f5c42b23d320ec43451e78a0a080439851e582d21332398d163232e1cc28f1c47f0969466e3b9919aa3c30b6c11882370675477e8ac82daa3bb0e541c984e4a3b703c416d51d983ba04028ebc6cf061547561448f068f4f003c0a441a98f4e06a28e1d1c31071474e1998382a35f19bc0d747e790161f9a3cbc1810e161e5c0d751038c4a0bb43b9854f235e21a43ac9102a3a300ec04a51cf88ce4222164c0f1059147363c9881ea397417440b51c980ca08942df8282a38f00f48ad51c5806e462400e51c19f8e38ec24a8fb6a37f462404550f3a32e458a1d4c039075141462db83d0987f158c2b986c0987721444334c3790ae2192618c0d901fd308e8d583a0983303648bf4c0d83ce0e025fec84d17df218c2a84bdd818a43521dec18107792e8e032817681ab061c0c4801c816f035405b90e8877b0d941de4b3f82b205da3cfc5d100e619a43cf81028f7b1e6c3de483790ae20da442c8850cd505e62a8917b02f1260632380d710c621a4869879b111643cc4c080fe95ef371c6df84111b85035606a80b720852a4620a8f5e94771b643b6498787ea2616324842a93071c741ac86938d261db24c0c2a90cd51f5e2ec8753a0ba1f12366c6cd083e10647ab46cd9eb610547b9462188ce139c3b084ca81ab)))) (q (q (ReplayFast.packedGroup 6 0x23d42bf48478a0e392a420c6530afd208e31287710cd51f2605282948f7f1d8c3a5479183061a0e0fe81ae8cc31ddc918455d8d020bd229ac77704022ff4920440f87ae45b203cc07907834d8464e407980f200f42d083af0782162465643c180f24d749a78ce3269233a4207838926de0f0434186070f7e084465643c180f212ac65085a126ba4a34677934f19c64d2467484d32682324c011804924ce0f54207887d0f92046c2408c870d3a4dbc29a855d08ca3314424884104d61e4441185d90bae4ab41e086c90eea1bb4330932a8abb15642558ca10b424d046498cc5004609ac8528cac881f01e49a48ce90956328408d8481251a33bc9a78ce30b424d74423840f0aba499c1ea878f007a0e249a08c93198a0124011826b0f0601dc04b90a0881f046c9714079a6ba0e249b785410a8a16fc9ba8cd70b0e01e49b08ca107f64ca464a8c9d195a33cc6748ccd042200cc343840f10e220541cf84131957435c671440f8c0618142078ce2992b16fc03c8ca126ba4dd41fd936119ae32dc81a830f0b0e32746568cf3199e4d3c019826319c6104c96647938d1a11fa03ccc9519ae01e49ae9375195e4dc42c380310742205c82e881f0f2633bc659865f197232ac0868c9d0132026c65e933f19c532e632f8031195603d40868c9d0346107c0604caf99ae01e49ae93750b0e00c41d0881720ba32bc659d36f0bae32b412f8cc4995f33a466b8137195e12bc6778541198a198c6798cb5264e338a657cc95196e32bc662865f00aa1dac0f9853f0a8a198c679859d0e8618cc22c856b0c22022416c823e995f197c29f854508a532ae29f854508b132569ae83b10b7e0fc466b807926be4d72648c68f0d7921660179085214911e6086845482770d1c19040dd8eee48f203cc07901ba335c24a8cf481bb0374240935a81bb01e42458cd680f34d7406e84810aca44742d08caf0b3e4d2c910807881bb1204939848126ba150c2a08cab205601e4951847880f301e4648848d10b2325203cc13719f2120406e8cad00920f6c1c4858904ca04ec03c877d0f8a170a09dc2650b12084409d90a50f861dec671809b193932be6578cf7091a33aa657c493090e33b2655c48119564cb4677849319e932ae677848719d1225e29f854508a9171e0e290f68b8b1fc410b887105ee180c98f45c384ca42922abc5570ab6170c44b83a10b8a46b22e1c5570ab6170c2e39278995309d488f4ca5a0a61e2a64bc5730aca18ea611c03318450fee650936119e2150499483fb1956325c94b9059268632a46538caf0b0e1044241839b102a20fc9ac8ca526aa1a3c81a8cb319721d940f481ef24120d6c862910099a302941494cb9a06a0c3c3b581f305b532ce34781e906fe1da437f9100904f097c1328c8c903b1e4441343fb99420fec2ce905919820aac14c8cd126a232ea1fdc3fb0dca32849b08cf10a82327494b881d048a097c1268265227a32ca65ac48308224c4a40ec0330b1242943e487c5103a41741cf85d9196a4d0c2088cb887f74dec678858919424ca42ce93610a824df464e929719ae0e1c01990a50f861f2440e839f074212049a186c10cf60fec208848319c10fee2c48211197233941fd8870a653128c994537da0b232829bdcca126c233c412f824d04ca32746598245227b3234086913ca6f30c3c17f53778b3e42021fdc5410a8a0fec1fb8c12881f15042a280a7081d4dd61eb8cd6a30b080c8c2537386020d729b8c49b26594dbe2d385a526b94db600a8148a6af4d5c40b536b83361c9c29753698b4e011c12c822aa6cf1b2c43953658c220a5266dc49d265122d6304887090b314fc2a084a510b222d265ac5430a8a169c2d28cb5225a336a9b1c00505294d8666282ad19594d7e649935f04d633129afc04907ae161c29f854508aa03d4964535d8a86151465b912d19b9456e02a809099bf00fc8ad4cb98a8615142d385a5197244b466f535ba65a33a29acc4d325cd4d5e82e85d4a6ab1a3c9a9c12706054d463a29310a60b1a3c982534f8a82151486b532b914221d245ad28d0a7e07a40f7854120b24caa42cc7470a55203e089845489af450c377404b8d021e8c2c883870286046435486a703f2060c99182f705ea140426b836502b2216442f87fd101e1ee4871804b11694d360ad82010ee645f48b1534b8eca14fc2a0852b0a5a072c3a65349893e4cb284fd09f10354d1e2b092c4a68b302457584f5180d4d0e3a1853f0a8212a4295453b8b3e14ea9a0c3eb25154cfe2a085450162186c20740dd8a8215142048407000a158c1d740db81b603743bd533d91421bba99dc5430a82437a99cc44f03e607a42cf928b2102044a336c2730cd94cde05293358c2218e4999c36b05294cc61ee83db19ae33741e683cb000615841d54c19903e1e4460c8078a65f197c31a53298a861504994532d8d1a4472995c1cd0a594ca60948478a1bf0e5486f4c19902e417440f8791102a41942d283bf0092175c03b864505da07fc60c53278a821514992c60f080d2bde3b987348d9b1b3457b53238d0a1c2c17b48c180c22302990c5370a0a1a8c2a691430dd9472e8e585d6a63f0cf414a531d809e08aa963c6770c6615ac306860b21ca4b1a98dc5af079d4c6642387f4a62f1d2498853158e2e138a989c4d318d54c46308863aa61f184431b530d8c1e) (ReplayFast.packedGroup 6 0x10447654d739ae63b3a9e3c435276a282c5ac53b5a82a09aca0b8ecea13b4e1c2b1856116b242749be93cd0f924ed41b59348a75b018411f4d159a2a094c69452e396ea2dbc5be8b610f662b4a6cdc05d278d361e01e80ce948f18943138b6c88734e142b1856108724b8c2cd8d871b3617b413b8a47277a40ec9d693d599a2506a9d6c65b275a4f3282ac7630ed61d9c83b915c9b37507c9c24d93a7be34926c3c59b0872158c2b08d870bda4f2432e93d52815361e17485bf0872284c32d9419236e2da49c780bd20aa366c6c9829d024a361aa0cd39914254b8e9c2843925c628e2a02d31328354b8e9c284390ac61584a0f828125c6501421f93dd0cba41e416780f9283150169cc9404a5c70a042b092e2a83f10e4509865b08b246dca0ed38f207510e617682eb08724efc2f68a08a8373b1c14e8e6e9c27384c3318e1488730b8c17684390b36115c32d8435277a2872a0ccd87053a366a971d3c527920a042b1856128160ccc50592e3048542762b09313278a282ea0a93b5053a39cc1ed8e6c911b011c446443985c60bb42b185610ed60de4505833906660a049e293c90cba28741218a2508724ed4001800d00ba173484e93d903e939d673a829b1b35282e2b082eb05c60bb42b18a07141650649e693b50cc60a74312909d1ce6285c1b587c8a833158498993c5276a198ca0bc29d1ce54ebe07493aea0c7169c9b490630bad50566959413853a345aa08c2b5053a361a9d6d31b00064eb29cec763273950361fa8de88c0f40742098fdc867f0c9c31f897d016e25e461a8c17066614dc101877701b22a3c5ed91eb0aa250341ba81590d96219c43187fd0f0e21cc87190f7023a181c19f540f8d964a8aa06c0b7186a305c3bb8203085a47a42a84d65851236c26b0cd6b1aca35829dcc1ed27720b52511c197031a0dc2509d40d14260b7c511540d85c20ba4592540b948e0b845dd540986920c0aa03ca39280b0b845d04ded87ea37b29c8c5630ac24e1c2219390a807119c2565401944e27d451b80b727ff0564365922f0ef208042a888670f521ff4450817521c61bbc652c02319494ff63c58076a7f7196c22953f997f22ba406e8bf6a7ef373c6b553f58cb6116a9e6c65b27994fce1068452a7e31d9c37f53ef800a003404850998ed600d4045909922dd4fb676282531cb54fae83b81f4a7d301540298324a7cf1ddc9f2c2010aa14f86121800300ba4f82948c00325214f8e8af8240a7c34f0c5fe53df84a2396a9eec0cd27b7072c8db53d9836e031a96dc03b25b54f5e0ac91baa7ab10d49de53d3a4de22729e8c7630ed61d9c83b824122ba4f3e00193c2a79b33941e5800d01da33848c6834d05a94f2e3e988250f094f2632d8456a78302443b5800d23124f049be53c7862a09029e2c43500c20f3a9e1c0a3036e033a9e0c34d23194efe76386631d894ed676793b51a554ef66928ea707b23ac29ddc04925914ee61a680ad23194ede1a68294a76b0f6c75a53b38eee4e229c8d3910cb90cfe34285a9067e084a9d8c1c902994ebe05282d4a75b079c0df809505a94eae1b58302a75305540bb510d8862049488653a787064e9610380cca7471dac0e29074a70f4e1c9d0c1f102254e7e8348076a73b148c3a5539b809222329ccc65b08b14e5e3889190a72b149422c53938ac64e469be87c9014a0da406752db838a4b6c0a4538f839603329c6d22b08fd3ffe27e83f51ffd4e2e3b386f89ae709ac6b95385a70a3b1a9c4c4d70aa14e1e2b1856126be044c5fe80e50cb94e161598e9ca67b4cf42a84ebb8d961bba751cebb1d52105c7514ebb8826107475d533d90ce1b2c99e488d804e223286ec3ef0125223603b90dd11194e0e8a18550a7031dd4365937f8cca1bbc4508888a6fb039416a537b90d2222c3324d938842104c6c95375814a032a9afc1e303da044a701cfe3200a1054701510d8cba4434205535b82560c02908c35b2422064c0675351804e0f74652c04726d2329403b534f821a4d2e01a80caa6932da43158b8ca68710c4863533f80ae0f3a996c68102320bda994d1cb073d3a7e74f82b30562366a74fcd8d056a3a7a990c43521694c4e2b1856126254c7e10281128abb04642ae5313859e08fc971c00d05254abe0568292a55b0b3c1484179840205e28c7c201231d478607691e093030bb44c051a983fe46a23cfc2ef0f3d155e0198556a5471dbc990523589e648d294fc587255d48e63b89238a48707f492151e78ee6479a59fc1ff167d0d0e1b1834299db16ac67648f383fa23ca3c8c4f50f21170e2c485c2a52f00bc852440f8b0e103a946c377253d261e06f8986908b0614422417f86ce05fa2a6c5370a9947ee12c91fa8fdf00cc3f748af870e22ba825c541209549e6004800b228949d6437825b04d234a2206c4db08194266052805100aa4264939d18d051d479637091e4a35b16ac2d6876ca27b166c93a511d8b36420287bc6cb0615428605280a105b142168b191e9085934763bc86231a3a47d26acc18d09cd33de3b387630d364512239c00f02c611ca676c60b0b2e15fa675c27b012533962d983ce99c31d9c2a18167099a333e02d81f4997321bc65bc26704da3562659c20501c607d242cc11910b132be2d3822a992b1a4c1814bfd8a8a039c0fa48f584320e442dd90c891e713d48b1487d91e6)) (q (ReplayFast.packedGroup 6 0x3c8c0b6813b143e4e44199832705c60abc31f8ea305020194100877923764fa40ac8baca7d34c8c2e68b929d47158c2b0865d04160e0419982751d454e46100813b055e18fc2df9322a6f71b2c19686eea6471de49bd8550a63b143c39a53139ad6198c6b6523b825e07d2859c1591e5b1de48dd4f23a302287a6dac3370485287e09d8a1f24751f3e76c87cf214933fe67f8dad07b636d278bc3d91bc922fe3ba88be876f00cc85243b591421baa115cda31bca0edc1da822a943f05b450f90b3263a501a50fc16d02764c4c2b1856121660aac157829905c60bb498e83eb0cba33442188f171e3a3c8c50f938f08223cb298ec035019a032c10393af04ea0e0a859d3130bda15841428281066642cc98e8242a1671dac001800d00b201740639043040e42ca98ec65b019a11649ee90429a6b34f41678d34a627033482182070396155422e4f0f859e5062776d04d01f53b662d4931c82db05b481d4e1b825e502265fd3f3022505b691c813b0ac20abc14c816d048e0974a118cbf03664fa265fc5630ac233448d08ed882db48e41058381230204ec14c82af0556158c2b0876302da5054223865d27d2505c2268003007a339465f87c9069a0dac59e8563218e2cbc5988b33159a2d043d98b3909d2145c59a94210732358a65fd37d283e2cba0b6c16d167906ce1058381018606dc0d9416d82760a6415782ab2472158c2b082e302da1974668810d088610d469e8b1d1e420f6c1ec8f310b363c720b6c20b070215840b6803527d24f0c06181b282db196c1058381230203d42b185810ac2114c1ea816d26fa4ee49c887c9014a0d1c0d9801f00760dac5988e1b1dda344c65f8d529ddb1604023877f8efe01da70dce1b1dda32fe08c8b3b214a2b345a087c303fa41243f8932282db158c32d90c7070208442c08561044a4c4ca029423197e3c8c0bd81b7278600941c5800300764bf47138f0f02322cec5348b3316624294566877902da142c3e180db210d46be0c191af23e550966b694219fb60f647f64ef59dea508469a541f8ac20894989941f278a508c2cd8f2107b63cc2a11cd3d262634d2a10c3d91ded507e2b0931328334f1469e8f1d07b23c82974c68125d1505e06793c3014a50149be541584160e042b18561018606dc0d984470cb95046285818121dd4fa61058381230200d406793c3014a50148b741d3944613a20d9c20b23020394a029246836306c40e981b2846f1dac0b2921303ea46340c3823700394e169c293e8a81713b48db41ad83b206b26ebc2ab055e0ab46eb54058ec61dac3b38d9b22b948e69f4938505d64fa28cbc50d23ea465c91c53e99d322cf29eac7fd21ed4e9628691f5219a06ca9c2c2e914713a661768a08979344b486c82d488730f3c07682d482771d9c9c2843917924f541c1918103ca4e946578e99027609fc19185eb27c104ee2b185610ece015416792ad0276090a9f0d3df05da4e4a9ecc18f0d894f5681d8bc908724e1401a8383230245dc430426984d2093c72f4bc988724e142b185610ece4f541c181e527b209f465782cf255a0a4c1a3800d0642090a529cbc905c2294a9efc0b713ea0cb451353d9a302281c32d887b08b13a666e88e98a7ab10e49d2c38323024e929c9c0b717b60cb45475235816e28dc51a80dd140147b602e82409ceb373c69d4cafa82239d23e8ccaf0fa20bc23f1c62b246910e681d87e3087247b40418275270a158c9c993d4a3db47b481d53c78a2e46da8f6d38508721f8c8f680870ac64f1a8f6d1ed20754f4605193d8a78f4efca0d53c1814e032a9dfc7c906d202529dad0eb064944ae8958eaca3db425c01a93d9212e1dac01a886123d94d260c4819306e12c9e17182eb11221734593512b856a363a84cc2b51d691f8e21c87e31427043481d47e388724e143f18a0794260bb417182eb140d3b2e3b5876701220cec007918928124fa26b9c0e506f2456c9e047e3a07600d4895909888734e142b18561087235cc2cd87e30bda3b2c32e8435277a42765c982e317f53b2e6b9938508721f8c2f6909d270a10e46b987e304ee4df42f685630f9a1f241b58bfb1d8e317e312862718bd118623085348fc7158c2b087e307aa110c1f2865d1d961f34a02937d0f920dac6c993491d8d3b2e2cd80f50ac616041758ec7053a18943138b6d06d61f343e48ecb28291f8e2cd85630ac21f8c32e8435277a2eee4488b5905be2eea448c2e305d62c723f1c5ff213a0cd45fd87cd016a0de42df835f0ac618fc17593b526fa0a1c3e4836b16ba18943b8866505821f8c44853b58ac24f4284ec59b0ac24ef49e293cd021e40ea6b9cd730ac64274a0d939b99a240ea84ec281059e506a765ce6b273639b275ec3db1b213a8e9f093869c1b065c1ae4d7388724e142b18561277e35cc32e8379270e334422193c69ae74efc21c93850ace158c2b087630ed6196c0728d73089a0de43e690c71d7a4ed498987c927724e441b5836903ea000c01e803b1fd6168c1f884c102d213ac19d85310d6e3a8c7068c6e9d7b196c2b180e5089a1f3486383790ace15843b58b69280a4ee49be939103ea1f2400180c5007a0dac7f585a31d4614cc0b486b7067535ce9df8439270a158c2b083790f9a42749da93130f9202949e6836b06d235cc6348d87277931a6634862b18b53a8e7518ebd1d5a) (q (ReplayFast.packedGroup 6 0x45348b14ea3947e3a8c76cd4071d970b8c1768a189d4701ec2cb8a3f1d462ee49c24ea386663a66117827e977328fc5dc4e67866a1bea6cece77053636725dcc2eb1d31284610081ff142128fe201844d1772100c03d85970b3a30d41008e6717b628fc5108089016e0a043bb82251049399e61a820b07020d7c8c083350c7202dc1b7836b0eee2bd45f68c0b017e5042628c50b21dd2ee610583812302100c03d859f0b2e16745dc8a21066602241409387044a3a8c16782d3274618e41b78749016e1dd425b8e670402200c6d38c509ccf362c6284da795ce04fc5e94d8b95e604fc60f4c519c1e0a647114bb980f6165c2ce87670df22ee45e3c2eb05c62c625dcc07b04160e048c0863906d60dbc1af85630ac22ee43e680b50f924df4a02817b05d62cec5668b310402142c3f690cd0d052ee605b918106760c9c032932123ca0bac512cb3b244e2cda40ec04924fe207403b440388062894a038a2527910cfe19f8a38962f2c5c6c582991b4d2c5e156829b1ccd2896201807b04160e045128bad0b3a165c51091810666114c32d8ea30502019405b8c35245e2f6a512c20b070201ec5d68a24948b0a6c6c74a3f80f6165c2ce876723021be419d4a2588064fec59e888985be2e82201c40311124f245034a1b8b9a4e02444c07b0b2e16743b386f9016e100c8c086e50676082c1c0807b175a4fec444489185d62cea444c4030ac6158432e8891088e158c2b0865d23021dd4372820b07020c9c201807b0c3e159431f87670b9a3c4c50d80651d96468400386650c7222241b793ab0f522c5c19281f92751286e2cf8597086a4fda201c07b0b2e16742018a1b14424f2450e4a218ece0ce437d4a1d85c60bb45124a1b880644c403d861f0b2e3ccc2018a1d10f60ccc9e485cd10f60c9c03d861f0c7e4e0417182ed143528760328a1d14420bb451f922f1489288631f85cd1e264fd45104a1d8c7e0ccc13f8383045e07dc510813b05c60bb450e4a2185da0b8c510440380f6082c1c08403175b46e431c4ba9a7963b62201d18124962ea4105838106663ccc13a832700ca0b8c20181591e5a4fec5e344038ed62eb462880e52772100c7964ba99e6601941059181064e09d4199838105c642745d4922f27f62ee25d4c76b1752310407293b924bf07d40aa9218a13b4604199832700f6187c31f85cd270242728e1d0ed0c71427631f85cd1e262f62799c07b0b2e0a1419c80b71e664274898c2e305da4f2450e509d9e6601ec2cb8281044a0a14199822b05c60bb49e48a1aa0a70bb45154f3380f6165c140828504163a8c1c0865b0c721d248db84529e63470c2164f2385560ac46ca4f2182b622fc0de81769e2f3b241568dfa9e2708049914ea1a2ea18e2714c1370969385e1d891e4917f056c45f48c383b2230a700c50b1ac1373e0ac90f69acf0bcc87b4d6183fa0d848984d3589d2138c0c890be943f1ddc41248bf87661b2425e48258402200a3f6c7790aa11f3e3bc85488efb1d8c3b5876722ba13ac096816a835307e40d481748d0b38a414c8e168b831dd49bf442583fa057629e86cb0eea0dd4285916310ce218c43288690ffa21cc865883111160c3418484250cca07640ae868507ee170434183610425157e2af86a883bb077421645c39b9e3582115c5cd117d05b61ee83db1d4104ee2e6932280f705b450f87ed00f602245428a1f27e601ec0b6918104ea1584044865b267e0b0c3f6813b055a0abc07a82450b862adc17887eb20a6506411545c3a30209ec925810d1c02173405b407b8fda04ec14c82af143e03d40b682450f9e0f542f68281044a20941678d351e62009403d877d0f8a170a412c16d0f9e17b414082851d46287a3e7c7ed02760a641578a1f02da209410587cf05020b3c84e8a848f9f0e046b382c3048a16042b0859b04ee4f343e78a849b474ee40fa4d678cb60a1413e85990b36089411882cf1e6634d46728f1327d2497c0248f20904b287c78b91808fdb04ec14c82af143e05b43f680890bda0a04a0a8a1f0fda158c2b084430cb91fb609d82ad05320abc50f80f502da09142b088251e464fcc161865b05e21fac3f690530f8a359c13a933f2832368c76c8de4a83309d404180e5282f4ebc77ad247019d0e8e01983a29acf082c1c08bfb1ace0a04167909c9acf0b0c12285810ac2166c13b93cd1dea3b646b3802521494e46024939f25a13c5e50f816d1e2e3a8c140509d8ac234f479883db27213c5e2b185610cba04ec1568299055e166c84e8563282e33446868ddf086a3c5aa0bcd3d1e3a0f6421a8f20a7e704ec1568299055e37e42b18cd11e514fa62b09418a7234f1479048259e46209419c816c904b4e4479182e302760ab414c82af143e05b412285810ac21dac105833307024fa49f9865b01ca505c03e8275267e4ee40fa810d1b4638046f28ed90fa6414c41287c30ed602dc85285cd005e1e146c184b9024605aaa0bc281282b0b3c79453f385c604ec15682af143e05b42b185610cba3a8c140810d1c02111c5dc85cd178d4fa6105838106660c9c12285810ac216fc2cd827b04ee4fa49e693f2a74700ec9d153f38c7e02dc3ba86651112228475d93f2a8132fc43d98bf6a7e71f3c5e653e98ac6158432e8447173d1f3e77a94211ac6359c01987cea7233c8c0b683392722196c2a38452a723) (ReplayFast.packedGroup 6 0x1dbc35186eca823002c00c80cea80b083c9244d5988da35629cec3991fb142ee28b90baa70349949ce48bfa70222fa25dc8a109761a7491853f788da1a6a9fac69d0d354fce44e869d0dd9059e23484cb098e059c1e753ed872a0e442634a3f82b248bc4128a3f1d754fa610e83950d3215fa9e6c2fd0d35482e105838101ca4f243b58ef52772000c003920aa7930ccc8e9822f20fd4ea63b385f50dfd4726412922f23923aea77ad37d01121f340528ef4a73700d404844bb8d9e057c3b1876710a21ff425d539382ee09ac3774ca58402489c6528866a2fb080409f917d22814e1e0ad85352462123492c4eb39d660f6475553818d92213444e86eea6ff0f4c1f85353843608649be4efb9df64fb21ddc201244e219c42887a90d92056c25e921902ea0eec01180769df7097c77d44bb8976475c22f82f30d353bee1238efaa64743b40a653218e8e1afa98ec469098d4a8e03d8636a4ff15fc93ac4692111099e93a826710dd48d60018242a42b1dcc90a522981e607d290ac5090a9146ce0fe91b2a3cf288c27551b38a96219405f90cb0f2133862118dda906f02a4149430ba736397a07bc845106e261a03dc0f7061601ec328856321d20dac14886731cbd0c2e07b807b089e0c2c10590e919c22ffa72fce5f283543ce09f8ade861703dc03d845106153cc60af8f309e671a8c59a4bb9827e06a2541c59d0df11d5e879926a86170c2c546830b01ee460419391b30666492c03d844f0c9e194431f85370ee62a1c3158509016e2a1453c8a891502037c365854910ce218c43288a1106a49bc4188ebb085a2a0c1eb9045084e02fc52c430b8b0201ec328864f01ee113c87491b3249646041998f3323020c9c5c98bf906be18fc1008bf10c5641243ab87050e0e142410087730aa2219c43287fd112a49ac05b8bf3179a25744ad80df02b22094185908524b216a45dc4f3187661b3c79851b380f6194407b844f21d2375c799c20b19c301ec22786750ce6193c32885630ac2338481d8cd1021a3c865058e5f85320abc7944dd7965e0b7c5c94db7852602a40894ce1a67e0f2c1e7800300b636dc6704d3384be091c6994db7a786044a6c0c201210935963838caf8452084a5d5c25d1d892e9e284820108052cfe135825104ba397a57bc2991a7929ee3b786a3263906c605f8367027e06c2456cdb7195d1e5e35c939c8ebf080495186a30eae479a290c521224919be0388f2081ef29ec03d8f33016e19bc1bb80f714f601ec32787630c7e1e5c90a90f506be28b45178a270a7a1b2c57b904521da28a451e870b0ede18ac439875f115a20ec9358985130e13b41f981d314692bde07b807b0f2e19bc51690f50ca2158c0668a01017e2bdc51e836b052235945144af7817e18ac3398df88f2f03dc3cb9043208a43b41af8a29147a28b44fa9195146d1e5e33780f714f601ec06689f5140228dc799864f0ec628b43cb8201244e02fc2858a3d10ca18c48658d6114520dac6eb8e9e8f2f18ac3b78a2f146e2804100850923ea02fc1b3879710c648d49d28a29106a065c09f898514620fcc275845f08ce14d451947ad8f5a1bb2570c3470521212e365926e8cdf03dc03d8651143103de170807b0ca229e407b81ff05c229ec03d864f0ca219bc0388b97173e2e5406c921510f602f407d8b8f064e46cc59f466f81ee0b8403d86511726112c5cf4497817a02e457041b18c5614540d8866f0e6903de03d864f0a8e03dc1ea845481ef29ec03d80f71e6602da07bc1ff05c229ec03d864f0ca2489c434879b092e03dc56f8b97017222da24bd22710c61ddc29b86510c7e410c82290ed040e0d7c1c18333092e1b2c5c8926f1749125e5d38baf24522eaa07bc0f901ee07fc91388652196218c41a886710961ddc2a382e100f629ec2f382450c9e19442b287630c7e033456f8b97172a47ac216850b07e60fd46b08b9d1722065c27484eb08be14d45cd8ba908ce200c5cc814d0a662e3c09f84971b021ba457b52278eee154290dc7a5167d3cce2f38a7f8ece29fa57bc76706660df41c18d7b06d607949a98320954345f42a54a7f86721bfa53ec169064929ee03d865114af295c17482df1431295e50482e1163128860fc876f0a1a100e8798af680f7100c03d8a8e884b0dac31c407b884a01ec799820b175a0e02212ca5705c6109403d859d0b2e28842018a7b27f629fa53dca571e664604199832705c61094201807b0c3e18fc9fd8a7d143629ea212c07b0b3a165c52b8a210806187c2c08f332302082c044832706660e041409387089a089405a84430c7243b41b5842515862ac4532927f154145360fe88e58a16489a212c0b50c7e2a0454688e511ce29645438425151144c60af84ba9e670bb420189f494af3ccc898820b0702100c175914d21da0dac52b4a6ba75e463252bca6f14e6295c535921b24ff142c3bc81fd244f433c6b0514d8c7201ea898c40305d60bb44f94a55971a0ba452a50cd95ea04fc6104f33a1ea2eb403d4ea3975a43d2201c07b0c72100c87a91b900f532960ac87a9114205dc1358eba977304641094a3f994a4962201ca3f1db23a8c51f807b0b2e16742c0865b080630d49c28bdb144205649c980b724320cfc032828488070b0c7518a3f08060f5403d85970b3a2ee45108f32a13b0bb451b4f33848a0bb49f094009e5b))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3da84ed035d06c603d935301121f34a08910b0caa4d0c226820b07020d7c32d876303622bcc60a8c0918721ecc0ae8c2c83631dd460f8af3181230e435181b08f171df4096844d0f151f4609f8b348f172104448477d8ca229549e493e105da04b432d863f0efa43b48228a3721261dd41768a27145e28f45188a290d9614f49e994148efb04b484e865114aa4f249f0877d05da28040ac90f506be083c176878b117a0dac5188a29027e06040d480bf14591e2e176807b285628f431280cd145a02fc6fc477d85da289a341c0cb115915ee28e846d23e21a6a034c201244e219c4508777245e209475d80690fa105e60ac8d66825b04b42a3865127f504b6328812d02f22a3a19fc201244e219c4508777147d0bee167907e846f37446424179816e0cfc105838106be4604193812d20aa194411b90ed05f60194044833b0eee48640bc815b219a1a0c93a8b1085f70cfc105838120aa04b411b836b0ca2195403d87cd0f92507c72f4237a3020c9c105838101ca1dac3be8065011201fc042833b24be15ec2bc93b926920b3c11b801d05f60dc23bec77723020c9c105838101ca15ec2bc86510caa1d8c3b587cd016a4d0c3be93c910062bd406181b70faa491c0fa8225046205ac412812b0f163132401c77706be1ec491e8c2102ba30ba3bec7cd0eee082c1c0835f23020c9c3288659067606cc1b882f90f162bd4341c7770f62308493a8c28825b04b405b43bb9c260abc14c8e2682bb11b48f3412d8efa0eec3bc833f20aa195432d820b23020cec1c0832701121f3405a812d21da0dac3e4937d044a200c52c863f02b90c260fe916310ce21943fe90cb061a0764341415d83fa1b2c3bc855110ce1ff445083091d76085c33185c911ce2a240ae8a8690072a6452d914d152904b604487cd016a082c1c09181064e1de454088030d9602243e6820b0702460419380e50af615e43b1876b0ece29643ea81b7241607d4112823102aa05ac186812d02561fe49f9869a90071b2c1af8779033607f4533916310ce21943fe88a1219606bc0ec830d044a0a042df8eba8f6345f40ec8a628f1f147c6ac477d84020eec3bc833f0caa082c8c0833b070202243e680b5244e2194865877d21da0dac3e4937d044a20945e58ae71c022f3a3bec07b0ca20cfc1dd918106760224a0f87cd0caa1df482287c91cbd1df6100922710ca20c443388a10caa1f349a180b504160e041af9181064e0cec3bc82eb01ea0b0c3be8ae715f22bac91788031d761894284878e8efb080491388651062219c450877905d603d4161877d17be303c91788031d76189c285878fa6a2109a3bec0dd0402489c43290cb01ca03d43b1876b0c7e18943af92431e2607640bd85bf243207d4140878f00ba2f5c5e984eb08ce1df21ddc2eb067e0eec4208a688f170804913886711421d8c3b3853527ea48c21ddc33f0ca2196403d8841077613560d990ed285640ea1ddc33f04160e041af9181064e2104100877905d603d482a867b07aa151c29b865b0ec618fc3b38b33159a489c4318865112a292c1b58b2d06e606045318b3524ea289459b80650d92056c29a83bb0f6221cc92c811b09aa119441f878a94c704fc8a74a4b959a0d7c1b88b4105f2465c907869d1e664fdc59c433f816e500419f90550ca2196c3b1863f0eee2dc452589fb153a2adc365838306fa078c103835f14c602e492691eb01ba219c1f98abf10a213ac22f847122622aea525cb7128020cfc82a865114720f5432893e11496450c5ed4a4b8ca2196c5a28a4aa8032dc432893e116e20baca00433f816e50643288a3914aa50645b882030eee0c9c2a386510cb6489c43388a117b61b2c75d86ed0b0a0cfaa0ccb7114aa0914193940187aa0bb42a382c328012dc69e48a54968b1ddc32882c30c7e0ba49268b7128322d125b8c77705d2493406c8b4510c62094216c8350859292e5b882e914954156a259181288a512c03d935322160e3c00583910112039410587cd1dea0e049e1905507e1135e91386c909ad512e328807b2896442c328897f05da2342a25c97b05da2332a24c33b0705511e46382ed1271511603d8651284e29549a9910b07220e3c1f8810d283e40ea52ac6512471285e52a82eb05da285aa21c767253551061d991e90aa150fe2d585faa3d347a43aa543d8e8618eaa1dc25d1a5d50e62b685730cb93596376858502f9215e29e88450e22215a0bec6cb02b20ddc3b781f90ff21e1c43990e321ee05f46b247ad82b21b2c3d651c983ca132a0dec1bd248142e63b1876b0ece451485c821b043a4722957c2f922890d5e17c8357255e0d62a1bc193052550b60b48469064a4eb491b51c9a85a0c928a1c201244e450c8e453f588be4fd28e4c777239150d60f18380a73b17349ce5433827e0e6471f5431898e127c1f8542f82f6421a3eac76b022603140db80c30fa950b60f5835c8feb1ac43a5478f840214dc365815906ea1dd4286916310ce218c3d487fd114249bc439817521ee438c37787050272008c17b80470b9a01dc3c787f4a857182c31a431f8432087418f54298c2a33420d6c1f922c6219c43287a9219606b40ba485790ae22e2a13c5ab0bf1508e31c901ca84316ac2fb541f8c1618da420c3332301195e32b8840a8370be419054198976219a337c1ff0cdd10b65d4842ca82b) (ReplayFast.packedGroup 6 0x6c60d5820b0702460409d812d174206c40cd835f064e03d409d812d00f60dc419d824505e21fac3f88b9f067a07e43bb8ba5127e25045c7850d228a05648b181ad0cf6219c09c82f727a906c6105838123020c9c4208b9f174a07e40ae8b990eee19340cd807b0ece143458c893f1282458c0d8914510ce1ea4450942d17361b240ad9392835704ec09681ab064e0cb41be8383040e079403d9407171e1d9c18f8321036325049578370835704ec09681ab03622e7c5d28a190eee14dc31f8adf208a2e3c3658b91249a49bc43141b1835601ec0d894068efb1434867924283632e7c52b824514322e943bb864f03f218fc2868b8f127e25045cb916302b2451406c8867237a12ec4128ba9210906ae3be81ab0362081c1c1878b8666295a0d8c07b0ece240c48081b1228a0ccc1c1837d03ca506c1b8477da80e066c03d876714ae0ccc1c1837d063e07941b88321068e0be493c91450032031c58b41b193fe0ba456541ab95ca281c10391d282bb1ddc0ae413b816e04b4765813b036221048c0832705c618fc5ca86270ef904ee0d5812d1d9606c487682e315be21048c0832705da0b8c175863f03f22e3c5cf8b950c4e04ec9ff41b1825a2f1a0d5c0b7035604b47659181064e01ec32f942b05c618fc0d888410f162ebc5df8627089a286c5de478b825a3b2c8c0807b0cbe50ac0d581b110820c9c171863f0c4a1df62268b8f14362e4a26ac615052106c6175865f284e291c2268b27203106ae09682e3173e3b2c8c0832705da0b8c175863f04022f1c4208ba50c4a04ec9ff8b8e82bb080428387b1027e45048be82b110ca076486581aa825b13540ae81b1025a424c54644d58ca206c426a8a8e82bb06c43288a8f036204b40ae84d50faa2a3226ac0b700f6194426a812d03622a342269421074e2a14545939d150d057617584d504160e041af9353036204b432d807b0efa05743c588fd157229945648ab122161ecc3fd8ac08f1713543be807b025a06c4175815d089a4604193863f0f164f244018625150a286c54048038c7e2aa454f8ab30b9a1b2c40147fb944642ea3c5c651284250ac53b878b14d90576105838123020c9c9a9863f158623e45308a73158a442c9e486251536057450d8aa682bb2b1432d8ab506be19543b180890f9a4d0c55687b302ba2af23bec0b7025a06c426a807b23021944a158a8d0d7e0bac193863f14d24f242269421150a239c54944d58362194454781b105da27d2115c519236d06ce029816a836302dc09686510cb618fc0d8822b040e43b48228383064e135460b8c3d17da14f43b7877d089a06cc9e48bdb0d9649bc44e9415212630823bed0ed2086194461e904517da1c2c1b9876f0cb6305c29e87630c7e1df451c8bdb03fe0364365815910ee20f40f08185185e146c44381d2845706c432886590cb601ec3b388910ff608ac9a98bfb12fe305c88588bf02ce507c60583cb18524e041d98c3d0c563fb245fc65115ea2fec03d814d18420e9ca198c0a912308ac22687fb836204b426a422b836204b4328822b186a43d4107887b117a0d7c1b583270efa2fb451c8bdb15ea43340c080b902b206a2115c1b1025a194426a877d0ff646dc066851715ea196c32a84070ca206c403d942b1472305c61e8c0b185e02e411547fb90f60c9c5ed8af5187a30843dfc76f11211df69e4938489ab194461a43bb855e0ab46c1422b8c5637b20d8c12d0ca2195432c807b036250843be820b23020e041af822b21da4114a1581b327921efc2e683bb0f9a0a043e49081278a282c15784d48f7f1dd432d863f17f22f345ff8be117e60dd436586250e1614f45f888b9112a29ec8498bf4877732a452541b380f61944876942b208a082c1c091810caa19640d987cd115a4d8c6b9422b8efa082c1c0835f23020c9c9a9807b0ca206c4a10812d0f7e0eec1b588bf0456173403d8651284218fc0a6941f0ff6369c50d8627180604fc57548bf8ca22fe45e68ae917c2257c0ac8181283e2fc49c080bf17722fd2115c7d50b9a082c1c0836b23020c9c9a987750caa28fc45f822b044a292e9be87c925e522fe4cb9265117d28fe2e6820b07020dac8c0832726a61dd431f861f0e8a286c45fc65b0ec61d9c6248997117e442c625847388e611a49e648038c4e17023fdce53055e384a1ddc7bf0efa082c1c0835f23020c9c9a9807b0ca206c4a10942b06e20eec3fd8803144b18943138c0e91cf173431290230d46286c5e947fb8eea196c5e68bff15d2257c5f9910b11222fd45f887b30ff62fda448c1f9027e1a8c3d648038b9a40623fdc51708da495a1ddc7bf0efa460419381b1025a18fc5fc8bd9077630e23dfc77d00f619440d8942105d604b442087bf11221f541d38b2f16624e7459a47d58a4646da3dfc07b0ca25084175942b165e2d043c5c5cd0c4a406226ac2991e1d0eee3128a1a83631dd409686510caa196c03d87630efa0394105918107020d7c0d890ed208a50ac1dd833b011211343e69343018a072c63c8ef503a6089426a90e30ff622546048c3917d630b427e926a89ab314c6248c471ffe313a1ddc6510cb2210426a41b18efa082c1c0835f23024d4c072812d0ca2195403d878b0676022422687cd016a4e8ca0f9411221606c41b587c926fa089413b83bb17b22bcc6c58beb21c607e435881811002)) (q (ReplayFast.packedGroup 6 0x1ec31f82010eee067c420844f02722b9c57682f915d104e631f864f04260a243bb82010a6e1c9c1bb87630ece05740c081ab04521b2c0bd82cb12c6259460991450a3a47c409c42cb82b2080429b837701be1e1c43192268453193c3b1863f0ece2f345e8895512a651048a28bd50d6211ca0d5cbd312ce25a40d58c1084271ddc1008be517960be45f0419f8eee08045968acd166202fc472418f80d20b8451b817d0c9e0474876872700d20b84096863f0a6e08043bb819f031e0dac50093df02ba084a0c7d0ed05c228041be8327033e1ddc10085370c9e1c9c170863f02ba063c109c8cb119e28bc5148a27051206040d5c15902f1063e1c081e30c9e192c1bb876306b63b045178a27052602c441080df02b213ac0c78a34833f193c87682e105be01ec31f8767033e1e2c1c1837d03ca0d7c1908323145e280451482f3044a037c144818105961f9c1a0419f8c961d8c1b5837d06ae0ccc46390b882fb0474034813b025a01eca038c3521d20dac8c0832721da1c9c16f83770ec618fc3b3853704021ddc57a897d167a25fc4bd897917da05744208289030230845ed86cb02b205e460b86570d6205ec2bd8c2e82f714dc9cb88f282f31b2c1bb80df251a1fa4452887705963aec376870d0e1e08a42c2855e82731ac49fb411d827201a408e817b21d20d7c8c083270c9e0ddc03d87630c7e06ac0bc904512e6305461c897717d62f6429e876f228a0a2438586cb117221d440588a1068a50540c28c1f0f1e30b20bcc44f06e230e419e835f064e193c31f876f17f22bcc4b98c1512ea25c44bb8bd903f214f406f91450d96056433d81790f5a1bb4452889d113e4a340be8895033e18a439a41798f7e307c4b98977228a19ec0ac864f182a037c29e81f912e225d43b7863f0d3a1a840be87a5113a05dc75d83db1e621d54613883908d21ff40bc8cf683570b7c4208b3a82f70b8451b4139823a04ec61a411d82721ddc1008069027604b431f817b0c96193c32681ab230243a4193835f023a0dc4109844f05e22f7c5ff8c1b05f31b2c0ac9389237615441ed91e885e319343258777040214dc1bb807b0ec618fc3af82f905e20cfc4a989570d961c2c8c8855085e31ddc29b895505e2256219fc7770a6e15fc3c7831f22c6218c4328895067e2fa44258bd6867f1ddc29b870923e621cc31586cb179d0c7e28484f3180d0be63bb853717a62f9c178c6cb24de2fba109c12d027601a409c817b0c96193c32681ab023a0b7c4208b41108243a41af8201165a1c2c0d8d04916610476096813b02f6192c327864d035643a41af9181064e0b7c03d87630c7e41140d88af9067a1ddc100853706ee1d7c5778aed15ce241c48489051216037c36581590afe19ec178916310ce218c3fe88a110e61e1c8718dcf1d761bb4383811d0452161410942f189da13cc578819708da139a0d8d04510822b320d5c2e100f61d8c31f81ab03620c9c52b8333147a1ddc100853705c20ddc5008a29144e28bc46688d10e161b2c0ac940f01be15fc43b8a3103c21e3c0c28a3483630e0c1be820706e106ae1709045140105ee16f8377280e2bd48228b3d108230f43bb82010a6e18fc5f68bdb0e161b2c439886322c61424605413983361ddc03482df06ee04ec096807b0ec606ac105918107020c9c1b8815d0272192c32781b106760be42bc817b184a306c5ef80df02b2063c619819708da13ac863863b024a22b20c7c4f50306421a0bdc7630eee066c1b882f106be0804286916310ce218c43287a90ffa20d48658895063e0cfc0bd9349031e490c36280b526bd0cfe100876307e60d74179833f1b9e2f421f9c76b0526029407081f5022605545d1433f85e620846e78bd709d60fcc4c2431f8a1a1ddc06e82b523e50be63b1864f05e2192c17c914485e30ddc10d821d12a62624178896285f30ddc00c801b131625544b2829306020bc6286815901be50bc1ae41b18c9a0c9c3bb82010ec61d9c19989231682248459a850d228a458c17c8867285a21444508b370cc24fd492041398336082c1c08371067a0d7c8c083270eee080429b83770c7e25f44bc8c3d167a14344209163035a2f6c433886302721b2c0ac87fd114221cc37690e321ee1c1438386a1195d06ae0cd82e1027604b403d8767280e06c419393df06fa0c7c52b88d106e206ac8a241b18c9e1ddc100853705c201ec31f8a3d14ae23344688a2f1196233c286914501be458c33d886710c622844049245145206ac51386cb1aca3aea0d5c76706660be41c181e5064101a60968b9f035643b40968adf035604ec09681b100d20cb45c7406985e204b409d81ab036210b407a9181067609145c78069067d10b6326864f0c961ddc03d863f14ae091450c893f12822e5c5c7924d0afe03640ac882510ce218c8de84bb08590bc6096813b174106c63bb8201036243a41af836b172206048d88b9483631ddc03d87630c7e1d9c5d0864b0c9e19340d8832707060df450c8b9703c607941af80b923d60c8406e83f327d213ac5ce41b18c9e1ddc03d876702ba295c199837d063e0dac50c8941172e2e645c8914501b20dcc0c09275231e2e6a0d5c12d173e04b409d81ab03622e84105838106be4604193807b05e22e94100864d0c96082c1c0835f0ec624fc4a08adf0afe1e3c5ca87e317390bc65d2875f1731) (q (ReplayFast.packedGroup 6 0x75255dc67315752ab62ca8aac92eb187c4ba47558db24c72324c6490ea92ea630a92ac8a431c5c2904ba38b764eb25d0c61326852e761b6920497370f6c60c483385de20ca5cbc597258d10b644f842c8cdb19b43f64b939dce09247444a4b886a3392338c67114952e3e1268eda96e33f5c6fa84151fed2d16003800f01212cfe2d5859b0bf52c9e3098406802300240088090962f1b3462b4b119d0a3e141268ee295f3165c31b4af78b3e4a2a576c4ff0a1631fa573c0af09c20662572c59500664b32564cdc9049a367a561cac31c6e123c7164ac3892612447b04a1994322b0a55ac0e5022519ae2da823c8b971de42e5866a94ab2ad452a455fa6be11a42af4ac58b120f6c024843a82bb07f409f815c9433286473782a91b292b0e7948df905423b1a32ec5b3086a1972550c201154117462e985d119012b0604f92a4957f375474e82a11e29054e0a9930c957b36641258da09577167ca0f4ab999fa09346854ab79b3209646c24ab5967e34cc68a4ab18b263e52556c58d0b0e3b3a554c5890b1e16547f04aa79f2a125471a47d7849a1f5a54fc02722a92a7688c85930b2a3d8250dc24b14352a6e34086a895333c1c1518f86952b3e2424a8e2e9527352c1318d1895133a049dd8e7e94ef001c9774a738cfe1aa2533cd4d14cb34641518d3694c3351c771824b1d09296e7b28f5907b2351a52ccf651a8e0f6c7c24a559a8e3e1412c8ee2949716ac51fc5970bf5028e05180ce9473351c74282651f0928ce6ab8e9504963bba514c5d30ba231f250dc04708752866151903e9417163c2c18ec493ff0b3c0bd477f9c1e05c474a443b804a1dfa068c43b01a125f602480471ded25ee018849522a925e602480471dbd1fae6c783d91b211a6634c87ea92eb163487049739ebe3dac1ec8d4c92c73d947ac83d71f0925064b1894092e33a2478482a31f2125a678182a31cfd259e74082a31e09258e8138f0b053e3a2a4a9c6150cb925067808f51054639f2336c7790cd924261448daa920b13d463541578ef2055a480c009002e033a0abc62702ad23f63f685cd0cd923ce6e28e8505423c1a473c11925d523967c18f591ee232d47bd42738f9e09cc33448cf9e86232e7c286e91f1122fe3bc8156908f04fc42346679116199a45ccea5286e3b02458cfc70dd23f0a44fc391071e0fc244ec133096522461ca800b071e006c443c149095d22068ff85308d430644350446d88da14ca330c77727061982439c20310e521d66f5922d1162108c20f8fd090e702ec6284851809e08b21dec76f222904e609c83bc9097146c892483983ca0e02412c4f710ad2036142831505011d7e29187970ebe4512405c203244d1cbe44a872e90071dac33d916704851fee776916289af1ddc26b47f5a5ba118a3f5c13308f91fa601a808c8f7f1efc4fa47e7a5220f3a3dfca27140228c43df8a3c8fc711fc25947b5825212b23d8d0eb26aa12ba3c7c009002e03223c5c4e303311d7e3b187f48eaf3e9c7d783d71f491d4628687568e6b1674319470f8ed604ac91d470d83264f62383c033005e38fa376c62320411b162d983d28d4313ac274846f0a6519ee02e813a8c533c9c1628ef88af7185414b455f97fa114a2a8c599284112ee2cd9420835b1de40d644738b660f2a234c1e527410ece2b083b2885b3fac2d983f087e707f49d243b38ac619721abc5150a0231d209dc7630ed604ea1a4c61308150d1605180a103e90d0692380cc867f1dac16782d11b450c8e87680cc86171dac26a883711010bc6097834905f90b7e02d83ce83bb1b241d981dd097905f657b8d2a82f718541494179815a07d209dd11b048504b6327845480d304ec034812d14f20b8c547413b825a192c339830a823b184c863406980d243b40bc813b00d2063c08e413b827605e60bc817d016d04ee0968069023a08341c0836b09aa01ec0bc941f027643340a6821280d305e40bd82df02762cf40968069208a135403d81792856397a034c0b7023a210403d8179285604b4034844d28420c2c2b5861505e10be625784b70d1a1af2178c8ad021a0a04165d217048508a6121827e8427393c14e8e2283570cb43df419f8ede14248b1418f841a22f20bdc13b025a2e840bcc0b7023a1144034411d823a05e417089f482eb14349228175101a0ad43da8d6082f304b408e8a7882eb0d9c9228139a08249aa08ec139023a02da0b3c00d079d04e609c80b682bb141c5504139a1da04ec096807b00d2501c3ea814d08960e9c09c82e115be2e645c99433172904e65008a2d146250cc515411d80d221ec193813b025a01ec31f811d05c21e2ca03864f089628f44668a2f11a2289c3b7853d01be4514365813914621efca0a8a01113a41149378a28827328ac3278a2f0c9a18fc3b381671e6228ca08ec06910f60c9c09d812d0c7e1e2c5d0864f023a41145c88a19174a2e3c5cb844b0ede1b2c29e8b9324de486a08ec12d027601a443d8ba10f160c9c03d864d0c9e1d9c50c8ba5127e25045c78b9715be45143df8b990896059c5c9866f173501a631f806906ee0b7c08e872721da05f4327818f230243a4193835f06d604e45798c1512ea25c459d8beb03f214f406f8841051206045ec8159251a1e1c40687a5068a05d43a8813f02f104e608e818f21d20dac8c0832702fa193c876806905be) (ReplayFast.packedGroup 6 0x270c4db89c1138a26ec2e786a30d763052798c21b14313ca62cb8f270c6538e67d28fab091638e2793c56b0ac617e278ac56f0ace17e2789c5770ad218ca787c5750ace18ca785c56b0ac617da16ec21b05b93c162f883370dfd3c068a286789df7393c7ed848b2015069e0d38d79034a36f2639cb0118e614346364099842a02643bd4ef98cee18e223cc53f0a8a11e277bc03b25953bd63b58d590cf1100e3b984029de311541fb84568f7b035c3de4eef86d63b02776c1e507051abe35b86af0afd3b9e32c876c9db707f487741958b5e0f2a0c8c195032136e601a8db89d9715cc3614ebb83ce0e0a459c8b311425052759c1970e460d62740c5a1074d389e1c9859d1c4d39ee01f83ae8323064400e4e53800a4db2202c4670eaa489426487610dba07ac31e857f080a13aa71bc1ed09d530ae0cb8c2a8e371c6c38f857e9c4f183c2bf4e138ad618da6fbc7cb254d378e24e91289b73029c00e4c3b8252007217ac68705e912f63f68c3b097936762ce92bf2201359e36b876c9a531b1c3b3830d044a0b6a642c0b12611320622480e520fa1606030858097ef178c2ed857e945f367415682991b71256e00392ec8f7f002400b80ca893340b412143f7841e194443d8d671902384c8b2844b088a11441fb8333067247844ad8499208a4d1c1e787bf145e155251ac5750ace18ea517c5252296170c6f647bf9952425c9b282d68933194470991b709da256c43d83f706720ccc8b284451a6643d4228861f06be0c9c05b84990f7e28045168a2f13ea28f428b81f90ede28d41fa91af1d720ab47b8449990f60fdc19c80b70ca243d47099165089611148f091b7190a13b44ad861f1ace32041af8499150a2ffc5f88ae91bda07fc3b780bb0a2e46bc5fb4c85879e16042b08c84893321ec1fb83390ca2384c22880cd23c2112c24c808d0072348c05e80b915d5348e6ed8de307ae37da24cce1322ca256c29f887b21ea112c1fb91b706e20ce4199849912bb4c442cf85c2893345949a3865105b2170c0f8859f093218ec264895c966f02f405f8a0092bb15cc37190a692b7384c8b28557a37243d20b6c55702da3aca1fbce1322ca43d410783f70e92155234fca0900e229a2337ca8500de28aa2c0c5bb079d0fde3288e13088a21ec87a84510896359c64083270a7e389c19a9203012619bc18b876d07ee2cda2abcd291a420f5c69143f7a2ca1944306863b0b3e16042228d3308a2112c05b8e37150a2ffc5f8895d14562fcc4ad8b8f0d3e0ba40378d4b1a8634646a2855700660e841fb91929c6f11442e98d6b1c6301d403989f4966f112c59791650c1a18ec2cf8445268e0f3c22880930b8519be328809320fa0b5c52a80e91c222cbc3b686e114d202dc5048b330cde2cda713ce1322ca19449a3844510f643d4228844b041e14fc6d18e2720fa0b5c16f93110b3e024c52a80930b862cba588cefb1621389e1208d9b01da07d416c834d26c9388e1ca846b22b1384e87a8677236e1144a0e4e11869e47e267bc65120fa33dc16b4e018ad6158c2fe4df38d260bfa6f6cbff1b3e2fd26f5cacf00de29726e8c98b1b3e25aa6e7d3eb20f9369e16b82d901da09026d1c00d01d2090483e4d9f8d4602da6c5c12519fa102a6c1c6950d221db26b9c48f092a38426b3c87b0ca2083c29f8d151ace1bdc2cc9283117a1af26b3c53f0ca2345487a887b22ca1d142ce91010de61db46b2c60d0c75320687a8451236e4e3c6fd8c81055a3b226acc59f075534ce986812519fb03a416c44998932452a65acdef1bfe378465a8df299ef03a414a4caf8b620902640ccaf22ca114467b85991d1a3e548db8c810a4a033481c4cf7995e459443d8651041e14fc7c486f71a2a1af445e86c0954729045a7806f154532be22590f510f6194429f8677088a114465782d705b201640f681f101d24c3467b8f890e8a33f468a86bd280a4b141204d158d161a243b64cfd841e14fc19a83170d7a1a2c8ae4caf8cee114422290f5024a32bc67bc59d0b3e3e4c7bc8f6119ee2fc420884151f1e4e3c6e64cf787ba0f5c6a790b51ed932be87a820f262e1552642d31705ad320687a887b22ca3e2437b932098ff05140a3915883bf037c0ef4c7d8b2e17da63cc6d30da215fa635c35f21e92f6e3708bda98a71b5437c4c4d8bbe3132628c6b50df1313e3bc924c989b17a48644c4b86de43a2624c6ad0df1311e260805f07a130ce36a84cc9727351c7c283dd1eb12e3e3518bfe84af2e3c5c9826304ae395a5bdcb7b16a530be2db876c985346b42fb4c13982617fa613c59f075911ce46082db0cb611ca60dc5c31255133e267801d22b2015416d4c198b9a2cf260bc24704b63bc216ec21905b91e4e25b8793095d3056801901f09a64042609c27d0b6217da54aca951eb12fbe2b682de95872b0c7ad8f8f092a38c25f6c56125852e3e7a28b8f1cf52fae02b808e96f72dec2e68b7897d33d6c7be848b1c612f960fd8367017246ba5efc7630cf12f563b18bd50cf123f63ba88fc97b705a48f2908917464ed25ecc7610df12f5e2f185db21912f562ee85e7219101e603c8cf097a3165c2b5860d21ca17e25e5c0490cc6160c13585a5178f0f6c9694bbf83ce41f20d3c1a3034e38aa5decf8b1ece0f5c7ad4bb99b920a847844baf9eba372420a8f7486870b8c1a141d589de)))) (q (q (ReplayFast.packedGroup 6 0xdf40f3836b052a45ca48bc579003600642ba8e3727920c047608295122e45cc3a48c0c9c6f00642ba8393072a41341c0836b0e820a549578e3722e5413632881e703d22efc83e876d062e15f2817c391072a05640ad89db932e48dc4ed4f81a46e263a4f7c19b11a249bc00c800b07ee032444fc5670aea18dc28c83930172227c4f189cf281a270244fc0b91bf2189c4b041d191a2227c87681d093db27bc4f4877913d927be3ba877713cd07464f78207249237fc0e84f7f8ace00642ba8369038a0a5431a8a18942f18ec48b49efa316495c2bc8013003215d42b789ef0ca2411414a872519ee0b64120831722e127be92b85670aea18d47c089ef142e3dfc31389c49f03495c7c0838f072640bc174923d0d9a2702817d2571f02159c2ba863505de18947bf4f8fa09a30c27bfc38f07260e547bb8f7f1f1a40bc7af4f818ace15d431a8393072a24e449e8933288e18947bb8f7f09a63e326ffc5790ace0e3c1ca86bd095932d610188be89f30e3c1c9839509f13056103836f06fd13e643a8f15182907467c09257040e15e400980190aea15bc87681d10ca241141c182950e4a33dc6cd82d9048207b40f992ac83a343b47c09257040e004c2b781d10482431427c41d18032491c2b3857521da18d47c78f8124ae15e436181d106d20a5465a8dff038a41020e8c0190016032c0e84f8fa3161a748768f81003615d41c7800b1ba20cd4822814f0afa33dc6ff8ac312d53e0692b820721da492427c4cb593860bb44bf49c3871e0e4c1ca8ac31ef23e3c7c084d313a5245e8b2827719ed13e62bc85670d7600642ba838f00160e4c1ca80cb0c76491443a89bb138a270c27c86a3204232d415a8f8e913f006400580c9113d24364869237122d37fe1749446977f00642ba87630e320a5416c489f9bfe227c2b38575146a4a3431b80130ade4a84957836b1d820df41c092fd177d4abe00d8013003215d42b78cf7052a0664120917303ce07cc0f88383255b0c5c8ae52a1803215d438c873f052a4a841c0528d87260e5498a52798c8a22fa44fd26f071e0e4c93c928d279249bc2bc801b0ace00642ba86370c760c04760829519ee45cc0f3838304ee09d444f8ef0a54b2584485897712de02dc05e80dca543079c8b9528d90ea27048b285f31de149fe1fa896ea4f3197c2b385750c6e37fa760c36b286a3b026ffc38f072635c643a89609237246c289850d13a9246e48a8505123503e66ff8d7101f23e3a93ac51b24ad49be32d8391072603c421e526b8daa4fb2803d0071fae122480b525f871e0e548038fd70916392a92bc18d23b9493628784f713c949161c7839310ea26da921c0f120d948f600c800b019548ee19a86d706420794862522d8ac215b42ed8f00a45317bc6295227a3220e02912c73d0ed922064408532a43716748dc520f84164312905c42f261948166c1847ca3f3288c1a890faa3e70cec8c051f18e7e2fb276dc1810a160d8405f8eda9e5b07f427a8f2c961713c42858503161547ae8d185309cb314340fe919a982f16dc36a928e84d3305c1348e58a3d3137439251e78e7e4d1a6d0cda121c7091c8714da19b42097c6c251d38a12140c5be51cd8c1618343b651cb8a0a2db28dec3452451433e8678380a373442c2bf861105b146c6307840d0b3a389c358863aa19b43345474b79970a2de453a884715b546be39b873d096d30de61b8e0ea34f182c3089178a32f3a741568dd4a2fb476c1a4917ca327158c95a51919c221db28c7c133211145f609282d6a2cf3a9c75f848b1c1d453e235914d82c64182755c68d08f92ab605480ab0c392aa65548aad1d5a160c75551438d5a1acc2bf514183ce0b62898cec50dd23b22894d0a12401446636a86e1067537ee7278495203937c66f884891bf50e6e1cd85a723953bfe2db86d507a539869d4806884a73bfc129825f1cc13bfe76782471dfd445626d84b2a20b1a8429850f780f650aa877c4a92761308e3088c22a1c7094c6cc43c787220f1c93f50cf83ce0b6a85dd0a1019542e607380e10815427634082f69d2f00b42c385a72651396660b8e5904a63a5a60bc25f182d308e9b2829101520b6a3c0c59518450e7e018841f09221e041cf50878e861cd2842c6d50dfd41fe07282daa0c31b5426545cb8c4e142c2e550558c221f2274fc6af18a522ae1af88ab05563a7a455c8ab1d160adc6e54a7d8dc229f234cc4db0d3141067ca8dcd05523c3281fc42f0b0140e664282c9081140b605584330811409e2b685650bed408e978842f0756000c00292a1079d407e1f48116a02308bc16d500b83020d940d750038a0246ba765c5631d953ffe88286bc9fef0b149b44feb8ada15942fe4fd180f2345251dc5431475216e261816a907712040a68ac289b3159431941d787ea1c440c2884509b2216c0eb883b0855103625b840d096530ee2d083ae8f7313141e94103806e30ea07ec0fd03ae040a1bac37502b21ee261bcec309263b2226cd163186e13627e1c41320c13df617080d701fd2f5639f8bd49eeb082c1b583809edb03949be82d903ea19648f64179851e02a40bc48a985de089c06b86471152469c0804c4f866a1b5c37f49818ef226046274f61816e0cbc59848ef9806367c60748ed91de23b400e42f582420bd27a2c5770ad218ea060d1cd018130562b38579125e) (ReplayFast.packedGroup 6 0xc1c81a8f989237274c94691dd24ae275c0f185551235270e12d8f58935f07dc009800b0119269e8ba8976933f15e42b384810d8614ba4cec99712d5266e78789279ff2249c7e6841b1bb51df65b8877d1f9a10646ed4997829e14ba4b2c393072a3e7c7ce84d31f35054600d838f00160e54240912122ce05440e48ec292bf006c00592c0924f104c493493d8ace15d496c903a8efb104420f8de885cb1dcc3be41f783ee0b944af4927884237a22e0c35f06f90b961c8838f0b860b942b38575277a0abc2e09424922f0abca1248ff89661d1c25748f98dae3c12471c4f32699238620a8dc4911702e46e2488581f6090a172c1f7071e0e4452d895e83ef0e3c1c883d507e207dc17288851a8e222c742838f1eb2009c12280130ade09841258f431dc6238497e8f389117113c33b88d311163e1a470c3951ef61a1c1c78f590ade3c5486086e51f1212248aa488583ee091407d91570ddf364c123943a85cb07dc377888505ca03ec4a2488583ee351c03786ef0036004c00c800b11d91bbe0fb8391071e0fc42b3857505d2222c7c385c18cee18da0fbc391071e0fc449185f311f207dc377889f05da03ec1c8838f07e2248c2f988f903ee1bbc44f85f50b7e238c47f843f089a21ec470888511aa0c9c32285c091ff0b8c4a748e387220e3c1f8892311f207dc31386ee913f159c2ba888b0c6e3e1a377c5f3137a10fc22688d30dde3c3c4e280fb128a0b9c8fb46ef91a6006400591751222032444f91b683ef07dc4b046658c8e1914290c94524de26d20fbc391071e0fc449185f5016e23e41c981f7114a21ac90a87ed0f9e4f9c0fe84f111c623fc29088f683ef07dc36386c927da25b20fbc8f90ef20e441c783f10b7e1bbc19386650fda07dc1c1488b871e0e4c334cf5908263dc2332c8f910d2222c3138391071e0fc42df88f90ef219a433286470c8a245c4938443126703ec4a3492781f6232248bc2ed11f30e441c783f1124617cc4bf488f81f62542442c6c70d924fb446c48518ec21bf2419c5a910a1208e2ba86368a5f0e3c1ca851ba2a63f74728848b201909a64cd923713bd095e134825689f313c407b42ef839212ca0e8c451019103ee07d81d105de460427c80e5110a208c16d44f98036002c0a48833110a0e541c98c2b0026039416d856f0482483c2bc85670d7a14bc28d85670aea113c226863509f114be072888505b6002c8ad851a89f30e3c1ca84b3021a14bc27c4885872a0e4c4198c2b0026159c1c7800b0ca250aca0887cd110a024422685311ae122161058381110a0cfc3b3801b00264f249f6816a910b5044328856728562862419c20b06e20e02177c1d101f6039400c857500160e4c1ca90e9177e0dac14a82ef106613ac9e18a18906743a41b580190aea0a548bc876b01ca46348c0820b003615bc0cc81f51b36208e13a851ba8221f32177d0e906d600642ba8295220e159c31b426f8a324a320e8c0fb040a03942bc8567003215d41c7839521da074492b924704de15f48229249052a1af4883917900d2410c7bf82ee84df074492b90ed0af2159c00c8575071e0e5490786bd04de0da414a910722f23dfc03482ef896a37444e1426f840a0e020e8c1d101ca00642ba924704de45e4822829484df08143b3876b0ec646048218315037645720e8c0e5003215bc9239181208632a40e587cc81f749bc0e888d101f609bc419890b12ca25fc442892305de146c447897f12ca1914411898b0a4e116228dc0d909da21ac41e854f21b625dc28d927f12c12216468897f24de081c2bc85670aea43b4924898b0d7a18d417686251f2a4e546e84833860a242c2b38575040e43b4822838319ee285c2be426f81f609bc47447ab862e09023c8c207249109be468926f07220e54485896512aa081c91b93c912da248c174826f218a02da137c06f02b603640ff832f02ee1eac3cd810081f7074441988d124de22141fb80fb12ee066c00c800b018e13b44b280b903f6159c2ba838f072609bc1748dc31b7e46d44e2863b0826372a137c393072a24f41b391f510ca432c8058791124e30ac49940fb910a0fdc46880b90336006400580c703f613b493793c904de03ec48b89d111e226b41b3877300e21df40ed87fa81f7273407d899684df159c2ba85f304dd03ee47c902f01b2004c1c7800b072202344d880711a0a03ec68383d70f32342c3d485f102ee0cb44f4491783f6245c1b380d9017213b41c983950ee647d43fd88652196402c3c88a3522ca17cc49a807111d723dc61588ea926b0e4c1ca899d185626ba48bd3c907ee159c2ba899b13d623fc31d865122ca49b42df89f10eee0cb499e488591a2066c00c800b018e159c2ba8635017225fc1768dcb0c4a262a419c19b03a2234400c800b13de031c48b80b9209a449c41989e711f224d4176806f1a0120ce468819b13de006400580c71c6e4134893926f0336245c82680b903f613b4009856f247a0cd478a89ed22c6219443490cb0f36222c6b088331d824bf452a8922906707ec49389a7133e20cc442523d8af2006c00980190aea15bc18082411d82463414a81e7143245c63a48380a09b066c48b85790036159c00c857527920c047608295157b18dc50c4ab7956e099455e4e378336006400580c7003215d41be836b0e92303614a8a18922f00642ba89170706)) (q (ReplayFast.packedGroup 6 0xe5489b8121095d198618388e90d0e0c1c29489a702b60e3c1ca87770402198492c869d1c511a1e1938c1484d30e441ca86c904d10c1e183898a8c67080c4c04307860e00642ba80fb0526159c005863b019e2862304c32f016d067e100819e860f182400c857501f60a4c2bc85670d7a0e3c1ca84b3095a0c1c0e48abe8c130d8c1b38959208a242a302c391072a1b2436589da8bab1e047ed45c5871e0e4c4cd45a9a822249a2bec393072a23aa297c391072a264491b89c88a4301940fb42698d9609a2243c391072a1b24365890c8803159c00c857501f60a4c31d822c87bf276491b899487731cbc43243078af2159c0e38529060d0ede229845d01ce10f21c2c0d901ae14821bfc4450c650c1e35e913685e70c9c1bf422d9cbe2a64742404f80021b9417985790ace013c11686bd003215d43a18747173a0a54159ce5f1281096e12d8db1055a3c1a12dc29905423712127c2630f0107be0f7876c845b013c00086e5024315e42b3838f07261af43a19411124e2582027c001009e08b437285790ace04846ff86ba845b006c005814904b60e3c1ca822c8243096c1c7839522ea0484116c4af12d50486193869d07220e5409b897711d21ddc10087ad257a255491b896c809f013c00086e50af2159c09082b3071e0e4c7e68fd7072a3f5426989c307223f24009856f26b2246c42484af0f121fdc11682f51de60c144424121803215d41c78393072a093c75c8ebf1d861044090868709a64484232884910861fdc41782f708020cf414a8e6e849f000437285790ace093c159c4810d81093e1c7839512d612bc1838385049e0aac15989d2870b00641c7800b07264b2c3be8960860f00043728579060e3f048809015055e3e0a183c2ab1f050ace7bd80330b2a0f7a127c0330b2a0e4c1ca8fbf0afa3eea027c38f060d000612780010566013a183ce951f4a165401986048567096c1c78395016e25ac93584af0d6a25b409b898b112223a492b909312de238c4bb425b8036002c240814f02a30e3c1ca85d524be121c2488fd4809f000400d838f00160e54256899c8003085c0fb8019070a0e3c2b7839107260e540a8825b056600047538eb91d7e3ac476481210b222dc424486a7060a224c6548e5b0b5221c42e286091cdd00060a8839500020adc156802b060e165402784810a5e4ec47df84891f8d013e12d81f700260e3c0058391009e0f54048827b12c5013e1ca82b3009d0c1e1c78f5880030e540a882b304b6085c0fb80190aea0e141c7856f07220e4c18380011f923f347ea8fdd0242164c35388930fe20bd417b8305067a32a414a8ef31e3216a445a400184b607dc1c883950b2a00cc000824504f60edc4ef87c51fce4444804430780360e3c0058395090214bc0a581c71be2376a000c3950566096c10b81f7003215d41c2838f0ade0e441c983071f923f347ea8fdd02421a9c44988990fe20bd417b8305067a32a414a8ef300023c62183c395056627bc027c3a1102a207c3f8804e85671a1c340900c809f096c10b81f7003215d41c2856f07220e4c1ca91551ff640347f7812105ea0bdc182833d19520a5477e8f2b0003013c04f800084b7093c1c783951d2a3e947d58fb30b2a00cc34384890d4e455444c87cb066209144f74151849e0544159830704b63e8a183ce9505563d0a159c151072a0e3c1278e39016e25ac35a838f049e3e9474a839105661d5c7d790a30f010ace0fb801300160acc12283ef01210ace05b926b12da093c1ca8fab0d0e048474a838f1f4a16541c88fa70ace00642ba8385076e1e0449187c3077217c42e286350443397c7a141518036002c0a883070fe6201c402415183ee0e3c0a882210b1216547ec827b0dee24ea0a8c1510565201e1c78031005e3a9a402c7f3071e0e441ca88050e8e02dc4cf86f702a2201c7f38fd51ef6402412f929e900f159c2ba838f100e0abc15689df0c763f6a4efc019071e002c1c889df074227c40658d2293bf07dc2b78815103e1fc43e582f506620c146548b10900f07dc1c7856f07223d647b28f85253e103c588881519521fc418282f482a3085c1ca8ebf0d0e0542402c80505673a1474e85670aea0acca1e8ec6900b159c2ba880505560ae4a1e8f86900b159c2ba8f4b055e50f47e247f3872239041c78e3f1c1e02dc37b8e4d253e097c7174605871e0e4c1ca8fa51f563ea47d6903707bd17561c78393072a38fc2578e451c92392c2698483123515f67e083df88220f7c9ac43078952053a0a8c15107223ac41c98eb9071e3a9c2bc85670aea0e1412d87471c1e1af437b8ec513be161c2d2840f102a205c438905d0c0a17549978ec684b712a44af424f860e15f43f9825b049e396a3f9ce8504923b8a2bec307048a2efa198c595076d0c1e19887f303ee0e441ca8e851ef63d942ca929f076e3e143e187f105ea0c141838ee304f215f2198c0190aea0e5440380fb06620a4c40287f105ea3afc14c8f24900f0c1418380fb003215d481882931cb60a6476b47f380260e3c2b787f3060a0c1c4428ef28fe70e3c4e183951faa0bd43f988070661270e1c789c31d4d2efe07d915696e3164434082f50fee226496b4a178e0202da4f8c1f7071e0e440868d2293df07dc00583d5002602424f4c6c10a5d277e75883d71d89274e1c98f70845b013c2d4822d060a) (q (ReplayFast.packedGroup 6 0x13c2bc801b0ace002c360899681930774027814b01ee052c06481dd01e602dc02785790ace0e3c1c9839502a21aec0e8852b0a6630ac4d486a303ae3fd47e9913b0916071c72341518192077402785790036159c1c78393072a1b040e881511f963f4c2468e3d2052257c6ec81851f6905460ee80c90ace15e402786c102a207420c2c38f07260ac47ab415187260e540c28ff5092a390c0a88de708423fcc3a48f6f05623ee20c2c38f072612242458e4702a237bc0c287491ef20ac47de41d1871e0e4c1ca8fcf1fe212248004151838e50420a5c151089611444d740c982a2006400581d5019209bc93a81d1029503260ea8151088a077405b804f0af2159c1c780c90d7607843518a350c0d052e2b385750c76052a0f0c9e507ea2742064c0f302a207541c783910192149c134814b03c20fd448c80bf089619dc691893484d3149c0a88019001607420f0c151088a149c489838f0722052c05f844b0cee348c4d6414b871e0e4c49340c98032002c0a8845107c203240a541d583ba013c0f080f789da075494680f683c303cc1c9839503c230ac4ac41e182a203cc13481e111e20fd42be41e1816e054413482e70eee152443388a103ba07841b683f508c214ba1b6c201016e1ddc0ee8391072a265491b89d9270e03ec193894d23020c1c46d42e793c20fd44e64269889211044d741e1816e1484917415182a225fa0a5c38f07261df207bc0f70a1e052c48f415182a2227a0b9cf8d1f863dca0a8c1dd01e602dc02785790ace0e3c1c9839502e61b24365836d18560f7c0f0924d0d763c3c13486a30c460b9c8028fe302a214aa0f0c0f303c10db61c88395134648dc4c6417381e607840b942f38ec21d3a0f0c2e305da03ec4648f751285075628184f713c105ce0f080b70eea077402785790ace0e4c1ca86bb1e1e0754615924d0a560b9c4f5854910ce22840b986631ba21baa0b9c38f072a05ca173c6a30dd907562bc8567009e1aec05b877503ba03cc1c78393134a26a428486a30c4640147f1902103aa14ac38182f283c307842e281dd01e602dc00c800b21ea21ec1af832705ce26a482280ce85cf188c4598a7a83c303cc0f080fb05c6250a0f0d0f50ace15d41c7839306da18dc2d441dd809e07744eb80f3134202dc07d894906d643a446b830721ea27520eec7270801075e1c98a35200907562848413077248520c2ce0322763f4c20d8de082a3159c2ba83f5082614bc1bf901c829713b492b924c82430dcc3ba81d481ef03dc28a851113ad03de4e28513136d03ce200801b009e0e54079904b0016052c07b85790ace27a207bc04f12d503ce1b980b702a225bc29c871101e603dc0eb8121030a1c4429c8373016e013c1c88395136e234c27d81fb070a26bc22589c1073220440f088bb02aa13244dc41d78036004c00c800b07220e54228844d138226ac3ba866507321734429883d03ba26e491b898f11da1b2c995937a824303cc0a89175122103de079896f0e2214e40a88373016e0e441ca80f7136a49bc222843f128a27044d588d30c8e0b9c3ba85cd03ae41aa07bc447136903ce0908019067a006c243819b033225bc27f81850a72054429f83730026111422883f7041e03cc0fa81550a7a211407b885f11921edc1b092688a7b23544a381fb01760b843de448792de013c24384f712d5121e4b787110a7205441b980b701f643b4243890301ee244c2238445087e231448e890f0eea0b9c2e6864720d50e663ba8391072a199443b81d78d921b2c7c089b883ab191442b4151816e05444f089bb0eee3b6c48c8c4b11b60c1c07d894c82a302dc0ea877702a2312c4b08edb121505460ea80b7009e1ddc0eb8399009e006c00590430a5a052c0a8439986be0dbc95288d0860f080c40580bd10d21e6c7be41d7936e3b6c876891483ab075402789d501f6253c00c833d0aea0a5c4de84f7071e002c07b89cd0892110446e89b10732032c05e890883ab27b41b980b7009e0e441ca81d7024226dc4de89c10cca26ec46981d50a6e13bc388854f0c0a26e20ebc33d060e198429e90ed01f627b4343864503ae278476d89188d0f279c4f184f912a10f7e1c883950d921b2c1ef453d8a7a27b41b980b7009e0e441ca89b7137a270433289bb03aa13bc38889b90f9e181691b886326ce263a0ebc60509e2075a302c373016e013c302882513a919864f68373016e013c4e389cd139e272c29b81d509de1c4429785490d9621ac43b864712650c1e2b380190aea49bc14b81f7021a2af2179c393072a13ac98384e282e7403c7ef8489204104863c481f6809f02dc474830707220e54090872f12ee07dc264804f00ca05540f2921902e61d1c179404f83ee01941c88395024248dc39789770eee0c1c330801b071e002c25784ad206a013c0a489650d0e23dc9eb8994824307dc3ab812113721e262b380190aea0e3c1c98637269e249a3abc72f12ee0484183866113b207dc03285750ade159c2bc887d0402004c00593e7245e218c4348993106a1e6c3ab89af012211240868109207627244dc8673130e40444a5475780ca113c22088d9139226e405e88b68e5f0c1c291801b071e002c1ca9175110d1a9e32786788a9b01a433c417384020e3c1ca81f7226e12b4032813709da05cc8bd854c8cc3147494641218cc2002c00d8149071e) (ReplayFast.packedGroup 6 0x18da162c04700924d7210ac2c50a8a150410a840719c50b162a28541042a101c20b8411058a1da433b8423223a33623b4c2c5082210643b5867919e214fc2a28769193211546538cc1021a323c13580f526de197c2c48025053232ec904846119a601245e347698a7e151499c8454858b1da422782c48ed3104420b876b19b20fa433c42c58822106432f867710160b141f5882319310b166788c9d058a209c651826b19110b16678936f07aa0b146468ca30b12175c3b2cdf710fd0b1667883d50ed607cc3b4876526ba08942de82db07c648246478ca71976162416290628ecb1dac3b28769076216f43ec87cb191e322401e93750532322a3e5ccf126de20742eb887f0f9620949538ca6904b00f49ba83fa9017106464e841110160fac411c0351982329c9ba82991975202e208880b102333741f18cd6901719dc00b821509da1d941d883f10b3e471c2a7863b019a1ac41b7874e87f7331465e82991959031e0638c388717000c96f42159016183c6718419193a202c3088cbd198a202c408933926ee158c9a091c707c600f433b8cdd0ae6202c3088c930a82150c4ad847f07aa197c6748cf104d6012406580970a82150c4ad847f09020e2c2768765042a32841fd92db24220c0c40e92d110f220fc9ac8ccc903b16142c48cb0842b085467881370046046c258878300f21f4c7fb48118822202c3088cbb19820a64653480b900e108c405881119ce104466c4811883a105c66a480b8ac615dc2b9905b0dd9108e2118c9f0832339a211c423082e326a403c5410a8a435c679842319391ffe00291768f7f00d48df47bd97464792250c1bf01290d5e2508cde863f1ef40b184c884df0c7c60484fd1859031e1ab8af2802f23343df81d1002e086c00487ff13120dac1b7826f120e031c05c8da4858f0b1c3ac90c28fff0b840ea47bf8f7e1c9c3ff480588463d7a401c21905021bdc13e480182b2056c3d647ff9e8a3cc23fdc5990d8511be2378145095d1fe602f8cce8fef17a42ef854e8a0314045f247f38162186c14947d9844a446c2d880788f9f485c08944a389464a123dec4c723ca1b641804465823611923dcd0c71855172e0fe85ca8f6f1d9c37d47ada79620ca3d2c5b1043216648418d150f3b18642a7478f8b6630ba000c00123711e36000921a8f1300048a1475f800248b23abc00123bd1d460008bd48e5f000474f41038002040a357c0010d5d1c6e0008db88e1b000438d440580021012376c0011e0106460008190899f000426746eb800231fa367c00117b9035600080d48d7700045eb46a3800231e2343c0010ebd1996000870c8caf000432b4661800233b231ec00124c918b600092528c0f000485446058002442a2e2c001238916d600091608b5300048a2458d8002443a2bfc001114515f600090e68af3000486a457580021e322b7c0012191059600081648acf000431e401d800200722a7c0010afd152650e8a528a7b049481c8b2719f914e634a84dd08fd14be00090830c321aba293c2cf1159148615682af1bbd145610c8b108a27086c479439d805a0e72246c02d1b2d0e3e0fe838e85cb07f417243738eee0dca243c5431a2911862278c808803019465c433f867e0c2a1efc5b70f710ef63688c4887330294708439587c6408a1c9c001058607548ac439185d62222025c53900950e3e3b98750870b13c48d9437f8ee62e9a1b9c32d19490c2e30a830a82eb1dcc0ba436d87b620721b0c5091a390c362888aec85cf099456242dd83f20ef2158c5b510050aae1648bc884e31634316426f83aa0a244ab42299b4a0a7c6c441f7817a189c8bf41d1845243b410e821b04523a940fb890103a108a687489892086241c1b3822884d30ce41be4229802e002482180c703a1075649f821904364df40ea422784aa396a0fbc95706c2241a0eec21914a9075649f81dd03aa116410c821b21fd078655b8ab919f50776078865b05b9075e7898f3083ab24fc9a98219043643fc0ea878f143215a42bb863683ab0f8410d85271e261efc50c41d1843607440ea8d8d053639a20eac299055a36a20e8c21b2419069e2d88279223d061600086b50ec2313437c415f8ce634520a8c5950b0e3a2207dc6d30b7903de000871d0e422fda079c1a71e99023e0fe850b01761fea027c4eb09ca1c5c299401b9b863d5c2108f76803305c46a340138b220e82000c0130ace000432f8822802703ec00c8575052608b2005c3390be209fa000c00b030a03cc02786e50af2006c000830106723e5a005c18501e61484005808f0026266446f80f702a1004e0a8844f009e17bc009856f0482449c52a40f781ee11344ee88fb13ce1b3c0af92330f4a1fe40ea830c811f002c00981850ade090404781d11332004c0c2856f0482002c047804f05d2074458885bf01ee277437280010a4203cc8eb87ff0fb209c40eac227111d074602785ef1621023e07a808e801706142908939124a074446380f3009e1b9400c838f00160e4c07b89310002475c0658801125e1e743be80bd127a365407e82ab1ba9074622781518026002c0a84185809e0cd407980190aea3a5407d82932161054604881f6811f004c005808f03ed03ce079814b864e460207bd26b009d03ce07d804f135e07dc89385f5064e013c009856f189e08a2064c0b91af1013e064804f136e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c61e82ed147925fe1e1845892ef03c422c496f869a25b6056936492d70d340fa4905920a1f324b3d05317f5241614288d5067201a44b0890492cb234c17690cc92c34cdc8bc495f8e7e117a354c719268d017e02f86a892b307ac332817892af21f431d47138c761c4c2a746fb8d461bea4aac0bf017a280a0bacb4d164a2b6c5c28175171925469f8926c916322c47d1494f90fa21dc31d43df87be0fc24a6cd6d02e23ec2051c0a326bd249632c892492974ebc9004949973622ba3d5c5b90f5505c60b88e4e928f387c71284111c41251643e854e928744b41f8493fa53a0fc2027c04f0a5924f60b88e3a927707d40b2849881ab090406a816503e924e600784ce926b19448508918838307040dc81f49267381473b81431cc9243e07291a7121d24c60118bca925f469c21149258ece01ec034860b28561e2437d49238592116248fc8270f1924760b581f492371674a1e4919a6ee113c48449158b3a18ec46cc63102be1cdc46c49138b3e18ea488c5a511ed235687488d4921f4a8c16d48d591da2352486c43d08b1242e484941f21411d962c4876525a1242601e80ca83174c6c0c581e8920f00f49ba4905864618e2481c8270a9d23ee12184990317062c90b409599a215ac052828f140e0a0419982430006411404a48f78b0e4ca2478d097240d23b682180cc91d7165c98748e9806a4dd2471ce130bed237e2f8910911f223762a1824291b70d1406548d98a86153a46bc6ff0e02167435148d59e46465a469ca3113ea04fc50048d18ade1d2a466c73f1021232638684e2918f0abc14e8e70918b259c7b548bb8b264a5a1c6c0a500390e261c4838d1ec509be357826e912b1a4c18047bb8e2e0662399c0f708bd1aa6262905085ef127c740416182c204d20cec5f122c904e625f84dd09be026622f804b1495017602e805903e901362c8802d0d020e2408c8495211a05040a18815103607e48aa819d0fe2220c2ae82f70d520564385876f0e6604e444a8099009a1eea45bd25102c211fa45ac59122d9050e24a814321fa004a459c03708f1228e38c836b0e9d227e328820b21d246040729151113e07d441e8d9b0cf215842b585430e7e18ea44fd107230243a4328834d015a217c9b2829522ca1bd47004899862e0c5442f8897815a07d2449c6d71ccd224662f8c68911f3a347c982651a9d222620584090c2e139a3ced23b10461a4c3ce48878efe34923fcc4a5203d012e02587f88f7f012c3df47a580961e923c7c04b0f1d057e025815e910b012c6f9487f809646f243ec04b239921e6025920490ef012c912485f8096464242bc04b244d05e6025817890a7012c7b6484980963b9a422c04b1929210e0258c28907b012c6e7434580960d12417c04b1b05209e0258d148933012c24c482580962f42411c04b1acd207e0258cb29023012c8d6480f809642aa405c04b172d1a4e02586928f97012c90946078096181a3d1c04b2455171602585c48edb012c4c14715809646222bec04b22b9151602587148a87012c88d454180962d6a29fc04b21c914be025857c8917012c84144898096429a23cc04b20e9048e025812288bf012c3b641f5809607d2207c327196e099c54943c18096360c9c6426f8d461bf210acb51169e2c745ab8b4709f22d520f4c04b0ff20f3a0dec04b0c2a14ba03ccb1504dd012e02583d50781012e2a281e907820f9c1f78cdd19e2012c6748215091606f403c87cb195906f60de8cf4842b07a410a8cef19424d8464e810d038e03320dec5450912161c207881f10361e8c441880a80970f040f483ef19e20f9c66e8c870a8a019410a8cef0a7e150c2a0845f26e2336c99d8cf5194233340188495081e11e43408815103e206c4bd87f10f46220c374804b0aba050c917815903f2320c0de81769017151424a8031026e0e5c10a8cef0a7e150422f908b14e612cc9b544798a8a08546779371267633d40a08ccc878311e41e047cb8a8a09343c0447988f207a22a2ccd703d200e429f854507d644f477a8452858b15b42b285fa83d307a44078c93195a14fc2a282c51016204467884590cee3314679825d05762b9464e84130f9520462ca853f0a8a4dbc13292a70f8a417495d8458901714fc2a28cd710220fa4678845904ca4a9c2c4865f0f8a175e82e92d0858b07a46498cad01ea0b1466b881107d20b9c67842c581ea203c6498cad0b2a286c9ae80490bad07a64078c93195a0b14678880b19ba01240f48cd70b2a225c07a85d78876097466242c58a7e15149b782c504ca4a9c2c4843b0f8a03d482e85d70cbe116a407cc930a8615141ea880f266233c2407c3d503d2208a2fcc1831e5907ce2b285f883d307cc29f81e90a8a416c40741418b220502411c3d51016208c66e43a38b3a0e8a3d3c0030f4d208e64983d919ad207601b8148873f16c42fd41a383460e7a405c5430a8a06521d1c6110e8a18d2198c3310b2a46ac1d147d781b2191431292a88ed700bc3eb42158ed643b410a4807a68e0902279cb6d09e62d923ecc15b24b509be1378b0709e62c0a137c4f50a1a31da10ac2150a7e15041378c0e8f9715042a28caa8ed7085429f854126891da63b4850712091da658184ef16010fee2b985650c6d08563b48ce30822335c3b5859f042a4c3c1fd476b8ed2338c20b8cf28ed34c9c40344238b3e) (ReplayFast.packedGroup 6 0x23541428225067225fc256882f08ce1c921efc0390ca219e4308891311aa25bc14082cd050a0de40fa8225067225fc1fb81cf046208bc32f82450f8a0dc422f828b00be0f7c30384b7081a12cc882885a8c0f0fdc46a86510cf225bc0fa845f00be184448981370c0e1f342e188d506be2ba45158bff17f202e41f943df8b8637b47f78ec91ade1d9480d41cf850a0a04118822f0466089401c86510586075446a844b0cf20ce41bc896f088225fc1ef875107320d3c70887c5262225dc4c98005002a43e40e7851f2805073e0a781cf09ba25821efc96f059a07d432882c303aa117c1ef890b86d6242c2da43df92ee0f7a4d2c3f1088244b24bbc59f2621259e2e18a428f8b1cfc1a783708e0f30dc8a387070b12088c3e2905d25a23fbc22d8e408f6f0b0c0ea80690caa1e243db48178f1e43620b8c1711ad91b7e6bf8d088b471e8c85f45798f46072c2584527a2820e0a22dc49509263f5a146c78f079d05b60b5833e82431b7c36d854e80730b0c0ea88d502da04842bc827f050a21ec1198231051a26943f488ad0a4e116c4b38791212e0234708803908be1b4460b906d0c3644bc40b86af0b45259e11b892fa7924f82146c57904fe08cc090816d0586075446a892f115a259c3c888170e021ad414686ae92cf15e40b6892f046e4f2409093e0925f15e41428087024225dc3c88e61225115e60b68121067215e413a903b00d2248e47482d68af305b481d8923050208cc19c806923c223541bc93c9024205b416181d52142269c1b481cb12ce46dc49789a510be26ac3e485c30ae600f42bc86e2924705b481d833900d242841408233279204844d3890911aa072c8db806921420fc449189ab86d206dc1bc82cd10be1f240fa857320e526a63868965832213a240bc965029a0eea2ebc049115e4b2440b82ed0bad263e4c789f4934f048406649a581e2116a4cec95b019605ac1a245218c2e117a271ce4f055e383a090c12102da284a146c28d06e104e6290912a824303940b688d5050208cc1178231024224bc167924b04161f3430380a50732117c09c8d8711aa0e6422f80a507aa08942e18581118240fc26284bf088e07d453b834d03320dc427187470a3a2582497c3d50592160479045199bf63f6a090c281046208bc11988d524961f3403490a122f2217c09c8d87024104e610580e5058607541b486cf0f9215cc3714121850208c43e680e50416492c03491790c0e23548508e1110be08bc119822502da0d7c09c8447089a29dc0908fd113461f549e3836195d22ffc5fd940917e5048636385a3125e0dc489c84ed0a46146443c851b18ce31946308c5718aa04846314139850208c43e680e50416492c03491790c0e2354850885f045e08cc112816d133a04e47e886e313460d843d184c308ce07d41a6819886c31a741af84af0e8e2ba45fc8bff17f60d845f849a38d7e1b041b585630f9126869fc80b6827301a42d18139096620bc371912f08a6267e25f906c827301a446a90a11c22168c09c86e3105e267a09cc2c303aa28ec897854f051a0dc489c852d08a641b409c899f8a362fd24cec06922f2428407282c303aa2354221812514ee26747e886e307be07d41a6819906e21f243a385631192119c360499d80d2428453b80e522f2181c46a8e110b4624bc3e485730dc60fc425f89918966258628d8949816e2a2c5e98a1f183d24be16181d5051a0d342a781f5147605aa1ddc3bb1aee0ad470a49258de6117a48fcaa91d9e3ad469589491d591e3624a84931fbd05b63c6816d123e249443d83d5132e235484b9334924b05b446a8275067201a44c8491fa79205b4925820b00d241fc1198ca90705243e26184ac920b348c1568ec51d4e0f5c758416d8f1a0f5446a8281050a08cc117823106720de4034890502da167c48782c91de1243e16181d50c22498c2a7873f06d6242e51d899282db2354142833900d224141bc82810f1a0f540b6896f059a07d431c873f0e920dac22f911300be41b496a490592c21f320b6c3d5059216040b682991ce91e3616181d5120a0ce4924827f124a1c040f3822504663f443c64905920a243c2cf891f12162354034863927920dac9f0899b046632a4497499b98460b5a4c0c6110a9d24be987882a923f24bc487c9050586075446a89811336243c19c9249212e24940f3933505b1243e4cd890505860754072890f04fe2494119891e921f09d4487499b9302259c034890520fe08cc1178999995246024cbc2c908b5247e48f87009303260419c88d50c721d143804993859a25bc9b281f5002a05aa4c4cea71d8a3a5c72d49819312241404480870586075446a8069132609fc119822f27c220ac166891f132e260431c874906d643b49b28015029212da4c0c98121da25940a68e09055a35ea4cbcdd3055a3a6a4cace73053636624c6c043131a44c212dc25b1b2a0a6c737499380d2241446a827513230b5c2128c22931f0bb4547498d855a262e3c08dda931324140448087058607544c48339124a42ea4c4c905010e02244bbc06921752416482892f11aa18e43a489770592260e8db845892ef167c9874905920a25dc4b3497f9fa244024bbc905050208c4117828511aa0ce4034908f236e25dc84791b707e20de416c861112de07d44bf816b0c7200549994981930228c41768c209303)) (q (ReplayFast.packedGroup 6 0xba420190ed084e01a432c819f066a447c4a58308884f0ad401c90ed011e0ba489488ad084e0b02201c08f056a0ba401c840321ee22b401a808b00aa45ba201c08f056a18e416c80e905d24d2c45642e9a2f24df4105918100d219648628ca885170a2c156829b132a231c1ed8d16856b023c01c88d5056a100c32883f70cf243fc88391730802079c1c1831708be1c0c0d8c8d506be11c40d882e9147a28dc6fe8a2c88e327d41748a6883632cec50881b11681109e04788d50e7e1d14449806905ae0b6422f81e7062e0e0a201c2b5189e023c01c806922f248e2200c651058607541f9c62f0c621cfc190c12108bd0bae3b0834b06410b0646a82eb0e7e0bea15ac08f0072235416082b5115a0c2432890ff22e60bec02c873f100d0c260478039115a2354175873f0e8a4e2c17dc2d705b2016449c42eb97da43dc6d342e580b2090215ac8d50072023c05182b50ca219e487f917300b203348768806858300e4047806905b2079ca2442b58072023c46a9239014703949be820b0f9a41ec4298003036e028a129c96105d20bac4fd4115801a1592047c8d500720b040478115040e0da481d82c303aa02940db87c90f7e1c542b5861501ca0b9416d41d99b420ad4129411583b20b04052811485830b043e6808f0072459491c42c1858223541cc8309218a0cd417d8822861300e4184808f00d219e491c437386f22262184c2c111aa0394105920f00d20b6c44c918085cb031406a42c1811e0b04168867900720b9491c42c185820b94052834085cb235416093b923b60e6405280b5011e00e416181d506be0394105915105b6491c53581f514aa1d9c03d80690cb219541b5860505ca026484085c316b229b45ae8acf0ee218940fc900316aa1ee42388475242e05aa172cba1089a29dc067921702ee05ac01e872f234614cc9c58b790d1a291c77d92e28583023c01c82cf0cf248e416688d5073200e410582c1242e24e2160c369036e1f240fa856b23d9076e82383f083b3023c81d419f8cb21eda047c03911aa1844047873f06d64d940068933261e01ec22f8c230f56460491c417794ee118a047c8d5007218e49a3808f0ca225bc103836907064d946118d9b12fd023e01c86390ca226241fb88d5050e0dc41a7845f0d8e023c1748177104628f417480cd11aa0d7c5168a3713ea280451385090ee602fc19490e3061105de1748a3d05d2033401c88d506be02dc5168a3713ea28041978373033e02fc1008a2710ce368417292030f521eac0ec840102ed023e31c803913120fdc30f88d506be0b043728b41141229a459d8acd166228443b985091cb247d405f83f310e6100c3828865027e076c418808f084e01c454f42c18c7200e44c483f70c3e23541af8b41141229a459d8acd016e2cc49f385370ee614245108e59017e21944398d9f0eb60fcc3ee883103b6076492782c1084e01c43c04989889e227a4bfc0e903e925864f982ed14e9251e32882c303aa1a8c22f4933858607543288631126633da49cc543048124ce22f85430242090248fc821063d023614c82ad1b5e36cc2088daa8073023401c825a9217291473548c79b220a6c736403991aa00e43288679011a43fc112917303ce49244bf83f7045e03a488382c9271e4b6c48492b9019a43b425b86851291175e3c088c7028634b476885d71d6d231e68d8e8f0bae3a4a342c685118e0a644858f1b09263c7a485c491092a3cba463c8c71d52124c75748c78922125476646858d0a23bc4a382991ae6382a14ec2af053a24cc735478d915a02d448f82990f023c72350c6a1092612447f182af1d5d1a86463878d20410a2e67f8299132a3af467d41cf8ec22a0c30681038e3a153a046c0390ca20b0c0ea88d5039e02348b286110c621cfc3a487452682117c09086a307ee0dac8768cf7207a4d94112823300020054417881d095a2582046c1cf007219449e486790c22040c0468cf726ca08cc1ef9096811b040c01c86510cf218440e788d506d20a2c1a780390ca2117c33c808d0c7515960018938811b00e4328867912260fdc9e482c303aa15842b2859d269e0f7c77891db046232a404688d7006e1b8c3508533099e241481f84bf0eaf1df428d8c028d4303c4206899f0965133e6f68f1687bf26648a8438594761b742a741038072194433c861112260fdc9e481cf0cbe091416181d511aa0f540448081010e0f7c1f38441277e15842b2859d024a133c83e800b18461d5c0f381f101d20da41a786a110ae441437184c90206388c4c488d506be242c1c244cf8072110446a83df024a194433c859d0aca15840e780870c220f9c04083d512260fdc9e482c303aa0894654838311ae0794103837105160d3c267845f220a1b8c264810308d625244c4c0390cbe0914383490f8ae60a52485c90b13163652485c2ad017a262242dc607096e1f162e18bf48c0f120443c851a870b28145268a4f070a29221efd31122c9073e01c86510586075446a8281050a08cc11782310cf20de40e787511215073e46a80390ca219e44b78281059a0a141bc81f5044a0ce44bf861107ee073c118822f0466244c1ef8369222641549b289930f9a001400a86071de241b462389908c0f23541b480390ca219e4489828506f207d41408225067225fc0e4814f0c0e243c22f46078072194414086791226) (q (ReplayFast.packedGroup 6 0xe404a88d500d20cec0ba825b0c220b820bac03527a21efa06ec0690c72112c10a88d506f200e404a83eb05d2021c040833302ea096c034821511aa1fcc4b792070c220a4441b801505620da40fa814908be05ac26191a301b905d646a835f24124e3c9e092db019a12dc1b4868502e90bae2ce92b685d3113c04a808900720baa14dc345019d085641391fc830f0a6c72a4095884e00e410a8095030e005c3af86790ec6192c23882e914ad12d632586af28850ba6140828505d2090a238c003001a0a4c3414427812a061c2a64405819a096a0c3c1870072085452b42e192de20dc15881f50632117a133c1b7068a21fc00180ca830f085400b80950072235420281870e8a1cfc318862f04ce01a422f812105c20d461d58281066f000c46e42e1842a005c04a81870c5e18c446a873f0e8a099c034845f024243b43a4840500720a04238929d0a86090c2da87a7105e12d41704187850a0ce404a8285030e057c8fe4187a68e101401c8333030e167c1d5923505010b8610a80390a36259c1708bb4830f235421380950ce600e41bc833306a21014140929d066e288c0c381b50376216a24bc333253a0a0206ec4b30a360372213c8d5042a033401c837906660d44140833712de096a202c285012a085400b84050c5e18c446a874504ce01a41b5873f007243b43a4844106f2109c14041d5816e2e545cf877703a9109e317863108be04842a183370b6a090c417800d001e4c343c54405850a4d1c10a803911aa0de4199840512ee0a04121856504b505d651882e102e9037646a835f14620b8424b80dc880b0ccc9a380390502457c1214351a68e183431d828109320d4451190f88617242c14c82ad1b550ac61a78290851720bc85f4215842a0c2c81d4215812a0c2c46a828b036e03a40e58451089e08142248039056219e48c083690ece1d8c32684d5174202648928d9b1e420852158c281101a0ac433c430b80720a2c185931f01c20e46903825a861702541458205089200e446a835f018603140db84510616113c083891906d243b49a38f45127607a452a85c314da2d5c5a78b5d232a2d1a185c8d5051606dc0628039018608141408219020e03a449d880d084e4d1a145c095007223541c8828b0cf2113c2028469115a082c1854405812a19e401c9429242e292c7908dd685170e4404a803911aa175c9af8673089e1124228820b2302044c07180e1240e4c3420287490e7e0dac274845f051a1eac145821594aa0852202c039268e0f3c2028dd68baf0e4404a803911aa112432c873f242e113c9bb828d0bad196604a844900720e4490b9347089e4ddc1e785d78b86375a2a4c28d23ce0f3a202c95d05150e4604a8403012a0e449af88d500720a0410c820b053a12649a38751066d0e4604a8391080719e492580688723485c01c88d505020a141ae873f080623721aec281268e0a741214175974a05d43858b90812b00e476c803905d6210401c80951db10bae1c886548597302c1718b9483ab2e7c5c88edb15bd025604a80390416044c071870511aa025401c81d484cf0ce437d41d58416044c071935f0502090c0478a1923e2150a04ac039012a07545038333274d07761c181e505d6117c18d835c83ab025446a829d03aa099c06180c5036e059407441d583aa0774171893684cf025414e80390596099c32a42cb94ee485c04a829d241e01a4105803911aa19643d5823f062a117c1a280e906a21eec8fc429d86660a1204ac03911aa025401e829d002e281c9e88281050a4a741bc84990aca0cdc2b080cd133a0ebc1b490ed080a43ea14ec095053a4ddc01c90810ac63344116429d91aa0a7401c80c306d20a3c87682b4853b082c04a803d242e29dc067834502d60f8c14e86d50df250c461d429d8416025401e80cf014a0ad4a24918105960a02109c3c3130505f602583d082eb2e7c5ca8a791bfa2e9206ecbc315c62f1406e8bc0812b00e446a8175140e09141408285253a025419c83790a924b6c2b282430a86084c39f873b02f9084e0ba8039140e0914140929d050a025419c854911aa4b6c1bc856504862fb42b0856d0d7a05f60be821300462aa42e188d5019a256c9c7819b06d20bf4350829d0bae3f847f186e70f19159600193d100b905d601c856502ea43b43974175807215940ba8bbb0b862e8c32c41758c72159401c844d0eb605d4061828f04591ede02e823a82eb00e446a835f242e08ec52a817505c62c6c5658b2316522c7c38581fd20911d6e2b2803911aa0da4397d2170e0b08ec32cca550cab2c641718b3c8acb00e446a828124964a7403485c30aca19541b590ed2532485c0bb82430ac215ac2dc85430c6e067c39d871704261a8485e8107087a114c3ea8c6505c62ed232ac56500720a0494e85c32496041c31c8655253208b232ac06900724a7410588d506be0da447d856b0b72417c85e843d06c1159601c893f050114de0748345033111d6156909888e300e4140929d0b85109e39f93c3066d100e46a873f05d10cde2a18498861342241e942cb845a086401c88d50e7e150c17482430596000c00680e3040a06dc49d42e9862e0cdc034845e856b18e4116417d82fa0abca09419f8e82117a047c1e7011d03a6087810703e9023e41b856b093100e615a808f007245cc074934f04b500e615a808f0072) (ReplayFast.packedGroup 6 0x1ea06ac46b0991033e105839080f701ec81d40a385963ca2046c25d04a2397203dc00b00f603540c391a715f101ee46a800b007246040c3808d01ca01ec1b583bb14d6483c06782cf034e028a067d179073214fa046d35301ca081406181b7018a04d4923407b81aa061c9a980e52302002c01c88d5242e05dc1b8833d07761bdc37a920f195e0b6c9d7937d0ec601ec302808d019e0d1c34d844d006a075437780dc877701a485080e500d20cec16d9179062e217a06ac8d50072061c072935322a2441c052800b0b62460483b83bb040a06dc062881f01a90eee0c391810016194446a910722a216c40728039242e0dcc12041d588da14c204ac0dd09c602546b6825d1d8d061e8c0800b03aa061c37a83bb084b21f457c43bb91aa460400581870dea0b8c116430b8e421c743fb42e3814a50a442f4187807207540058f2715f200e400581d5030d0b2e4669186856b204486041d5801619dc0ea42998bb6178c48087330a5e0dc212dc7152735075611691810072002c46a839919a250a429f844f1c01061e793854c826b16c402e80d4811b01eca1f40398016492c03481d5056a082c46a918104f611a401c808d21da0da431c81791431023601c918103aa002c13d8469066604d446a8277249601a415a820b04b605341ea85e10bda0fa41f2848105960b8c1c886390c6e0fec857908f06160a643a2887d0dc6023451784ad097204a40a4801f002620548328785030e3612171c20b03aa002c13d811301c211a41998135249601a446a8425143215cc30d885f0dc621d424e84c88073460410581d5001609ec08980e101c64d7c2348bfd066604d446a924b00d20ad42f985dd0bce19dc228931b1e22109450c80390ae6186c42b82b1051e1b8c1b58369234614c443a8bf084b7002c46a8f0b0caa22b41498837000a11e20eac8d5026a062e0e28176826b062c925800b11aa075409a887b089a3c2c32a8424826b062c12d800b230209ec0c581d50ace0fa402085e10416044c070935f08d20ccc9258069056a235410d920705260a3c42f862d077615cc1b48347026a0b8c23586e28acf082c2af44258016492c03482b5041609ec6db8a18856b1f3413c907e83ab062c00586772075062e925800b0316075415a844d0bad0b8e86682e3173243cc53c42b583aa062c92580690016460413b907f089a159a0eac18b056a470c92580690016460413b907f056a48240c588d5084a0dc43a481d505960b8c3148af50a1630d2212c2b511aa062c21242b5a49601a4005918104ee41fc46a868305691b3e2c8859512ea3b4a350c5990e76210a342c599104e1af215ad24b00d2002c8c0827720fe12240c588d506d60ad400588d506d60cf49258069230209dc83f8333048a0e64052885f19a21fcc1a3834d102215cc8c986e3234614c406e418b801619dc92580690016460413b907f11aa062c341c3690215062e228818b001619dc8c0924b00d2002c13b907f09134a0472f418b801619dc46a836b0016460413d820b0892179c2ee85f3249601a413b907f0666416c0c58489045a151648081390ec202d41af8cd10fe60d342b9854523462682332c0a7087900e601c90788a8b153c371854502720dc232cc87d0c6d19562cb8c7d17da1cfc42145d78b2e238a2b3cf0b0a9b334472f42af910e0abc4a64489922e4ef223ac7670df910168c7909a8273117c081c4890205042e940822c81bb138c04a901d1d8e3e8445d811925d102561578e911d923b0c08c86810f4241c484e403982720f6423a813907b21fac1578de48017025400580dd0126235401c8095006a002c06e939b02164f0c38a42ad94da2d5c567884716a507664b5817880730ab406e800b012a00e49f788ad052615ac8d081d90caa025400580dd27de00e415688ad02f619e21c8d20712de03840fa42ad81ba0254005803927de0e4206ec0dd11aa0254156800b006a1012267c6a30df1100e13f80550a990ab681d80dd0016025401c88f104b5037604a810d01ba492c0348403055a19e2201c0dd0806235406e868306e211449258069012a020c03e800b0072044408484491ab23d142a4866503ea24142eb85670cb2167412d87f30562468c22f8531098612b426745d7a49601a42eb80948d0700e446a825b06d204f232cc63b2622183c05945d780fa00e446a825b0562481c22f801502d60c6418e827e8a9b237c13f447180aa2372213c87d0c690ba606186ce81bb0ba406e903a8563186415840dd81ba025401a800b11aa10169e890970fd2218438a4105820a042c01a821b0732256466880a508be07d42b585730ace1b8a1a2c7231c190ba601c82e9012a002c84b920704b60ba400580950c7243b494942e981ba18e4156c8d500720dac09e825a8533231c14c82ad1b59037608680948017025401c88d505d2002c1a280dd140e19e49f8837902ea40ea06ec3450016037453f926c868b01a4005867901bb00e41748ed88017235400582e9007243b41b5813d0809002e00580dc83bb16740af86c281bb00e41748a56801718e406e8095268e00e404088f90486002a06ec2e90072295c46a863900d2112c06e8383040e0dc417480cd03c6085404a934707ce0fac32f83d500720914043808104fe090c0ee9207262200540a480b7131a1204299870681bb0ba446a837901ba)))) (q (q (ReplayFast.packedGroup 6 0x31cc5de8c568ed30a649a3814b041643141ef9045027a0434082475b9c323b744bd8eea850f167414389248ea312dc25981bb09be14c2397c71512391c8614c873f029619cc41186310c5e251c2b280830892113c22f86d30daa1a8c11e83cb001229546ac8c1a8e3b0a64317874502961594041844f0022094227dc71118ea31b427d8b048e232c2c3b4440f970213fc56c4253881e21ba0a5c44f0532052c2cf82870e2219cc14c859f075600249bb845f02421844082414b889e020c44f814b04161c448c08565053219cc1298a55062e0c5438e845e84a7112414c808300161c849a38b2f0b860f3c0f4800304a51c8631786310e7e117c0908b9312551c761438561047e0ac40018105278603a2388c08323e51c1e5378b6b16ce49745b1470596622cb45998b3b163213e459c46fb80163d0a373c0311aed058e36e85bc81ab058c06a42ef8a620bbc29546299b9a3a341508f0c8297043414c867302220424227808327de18a42b085630296041414c8095240e38440fa9151063a117a0a5c299089e020c9f7814b223e454490386e68c530a64227808300220444143845f0c52181a373c33b10551a6e5648d888d072dac5378b43245e2d9a314c62f02425122303d3110209177621d8e7e8b8f002c6df8e7f05423c0a2b2c6770531149e69585271a79153609187a3096515262b583d28a8b002c76a8e568a7300cc2d3824d11ed0a9e2c4853885470a8c68b82a71a3d0a8e15182b91a7114e601282652721149e14f8d5c89c7002c7c344b98b2a092c44644a18016351a154c00b0551122630c8290809b21b4026446d83a20072230c61908bd0e466b682611d8d0a661c8920f089e1124041800b20760434087829922ca19e432694290cd60d744b8894114aa118446283db165d0a66236903b021a416c224844f021e0e442ed800b128211ac1a0867523021bdc37a8299038a072c54a84b717e911b681d839121d219d41cc853f230111862308a4a88d74c6c230d3cf03d10f666b690191d8e0b9c7f643bb85220a3c2b1909482cf0ac43c78167069a07a21c8c22d0722498481d844f0106227c17190e8872340ec1168083089e380444f8cd085530aa47af435d8016299a1a8ce851a8e3e141738f648683002c462897305520f6453242e18a7212ca168c5ad0dc50b3e6d18290846b08d415f416785220a3c2b58166859737246df83d71b810a967c382b91d09020e04190e88453002c55f8229056e0a947314229801608a2160c8cf016d0afe31786310ade0c82157c00b115639f46de82bb1ea10a1e39f8d6484a74f0c9af4083a496020a128c631099d08de36a816a845f36d414041b18f124e2a041c251050e0a0410c81b10106441c005844f0892041c087823726ee19cc95c822f268e094c90b835c845f08643a4873f0c5e18c411785430a9e20bc46488e48553002c4b44287810619dc1164253818606dc062893a84a304340d84237810608b2117c2190e8a1d2439f862f0c62117c2a181210b6a0d4441784ac83ab090c8f388dc8363020c082c00b11e5033e7838f8705523712051c00b2081020e1af800b050e028c30f896f010602d49048399057e454411787df0fc21ff4435810d230209dc19389350ca21144072844f01d2118422f81550b8634a454b8c4127ce310a041c0a301061f3423480ce8107028c8c0808900fa020c13d827522a204120bac0311c0d0416308883708a21fcc2249207002a0ac409e821b001619cc0888af70a92117c1c882e112c605ac36c86dd0986153c2da8c2b0b3a0da423c85310c0e12cc58b40a3814619448a8918104ee19e2051c44f001611241059181066640eca148cd125020414228856b0ac60d341b4836b210207a452d854480f702dc5439219181100e62c78ab080172354005803900f6165c0ba81d5140e028c0d88237066a507c16042378362075401c817511aa002c03d80a3140e0e0c0f382d90ece43dc3a286fc83ab05d4005807b0b2e235411b85f500d20754128827705ae266c1b5926284a3075400582370bea01a40d88526846f05d4005807b007223540d88655280a265c0eac03902ea3b620d8c07b001623ac0bac07b0cee002a06ec1f120ee0b6a04ac0ad276d01ee81d809501ba01ec11688d50072002c05283990a7e0b3c168834080f701ec0528e5e80f701ec01c88d50016025406e838302ea094c2e38237055d05d60f380170bc6176c328917320fa1e742508003195d025603d8095045a002c793803911aa11b43e4409591aa00e403481d52142171c03d825106f205d400583f720b60b2c2f2844112b603349c781b721da0da441e8fff108a397c04a8399059a04940d884e90dde1c4459c42cb83aa01a485088d504a20de403d8039059615943d5885704590b2e0ea8039077508de430817480f740ec11b879100f508de81d88d500724f7411b4279868e0bfc2b987c8846f11ac005823704ee00e48ed82cb08b108de13c82cb007208dc497846a84f301a423580390016122413c892289130b2c01c846b11aa01a485085c7055e263a236c369019911ae01c8ed90597075400585f300720b2c13b83bba3b63bc2165d03b04a3462c03d41d581ba40ea0d3c4bf08bd037646a807b06d2122203dc0cd0073002c46a803901ba01ec0518187a3021bd42124135815a0a5206ec00b0cee) (ReplayFast.packedGroup 6 0x17347c24513810a01fc274c5130039093600b8257049a207410385c5058306d41c0424f944a2cf2126d03b049e024c1f383eb009a093416084e90a82421c37789828a8318343058ecb124a237a274c017119e15ac305860f10ae21ec1c1887f08b10b062ce833b1132237c7ff424d849e024c1f590dd04ae01340328a9505822f6437c85410da21b542748c0315162cd45e98a31184207fc12688a922fa2e62274c4b7096611fc28e863885830cec160424f849e024c86e8c4f07d6013443092f3166202dc2e78c0a89b33e1443084d8849f024c1f391e521ba313c1f58257009a093c2ce8017113246dc7ff84590e8a1cdc1c081e309d21a6e1fd86c089d31e4c46584e8849f024c1f391e521ba313c1f58257009a019454a83d5049e300c54a8dc5017a28c2127c40d100a20c454a869b1f0a3d647a1824f1d09201625b85230556073a34dc32701f51a0e3418dbf100a3d6a341c683083a107c6e546839f1a10846e3441b824a006a20aca19068e0aba00dc41b0035093634d8683175e21b420a824c8e6b184c30b853f1e4d1bbe377873491c31c0416048df8e8a0df2377c59d0e8a1ab40e887f70cae1bba46ad115096d233e35a87349197232c20648cda872209a290c6130a41232e30787350b3a1ac439b8657064123262cf90ac86cb2d041b28acc851f0a3c50c48c78e8a43a2424cecb0e6915f64248d9b0af923164118938849b093477048ad82522072455c95f21d12276093889c913f3c9c57c432b86562a0244cc74305d5223636b887c8cb3196437c483d806620f243fc1e7087921b66c48e7f082a3a0a20dc41b1522372a38fceb31d824114298441b8826106a1a4c3490816102438f892490cb42fc28d441b883636fa430cf591b8a10847c3485b8592444c92148538ad6158c2fd46e7805a1b9a41ec02b005e35f20f9c56d03e520ae241900c85c30b8429f47eb9f123d642478f828ed7257c114475b8b2e17ec2b58af88eaf1fac57c46838d063d72354cb4f18ba173c62d46598b3a1962341cedd049a39fa2adc0311cf113666388b610b9e31ba200c5611c250aae2b984d884af001c89141cf896e12cc28b847e82f72e8c2dd82aa8297002c7428dc5056e3d2a026c0830ffe4374082804d0cf245940bd41158902052a07dc07b180a056c543404d820a1844339861f0106024c220812507d643741f383d50ffe005c32f920726ca04540458007003e00dc12b86e511ae313c42980fb039e249444a90cf06be002c0268a9508022eba026ca9508023da47c98f5d1e7638cc6648cc7009a3722200c40110b63b7473f876b1c5910062ad85a70eb5095e04186730ffe04149038115011600dc00393650c22024c220812507d6005c12b82150b3a246c0af87190d820e1433e879284af01940418093089643741f58105088204943ff93650ce6481c08a875708021a0c12b89390d52447a341c82b0d051006092837d0c22100431d883d1057002c41588cb016d20f60218f61150d1d5e04186730ffe04149038115011600dc00393650c22024c220812507d6112c1f380170676479441e8239062e245415f845f20be0b8443c852b0ead216e2c393570741215e379887d0d5d214e041801700aa24e43d5860d122a1be241ec083012611041f590dd07aa1ffc32f800b107a3a146e2930d05763e1a41ec53910633dc44708f5890573d046dd84151e7d209600588c48003201c00041578016055a34bc00b12e112d6005904e859b16dc83942a787b60a9a0a1c64d0969023e166808e806300c40a145cb8016172a237c51f08dd144e00585128b1b201c2c6434b8d2e0d2a40fc3eb15ed201e9a980168103021c0408089002e0072176c6310c5e020c00b854e83ef0bb40fb440d8c1e10323fec083197d1fae30588248fc3002c54c47df9c0e38741508d788a733e147428f590a723b8a3b5c5a70ed50a9600582a51e951f7673f8f5f0f7f0aec6df47bd806a4b7c04547a19fae3f742498e3e8f3b020c04942f5a5ce4c6417a478d975635aa27cc4f916c11e1611c907c88333e0c6e284191ee11da62d0934089f32d2c5ba8b6f164213e45bb4193802a064c9b9424b8a121da20d8c75f0cf2192c0d8408d811a3524772824b1d0d151e2a3921d0f091e2e25787a30f250b8617084b68f1314cc26e84b28f0b31cc2828507160d1da63b9919924290ee63b983b922c516d631885b50ade28ea390c111021207d211ac21904690e161c2845e8e1f1aec29f438f8c621bba1b2c365071d0bf638782fc8e3b1a8c62846ef8d46133c39b845e86970d2c17f45bd815e102212ec05d047d091e12e8f42811b023469882471a4d09ae3778a6084bf09ac12f8d2484bb355c12e8e948acb1c5c22f45378d1e16a2227c1210b79092613082491a5d11262a1823c82fb1e3c0be43df8f7a29f2041c08321d10f2e78183dd1a6d0e760878a770a6d030601680c107390a66278850b15ad052e23d851a8107020c14c8f450e42020c14c871d1e89020e0a58299010618bc2b2874504a1020e224814b2302082c86285650532020c005934707be113c3398989050e08f452a8c530796114652c8b2e87bf0a6464b93470892052c10590c523021594041800b07be1da41b8844f08a219cc086810915ee4fbc5a2933f050e22cc903930d112a0d142988ac30d9a1e1462991e28f0b)) (q (ReplayFast.packedGroup 6 0x3eda130c0b70eee0dac1308b2c82e329a459e83d51682189413982eb0d7e05c4763848109561752139c0b705ba2b34312800b06ce508c05b86e90e5a09ca1b3c201016e0d9c1b48b2d0e16466c2848f6086cf22c47948fc485bb189410087770016143416e83671442466c43486e90eb2199a194d09b080a1a3c9d5837c84c33b6c7b04249982a2b72093c1270e020924194808316622cec5348a09017a09845a086b5182a053406686de84c318ac1304329824e092459d8b3d0df629a49f88701104e0ca45a086b5182a2cd4566814d108e04fc443874725ca38ec15c817086531894130c26106be0d9c1bd8acc84c31a741bf8b30824f092407b85bf0bd217bc2ef800b0df62cec4908a69167a080409386f104c214bc31f866c84c316fc2f485ef024e1bc459e800b1682109c8fb412790a22cf43bc800b024e305456682610e9a0dac5968edb1661098630f8b310a1609ca093c85108ea208c59e8a690dca0f545a086250c7240747638d6d02e2164c01290a50f8e220c0938b35029a14141bd81c92029049e80e859309021e049388fdb1f42129c09342498016091e1238d4704c23a12113c249044d0c1e02e919e84db189455941bd8de214bc41387fa81ef002c07b81bd165e29a419484e6837b03dc005852d0c6a0ed427340f7801609b407b81bd0e0216fc1838b3b14d20e8c1948b3c8747002c276854504e50c1e0de870101ee002c1368307151a0e8c1dac0830a290e8e2df800b09da2a3c13983638c4e2a1a183c00b247d06f607b800b037a094c59d8a69060e0ca604184e914110c1e5349181141201c41d18d2484c7168412ac4a5074d06f607b800b04da13b42df8599037a2cec53484a11412020ca1f8b3d091609cc39c8a46837b06f437d40f78df60ca462786d70dfa2cbc34e86fb04da13b412a8263002e2a141948bf90a6e0804381873901ee2ffc5f083630e6109b6136846d0b5a19c437d8253076a020c3548b19016e2cec5348a09060e3d82354c6510cf2237c10a43b580161a7405b8b3b14d2174c59e877704024f9447e88670eba0ed2338c26d0df618d659786091509131e8449047098e13242dc91ec8b5b09b47f5846d230616642fe88110e760df2136c26d0df5144e2d88a3284db11b428981bd84c6094c12a80170b321bc42ed826d0d161aec2a787fb10fa06f4116426d8cea122a131c08304ab0954124826104c616b46b542559a4a09b412a8ec51cb616b62cc839e8a6f1664245853724750e8e038800b167a1de48d482b705760a846ad8d6d074634ea250c071094115163138b3088db11b437d452d808621bc8a48a3288db11b400585130c122a148c085159c62351a289c00b165e46045048a6909d301c46a344e78bfe1aa2236c46d0df5137e2d785fa88db1c0423a837d09be19dc23644dfa30221443a584df072212841308e311d923b0c3948bfe89bf002c59d8a0916822cbc534877300e246a497f8d24844f089c692446d90a6165c31a85fb0b5a257a194cbcd150a0ca4597440d825e0c0a093c8951042049c258430d861a2c321b2c6f9105e1fda0e1c1c3037607d2197c4b709be12ca195c5451dd102c639d88108023004408680b085f31c3427342c1837e06dc0fa41b38ac245a203dc0b700f602dc595832d14d106961819439108906260d2918482ab020c31c40c19c563d247a980311e6902c63de8010812f2cb41b28b3a80f70cbc195401180160042026c59d10fa1cdc31a4011809a00448c087fe809b00443ff93ef001a01ec00a8005029e2074240819b08860f5407a9223012e01340588155018220c20aad0ed0c721a0a060c51f264a2182058cdc501823d6203dc0110ffe4fbc1f7800d2446013403d80b1067611b481d40b1a41e144c17c903a80f70c9c00887ff27de11341f78111001a488c0708015009a019454a807b06761be436886d503661cbc42780af031211fc259840d0a5a1b3203dc011001a488c9f787ff089a483c03282c1064e055403d8105016220c2160c721015a0412126c87d119d01fe29084068023004403f8b45103a0934088803701220b0438a44d98246053a03fc24d00fe004401b81110212048c27440118022207c81d440d988a31bc55590b318d9004681d840d0022093402688c7109111b63798658881b1034008846d009a1d6c54a86f9182e258c5fa440d88da093403f83ef27162f64462907f010b481c0824011a0760214008846d009a10342cb88530ce217ec35188cf096e21dc5f6440d88da093428a8085168a11b4126804d081a1364629880489b34e2c0848453087a305c32c4085a07611b412681090222021403f83ef09b2145635b86b5009a233ca15860d124a460226cc4b30f46007428a892088db11b491086ef08da093426c8513a076231c35f44d988da013490f8a9509b22a54126844308da4c344188c0288db144c3b4804d243e11b4126851305f23e14430854085f322642ce88c705f111b6289804d049a044408483eb010a01fc236903a825f04bc09581f488db22642ce84af05f21e8c3a2846c8a27144c1f586ef809a487c354cf850ba702dc2e98b2f0b9e2fea2e9c5d3183115063548a2916d217345b54513809a487c1268111021212cc3d186ef0a2621842a044df89be11fa377c24d0222042425987a3009a487c20685131062150605b8bf11816) (q (ReplayFast.packedGroup 6 0x19cc22090f5002e0cec04b814d0f4e04543178631057e0bcc0908695078e253c2b684ac822b0044066934707a61b848ff888100f216b40b04097867619dc00883f10702079c0f28673088243d400b80970c5e18c415f8121064216ec89a92510f0a203c2b291af14aa045427c4097a086033400886770ce6110487a80970a6603e640c80f8812f4d1c00883f10702078c82190f50c3e128425b89a507a614c48678a55001a17c4903835b012d137625084b709ba12ca2adc7810ab6381a40cc5030b59201652b86cc8fff01e42d6c00b0cb90e4e33e816180f2002c2d6404186e2266c0dd81c91b3601749bc8041038609043d5839308be18d40b046ef8dde10f218fd0eb063d1fee3b382d88fef1bdc8b5430d861a1d4a3f9c5f3134a0a023a9c00b1f05141603c8f8289bb14c426e824681f303e405b45038a06307c61c850f1811140e2818c030a0a303a281c5030a123092111c2230b121d4a3efc00b0fbd1f7600587dc8c8718bc32147d78ee21f5a31ac60d0c69023e0f6808e8ebf15c43af47db843626023c4c017010626fa3bec017010626ca2f8c7170f1111ae2d7846a880717c4201421f843224520fdc1fb043d190e10c88d88c8319043218870828f250c141401d828e051400e470794aa1df438347c78c2222e409e44c5898a07d23dec7811b111eee1f88459086a0f0c12347b5819a08a23d9d1c3019a052a27dc0bd140113be27784fb183d1e4e1f8843f07a5069e24e81a68eff207c1f482808eef4d14278850b15e1124e7178f8909263e0a3b9c77308b90166823924300b1134e7428f851a8e09947c48e2f1d0a239c79c44199f063dec20c8f7109a6301a3b9c3e312191db613d80108ed3257c5f6475990ae1f023a5c33900211ce61f3845c8d7731942e78c6681130224008451384ea0042239c78f251d10e62898dbe81e303c494e43d79f9e3ff41eb8fe4873f09dc1cf43cd895a1cbc23f40f1859210e2076c47301da03c41e644398d7616042b0843886b31fac9d88a9486170c2c1ac47318dee3672397c7b5096d0bf609f8a8485a74aac44282d305f906ae5e78a8715d6303c0d58c028e5b27d45138a01147a06ac51841db83b6295207ccb3b166a28245a08f330a0a03e2394cbf9150a02dc50f8bcc8e434d7c24c47158d762e8a30bca070c2d0bce2b2851d05e51c467c4883111dd069e41781a68cd73c4c3354457a3b641fc22b46f185923214921456d8ada437c45b448397d2031e7bd84831eb101e603c80c68ddf03bc12142ab85562fb42ce8e27285610f2335c2ab17da19ac42446df919a1b0227bc8c121124a72186c71109ee0c3235dc2c90b0216345f782d48d6f4b848fd46aba6fe114a354c43707e11a961c982d88cbb3a1c7c582651a9102ae055930c86ab19741f841ef86220c4c1aa81ef03e919ae42b91fc80b32e8c11d866b00b210f234ad047078e44b232ec87d0cba117a207c299081d054e0a993248ce317e426544df8b2e137a336c005250d18d639e869523d1069e6f184dd034e18d2334c811230d0d560fa8355081918d64179116890b121480344fb983a13c4601448589f6123c24244fb90563f72277c635180e13bc604430d8e220c3427d4511954a2d4c0378a4289ef13ec27b85111625199e10092788ccb063427246358a0613dc6164617967a2cec5048b190c8e32d2098c13115cd1826379824c8bf31d843b38384890b12147ea45e98f1e153a2eac617218d170611e85430e3208f411d87b70a86003400787ba8b5b09b46e3459396ce472c5b04559801a4d922a5c43703d102a605488968a8b20dc0ec4537868a1fcc615452d92aa2bea021c87b0085149e77f800d261909b61368ad101722832151c2a30a4d145629090bc8a2737241ee8d008a030284332404384fa010a138c2711135118623087c889eb17cc1c8412d825a19e2274c2830721139e41387370f1e0bb2138c81904e113363a487da89571ac435c854e894312cc260825288ef20bc23b446d8cd23e1a0b8d1e502e106660078198884f44bc3b69112880b113420242558b4209548db4411882202fc05e8a0488232c0405c8a48880b112c75080cc876b020c9ee43a388223dda1c8c87b00850dfe5ae87b316a90d9e2a1825c825f04bc1804363889618e2196c42d048e0fc2194c08308a90bd61f2890c85bb1de42fc40199e860064717427381de467a136c0bf017a27f2130c0830199094e25984b7097e2202124c7811a31091e22f878f0dc50666006819900b9089e1368aae82e347b426641278d56156435240f78c4a1dc428040438016091c534800b0086020c09380f70df6182450884411ec205c459d8a0916664f9c05e8f8e82e3002c5c38a1516e602f4618879b10d2152c90a850b04922d02021c12702e2010c1308253151e089c89f859706c60e42130c17104a6049c021817104e62a3c0058261150d09ce2899186808705c41298171024e1824021913f146509863138f4682e3049c07b86fb167605c413985c100f60ca460a8acd14d202dc19682dd0902098474e8d250efe0dac3a392b326aa3b0c75f8e9109ea0bd2130c48107aa1e041308d5b1f6e12ac49e42738b8230545668a69167602dc16e827304c23a7216ecacd14d22cd40a68a63027e060471d836b165909ce60a8acd14d22cec05b83d509021e0413088b107d2) (ReplayFast.packedGroup 6 0x176227cc6a310ed139e6108c2509cb188c60144e183e64a0a26ec2af12da08a2269c78f07a1121e53e925107a5113e2ef89530a7d106e813928286b7163c1ad44078ae215a42fd43c7878e2dea202cc27075a28642b18836878f174435d43c18d9e43821a9c3b3287d0af615e8d1e815b02b41a9890f08190ef607686f087434eec41243938502476c7858cd0871f2244169432d969e2c745678b59065a2d5a1bfc591213d0b8637b82e086c7020c2af404d8ec2013212fca3904be1e321adc35b1d9e162c768435b8b1216142c18ed285eb1ddc17a4359a6be1f343db43558106159a196c6470b950c7e5a88b59159e0dfc5a7430d80163e1217acaf3185a13fc60442ef9ebe3e5479e80311c690b4e7af87811d1505ee169804102f64b6c81d42d382f6010482187f5207505ee0bd84b7048f03349c7904282f7010481d40fb97b60cea079c0f315d50356270840880c7002c20d8a188083005c020806304f603ec0b180d5048e05ec36a865882f7167417586c10e8a05ea06ac00b02c6010412283d50f660bbc03181630f6603ec1f3908f01aa12dc8e1881c82a3054473f85891eb9095e5dc8e8883573a243c08f5c82c7002c00b80fb00c60f9c339804104ea09ec0b1825723ca112c1ea85b5042a0b4c0d542f3a3ca247a0d5c24503560bbe1ac824885a70104122848107aa092212bd2290daa1674243894484a33a145728f5884971f1c11440fb80820ce4020806304ea03ec123824b022a0104031827501f6092c1ea8097048a002c3f58248849719cc87680cd02960dac17742478902010412283d5048d064e318862f089e0afa07dc041067218e41b18c9700c60104032861f064e0f54339934723fa064c12883330dc6117c381835f01f6092c0058358849730941258c1e84a309142408247801609220c9c193066606ae82180b70356140c06685330e5a02f46fa4193866647f49a3867304ea1b8c07c9043219e117c06681931ca6481c1144193896e12cc38f863482f715cc34688390ce104562ce869a81f3227444a406382f603e42ce80630d360ce4020406384a203e435886b50e6e1d142ce817b0082005c19987d5070207940f380630ece198431e835480c7005c03183850c1e0bd40c9406388be095c12382d122be018a07cc04106720cb4128932301f20944020817b0f66025c393824507aa0ccc87688a306f2033467c800b15862a747ac83a11036220c186831f05a60f9414040f982f61ecc08a832d008205ec3d98251012e0ccc876873f01f217b4179432d82f6094404b90ed1146033425b8e5326ca0412186c7811cf22a6c746430992f24b22179c40107f6507c371895e84af0b4419642518c7205ee02085f3002e05ec128867304ae0b96317838e84af17cc64b87f30f82314a128c5f304a218bc318871c84a317cc9a387f310ae314a0bdc0410be6005c0bd862f0c6219cc14083f111ea0e144d242499eb21e0474241e38492350a0edc1db1cfe38b442c8f3683b71e042ad8e8c82f7325c02085f323fa002c1b1867307e205ec0ed814d0cda410c0e2920b0e21076e64b91fd06662a541408225129105ee2f983f10882325c8fe83330fe6125c699825102f612b425f846710fa117c39290450a0905ee0ed817b0ec2078a128c4dd096e12cc82284bf0c6a117a0f1c3812086078c8f541db82f612748e4838080b7222427240418082016c2f7875680b70044020805b03b60ef439b86f30b3a005c1f881e190fa17a20edcc9700b61674361804100b6005c9a38856836b1b345b0405b8082187c0da825127161be444986d327c6016c8db88a30022076c4cd861680b7004412b804104a21be4369889327c61b541de83f105ca45d42028793041e053402d85a30a3610440f08b3485cb06d484780410df21b4c44982e484af010412886f90da6224c9f1938b17b2095c451874f096e4b6c177cc230209095e02082510df21b541de85290a3a0bbc12b881d0fc50bbe12881b50082224c3ea908f0df21b4c172d3e32716187c0ed90cf0c2d094631c81b58082005c1288011088219cc225804124524d1c1f88bd92536224c4d281db0a4e0f4c1798003001a003c02d838b240e08a41bc804b144606d41e087510a360bbc4028b60836b06d40a442518c5e094216bd17305ca0b5a179c81705b5084e190833a812f1d243d94041812e01043a281a7a3fa057c175419387f61eea0bdcc970392069c1b88531185605863078125080e4c3439181928083025c08a8327002201048478161026e4b6c17990ed06d61cfc729866926ca0fc4905801107e2084c0bd870685e7010431c4161812e01048478115002212dc31c90ed0e7e19a407cc3f107f61164109842f1a6a0c32020c097022a0cec0088379002e1104339867707e20fcc9a3804125b605841799045036a012c1e9816917b607d437580f885e74d1c0b092db00220dc43d38e53029a0f4c90591cf0ffe0e4a0b0c1c9034e1e9c1844041802219dc1f886730882025c08a833b060a0de464b934702c2010417980cd12b60e2c82283d3060605a446d800b003f007c26942f38cee004407c4041a68e325c1bc938f0a664c1c822804b00822f6c1e941618ea2012c1e986e10942473c43e845f208a1c9208ac44b1759025e3d986730cee00441f8809709ce085204bc67700220fc41c081e52086))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc2b4856300ca47bc006800f00a2015c95887a7026e10f481982070b8901960d2859d0b3e19cc318808302c615a42b0806503ca079c84b934f033e12dc8d8855308aa10f4947820704a5067e041800b152a28c460180bd1b890196032838081fb0e2c3f440658b2e16742cf86730106058c0d280650016020c25b938f1b8a12dc25980830ac206ac4b190b5251e1304222843718a6070c0cf4065834a165c2ce859f0c62020c0b18065035a002c5fa8a31184a300c05e896301fa42d43cd844510d2485460f41ad80162a520d5cbf1017a28aa097c1ef025d069600581a50106165c2cf81631726097c59741a58b2e167c0058b930106058c0d283390502089414e87290106158487a820f07ee46dc24c81bb07e906960d2808311d906962cb859d0106167c0668245038a159a0cac285072105ee041817a830f208c11b414987aa002c6728a5a826f424c094c32908a5048e22f880f0ade08cc67b407d80220e4202dc07d002100fe01f90e9032a016c008820b0226020c0a4862d06de075a02dd0e90022082c0ca811301c21f34041805b06de0da431c828e80b743a4008820b032a044c073812926be03840918137030e016c1af80830ea60a645b48ad105ba2d920cac18b21d1061e09191b71675048e01f820b21d2072423c8107024643a41af93b1039200fc105847901ce065424e8137064e020c0c38335211229a40d28b7f171649745c241a586be13b459d8aa1035a056c56a4195810606520c3c03f041643a40e4847901ce4ec41af81230106061c0cac44d0a2e148c18f4187807e43a40e481492762082c23c87a7094e43bc0918083211e0cec8a7801104160d6407380e5010603d4196881307a60e4a0a2c1c702ed048e0ca8123030e062c0e88144830f0f5401f81871ab240ea0cac18707aa00fc1058d5908f2041c81d41878022048c24083d5007e082c04180f5030e101c42985ff0dee06941e0814508f2052407280e7106e453c0ca82a8834b0f54041801109be0c220a2c011007e082c0a2862d0226062c1c041878022002c5c9412387aa00fc1058083001643a40a68011029e41140e28123071e1f342028a191726061c32a417985261864227403f806e00ec105832502f20cd41ac826b02f2082c1c081a5007600dc9af846917fa1f34001803f1dfe0ac450c403f806e082c192803b02f20cd41ac85b3029a069401f80f503560f541f886f7072506ae2d9814d006e00ec234820b07020d7c19281a526be2ff401f81ab0416020c45e91b7049e145ca12831e835700ec01b836282f3069401d8a19064a06942d9803b041600dc089935f08d22ff43e6803f000a000c04180f5106e05e49858f2714aa2aa40058415029a0cec240848703550c960d2803700761f34002924b003a0c948c98564864b082c874836b0b6d069601b8083034a492c00e82eb918e0baa0d2c5d9010616cc19d8639029a001401b803b0f9a4d7c105846917fa00fc003808321d20dac3a2873f211e06941b38a7d064a1b6c986882907991766041803f006e00ec2d9935f041611a45fe8003029a061c3048c5302aa1f5420086aa8ba3492c35f801c8b6700ec01b808321da18e410585b306d216de1c78a188b6743b40418639055d127624e927a870720f4373427b8022044413d8382883f107c81243b387661b7a20fc41f19c23f6a2d6c0930721107e20f841d1bf1132e84484cb0ff64a722c8d3131a8d0cc6248841d0661163e22f83131109162e921844101d9162633985b487eb14b46e243d787ea0f5a2c2c317047909966c48d0104ca37222c1c05d0f550e3e234811301ca05e21a8caa71ebd090e07187ce83c7492c00e407780ee41a497d401d86a2091404180f5048609dc94a801d0b2e18dc31c8f0b07aa0f94876814d0902002c54e81e2803b0d44121838f252a11a49af820b17fa07d407080e30b0643b40318f31003a23bc97b4583871e090c9af8469041607d407087cd06a24a5413b824501ea05342c1836307aa0f941c9c48107820e4a2c1c083089a3c2c2b2c2931431090e1c780830aca1004105833304851596140838f08d24d7c10583330aca07d22b8c45f062e23721c7c571071d15e64488f868ae3062c1a8438f821e0e021a8d0e906a20e3c1f483d5048a15c21c7c351071e020c2bc924b0f9a0dac7858655052228622bcc351071e11a4041880b0416492c3e68f0b0a8a28621c7c351048a0e3c1ea905b0ae3002c12443938016078a1c7c35104ee492c1c7836b01063c2c3e4865504590aa61ae834105510e3e041924b0caa0e3c0418453072608b21c7c20b088e11ac041924b0caa4474122800b152a296c1c743098016296a0f1c1e312f20c242ee456d8eba4eca1c6c7b90a610346068867c85630ac419f845e81a316cc06842438f9a0e3209dc13b048616e43b4438d8e420a02056c311015a07d2113c083158e020c1134351a1d20d4414080610b760e841058497156a0864122838d0acf002c5c98248871b0f8c1c64565811e2862124ca9504910d4607a800b06a10e3601e8107010621542298565071a0b220cfc4a10966067c25b43a1889a4be20d5c5c30356078c544878105ce3d52154c3a1055115962bc8a768abf1d8c1cc9178833f149c0cf454981c6039c2a490b88ab7110c9bf45338a4242e2293c4bf0b6e1a443714503a73e) (ReplayFast.packedGroup 6 0x1f648dd867f0b92008c06d93fc815302a470841a989220ff20c7c60522f106160058e8905723e42081c7610205056615a873b0fed03261b7801d1202485c008817702b22cc45758a8701920cd40c28caf04d50616598800b1c66352c588840700ea24e40c28bf082b30dbc0669217003a16fc1b783791662302c58885cf016e0cd449c855f0b81032600e801106d6097c793889f0f9208b200eca87019243b4227801d21da2bac193820b02b20e041b5835f21da2f8c0c0818f029a10540d480b526060e8c3ef401d867202dc229801d085a302a229c20103f22c12216c327001630242168bf0803b0ce41938089003a1a746058c090d96415c452886b27cd113e1998bce885b23f42e6856c81930ccc5e790ed019227dc0058a5f019a222a064c339016e302c0058a2d0192302450f93e70c6608944348b950f3643b48ed8aeb180202e461840c9945a002c1079175117a2bac066814d080e0322137c6ff0bd609ba215c611084f007c31d441d864e1bf220ccb11166110565438407827e300a16dc01104bd076619f82db03b1101694e908922590ff62478e50870f44c474a43218b4e0c821bac3e9167d0cae37b855080273e4c7198f091e76004c7ae42ed80160caa14ec3011042003c1de842c842f19449cc414185da1172023c047004e161c2d383dd0a0501161228aa300e601d44fb40318cea1a12009c495070e1a040118119042e00c40a0829d12f6004c0b788150ede1fc4022855d265a06041ba409d885e431a022c045013a1dea1bac375114e4dea1bfc7a108b6124480b408b8112022a009c37f00250f6e6f58a028737161c1cd407787b6012403b43d1862a1eda15eccfb057a34aa1e6c0111a210ef68a69300872f19dc46b41ef843607ba1c1c10d11d103561cb8382815f02bc06a43a584f633aa1d1c083056106f62cc81bc8727184c8864357892e0a12155cf1305550ba610282e88617074418542ed8c9e04a2148d04501990376148829501ba02a2158c01f261d08a658c8acd14d22cf459d864703f222fa111c6770ead079e105801114aa1f349af825c83ab120443241bb83ce49220a9c53f0721052e9a38c970c761f6c30780f105921bba0a3c5a7044503e60a380f90c624a2c33b82810ce608d41d5800500060e14041814b01da3bc20a5d207027b075411440f9827a14a4291873d0e921d0c0a38631010603e209ed0ed0cee0e140a3813d01061f5422a80ed0c62052c90382290e8a133415888ad0501052e84b8280827b19cc0a383850c6218bc10f813d02960bb209ec5430b7208cc38c813d0ed5052e41782b0828f020c0a580410c5e19dc00b814702a61cdc25585430235054e041814b00820ab40a941478882020c0208677002e0fc402181470ce616ec2da41538106052c020918b02961cbc25b8083008219dc0dd414b829614ec1ab83850882054c98a800b0831052e1c98631070a18bc04180170ce6087c0a5854f0a8608cc39f8719091208a20a5c82f09621d240a543938cee0fac140438581060c8a194c41d07450c960e29042818f031c7c1432184b241bc8fd41cd85e611ea09ac7c9026a073218fce2f09223e0a16ec03d27810b4e1698b8909fa2d9a169c4f109e50866262845e81c70b4c04480e304310b4e16e8089003e078c07180830112113409d82d30c6e183c22188290e7e0de41b587cd06ce2954382413b85a6022404190e90276167c1d288c9283e4f0c1fd882903160c7c258836f12be078c53b911908fd0c7e071831e8433078c142413b85a643a40c584b681c7022409d85f5003a038c13e413b8112020c3ab839081c7020c1fd82d30afe1d3c2d882190b2e0224041854f0642469c09d83e9001a038c2668ef7263e1e9a190c597043215fc330845f01061b5c420913e863f02240ca43098f56048c90b87cc85bb02241c842d3841645c2097c693025d065e3e88acc82471d842a1858481db18bc3188083002e19cc09185f901da0b248ed83bd0b16216c119819706d6109a158c4ad1e2212c2156c74906f90aa63068712853b125445a429b82d203c214cd38f0e920552149c1bf0a960b02147c38509a5094e02e8cae846f10bc1f841ef8c0a15ea0f2c6ad0dd9075e0388a0c839307247e18f57083a3dca0e4c97305a5071e2b58563187e23420cfcac303b5046e13f801081b7046c01185a520ca20fc3208871077e11941fe80db0855058e6a98d510e56355207cc45d08aa193c00b874d0e9e18bc066851d070a0ef43a6862f064203e4125401f8b3e007c0cf804102c63a8c22e419f90f6071c0b1801f033e11642ce8597012e072421788a310b5072622c92430e7206520e3c5970b3a058c00f8ed911c106ee40e8194803f007c0b181a5a11e43a200fd181041606942cf859d0b2e158400f8bd92716492c22f80110daa06ec121855a8377007c2cb859d17b24e2c22f86d52496004410581a50b3e15840dd85c304be46dc01f84b7055906ee12183d0803f165c2ce859f02c6069410581bb0666004418285610016071c22183f10c72090c1e988a317b605a484490eb0f9a05dc00f829a838f002c3f58b930666097c01f84b716a506ee19d824503c6042445984b7016e002c3f58f850492173461041a582c6470a0cfc63902c7165c2ce806500162382032c0830b3e058c0d2879d06660694041859f02c6)) (q (ReplayFast.packedGroup 6 0xf8c030844107ca0f9c02180830716010404686c50cf102368b2904506ae03ea030c3e707ca0652021c08300861fd41928043811a061c041801700860f940a186788087061c3af808d0106010c84984450fcd010e0c3875f011a020c00b8141025204b493684370bc6416c0e380430dee1c3c29f84b709661c3462381c08087010c0ba80610ec22312046c08d0106256a046c1f90106005c0f7809d017e176c2f183e50cea4c6c0de84d124fa06bc22f84450a5e1c3443c852b098e121459a84ef011902760f781f9030e0984115800b08823bfc04e929b03ca2f7c0419043271e074c75588e4845707bc525821d830e19e20fcc3e310a907be041838a838f00d45f5409d8a4202720d7c7610daa134a0c1c2cf052905d62f180bf00861bf43d287148267343467d82b91a0504ae028843c817f02fc005812b0cee179c2f99081207504ae33b903b1c5e19dc7c38083048a0a947428f5906624e3c7c140bf8cee020c05f903a81a3014416040cf90f604a205fc1c523a208b2034c0690016020c59e917516821dc41278639002243d48228ccb088e0d7c5968b330e160d0c3228453163243c436387cd1672157c16a845e80d301a41158b39019e02fc58c40cf959a2ce427f8083167a189c005820f01ca43d40088113089a111c7c382430abe2cbc599853d051a423c3ad937707ad02fe6358acd030613fc05f8a6903f206bc3d78835130e111c59940699682020c59e86230c72138a00ad0ed00d203443a387450d1e0dac9d587b1002a0bfc6c3820b0b6d01a606880690e8e1d1404482ff019d034634780d1043a1d1c3a281c7250601a40958089064605d409980111d322b8450c413386660042095c68f01a24a0c0ca813302ea0c441b5837902560cfc08241338d1e0344941873b026606541b5858e82670044216868f01a24a0c0ba831308c9034639d80d1104605d2068c7450d660874347873b0e8e01a409983010dda1b941ea86570c0a07bc00580d1077a0c0c1f8829d225a0c140a8835d0d2e0c84176430380d20c043a593f086031a3c23886f700220e0a14ec301001e20849ad9061043a0fc43c7854f053a42dc30e41338d1e1d142d082ff02660c040038c3a82671a3c90786c082571a3c181812b1c3603a419140d1826643ac0e680d108f901a639d874500d21acc0ba8823045a07be3478347260a00540f7406980d205d61b5928880d301a4216831306360eb42cc8174875b01a4216831b06261d141d682ff01061a840ba43ad8d1e1b043a380cf86d61ec2034c745075a0c8c34780690ac6033c18180151819033e1a38a1880d31d141d682ff06461d1c34786c100d21ec41a380ce875b1a3c3a283ad0d720dac181801503de08b21d6c3ed01061a3c1d980e707590fb634780e5075b082c1b5840c85ff1a3c1b582ff07da10b439d858f075a0c6c0ba43ed8e8e168434783ed043a195c4c143ad87da1a3c1b58303000e168439d83e9075a1ad442143ed8d1e0dac18180070b421cec10e85a90b1e0eac33c83ed09e911e61f4819488e317d49414465863609fa22dc083002e16a222ac04b1dfd0c7613f84710509004e18e801288a70c74300444f863a1e1a216c73b08bd071615281c52075106e33a845882eb046c274402f805e05d473f402f806600bc71644158cee175a203c4490b7209042ac82fa880714446a34383872217d40ca437f801618a20d4c7a106fe06a4725415d8ef2230c0ae41e5830e1acc041801703c906360c6912509d6147c9674187830e0e0c33989250e6e1674379895687070e0c00881870086190c33b86730b3a020c1c5863b0c1a101a1c1c1870706207c1fe43838106256c1c58673030e0ff401a83830d4a100c02087e887fb19dc3398281050a087c3068924830f020c33980cd0cee0e2c0c383fd18a62f6426987e90b861e444628b11165d101e14288c500850ff60c380830cee010438041878106256c1c58677019a19cc00b803d0b3e4ddc40982a90df2081c0c388da8383070429843a98b32240a149c1b7052501362cc83a1080201342458c7c815f1cdc2ba845e80ff02bc03f84c303e90e86339941e863b002c6614319a38e04ec9bb4309863a0c6402142e9944a302c3158c3c85ab1d8c5d0884a856b14fc70042018a4a45d435f41dd83ba133a0cbc327231505be81583f0818b0ba498f40639732082c54580e5006e018c062820b01ca492c00881130702157c862815b8702505c9e180db80ba24e2062c20b01ca492c00881130702157c86280370106000c062893905aa29ac00583a306d6036c135819681b7344471a90d1049d00de26c80370076044a031ca8b01b6018c04186390016055e2738f8680c70394041918121d20dac0ab869d00c643b404190cd21d20dac8c080e50416044c12181e30abe29ac06483090afa150c22f93c30c7e00f457785cb183e11341d080490f89055e874836b23020394041815700c702240088513075200748ed82d514d60e8c0314157a1da020c86690e906d64604072820b0226090c2af8a6b0192150c313815b02ae11341d0885508361f120adc00b0106078c7ca81970eae223a0abcc3f0e8a1f241ae82d902de18fc0ab8c1e81b7002c7174049810609ec0f185fe804708040ad86c90eea1fb425e91bb10ce218c02488a1106a056c3648201097a14d43ba923109ae) (q (ReplayFast.packedGroup 6 0x17c293821905260d3493388ff06e103ee52c872880d304240f1801304160ccc02485bf0502023c08982250672002c4608a590e5202944ff8339066643d41cc885f104e150c371404980260e8c02483a5021a4bca024d0e903c60ce40058f85010601243508684802708b4084800b0416020c30f8185080218e4876824300260cd4016824116624df403482288027020c08481850c7243a43a290ed07f61d5c00585d304ae03ec0c5937714ee4eac5c98012830b078c19c808305d504ae1d183350666020c2ff85d3001606147a7405780ae04aa048c6b7115d022e04580908353010c7c1410f821e2fd2088c4fb15d50426086903b010618e48768109022222cc0d4808915ee133487441a981060fec0448af70c7243b40a683a300224604874820b24920dac28991010e924df40d4800b173247545f341b180c20fc20d2d0771dd905c614d88c082df21742de8409164e2ab40fa40f795d6303c6058c0701ee28b2022caa3008a075c537415d8ad6158c0ba4153902205d2077c15301de0fa42cd928b02dd054e077887b01de0fa48c0845c827303bc1f4815281df03bc82d82af0b360fa409c817510220eac077800520b605c209cc0ef07d2166c1d5800920b61bd40d2875f02ba19d409c83bb1431069619c83e90b360e7c07783ab000a416c1ba885308ae15920c3ce310d3d05c67088a1881df05c40c383e90b360eac00480ef0cc20e9c33b8ef902a64954351860f0faa0eda0c3c3e90b360eac00480ef0cc2000c2d7927d02ea1b542978ef882e30fa420a86f5030d054e2cd928b182503be33b83fa81d7009403b404385a62d940218b82813f164c8e98b890a1e2dda04bc4230c1a180c31c82b107c62aec40f88c907d2025c0cc81a502e211643b98429248607b407580ef105224242b881b1001643b4588826d1b8e34046d28dc31b923704207809f02a506c655d84230c1a0f8c464924301de063e2b8877e82e30694211857707f618e41588abb103e007c0b8818f0362231c0f141b1824622aa0b8c42307f618e415888c9003e025c0cc84430aee207c1f4818f0efe2c44874836b0e8a05c49af88290e09069640f8478833b20443c783f0812f069404b419988963a8a0c3c6770849025e04b8638830717e409c41758bfa02fc2fb417181060c6431c416f817e0e420aec6510002020c00b815d0a7e176c05f816f05ae186437a8733030505be19a815d800217bc05f80830b59000632880010106005c8b2839700ca0164267815d268e1aba000c651000245920aed1650ca20574000c56b0ac615cc308888d000206ec16b415d8106005c02c839700ca07720a9c82d077d052e940838e81cb04fc283815c812b007c0a5405985ca06c2016c09502e20914008802d06f205bc0c380590ec624e406d800327861f3410b4059830e09140b8802d06f201640b78011033205d48b2845906b2157c072815308bd05d60cc828717b205d406d834d05f50666129819d0a7d061e1228171005a0de40b7818700160fdc2aa908f03320ba47c341998aaa43b47608741234a066449c405982de411c02c885a82df05bc87685c0833b07b40f5876301520b620c3c34b05e2036a0b8c24502e20b6a0bac6f927162f64203417186fa0e041059043048a088c1228095195e4a441574095848a0044135405980b20dac04a82c902df08f43db91f90891025630d8095069e036a016c24500f9009e0168027006633ea087c10f05fa29720adc9390abe08ea0a9c76102461eac001815a8293060414482c6828701e49a389a8822f3d7c7e18f56821f04fc574410387ca17fa07dc0111a95032e05f8280811b41ec58840498016032c04685ab04f6020c094843501f628fc52d804921da15e2024c08d009204a432d80fb086a032c13d808314b609ac19640fb809203ec0a14049822e040c02480fb021e02342d5827b0252196ca14814903c608820a4c23f060e000c9e182b28207020c081404981f61d9c20e80fb0092460208bc27b011a0d5201bc14d040a00da065c08d04f6020c25d8b3f022e0cac4018b3f0252194c065411784f6020c59f84bb0ece045a0a1c27b03c609f208ec4810b46146a08bc1e30df9023604680fb81060cac8c0408da30208341c0827b0b56111c106808303c61554046835301ca1ff407d82c3287e0b1408183c100161d9c07a81170396062c53b8a9500c61e5c0e7889102e235347458a1b1dd10236041820d04f612ec59f808d0dee078a08bc27b079e0b7c235931f0485040e3b3842481f7002c52d814903d206e412140cb8b561d9c25d826f022d02362aa87f908e9006e1c9801a808714245c0403b811a03ec01d8187033a02fc041875f008502360658083011a0346948805301a102360c3803b017e03ec041801724da4e2c3af864b0d5e4884327811d04ea197c3f483d5011903ee01d80bf030e2542065c26900750236005808c80870e2c117403b8086061c04180170716256c0ba816f037a176c2f1905b0bde13440a9870d0ade04a41c887610206145428081430dee10f406581f1007630cc170852b01f506f610e816f82ea010c04180170c96193433a938b02821abc00883f10b4205ba0bac083019a0ed48214143887a490c13941038106005c3b0810308c103ee05f8477090a09ac1a08b52813b0c7c7ac408d88da14e2030c083019a) (ReplayFast.packedGroup 6 0xd1403c85310ea5001e020800500ca167c98880830f69001603280010082167c07c83af010e032c11284410c5e00142058007000639ec04180cd002e0ce4199844b0ce6087c44a8ec126ca04f4005823305b216d40f689490516013c249406580ca044422e80c70b3a18e42cf8041012d031e87a80c70c72019404bc5570002025c00990ed022a03e40a6800b019a2a542088dc4822b004c22e4097802600048a580f90faa1172000c00b000204648ba8117012e04443ad812b0266452c091814d022a2a52099c0010faa0462095c11900021f5408b809702221d6c0058093000204648ba914b029a19643798a951726100a091c0cd012601c41e384111a15046631c8117822e025c08c411780020fdc091887d0ce643d44af8426812f0664000c00102221174032c09700810006032800b0cbe088c0888011022e0f5402083e3000204ac07d8f8b1d0e35243b28f6682570044088800b162204ac09d4117822e04cc09dc02d067504ce0088223022e0464088800b02570c5c43e8427070a43b404782648233088c588811780220444032800b1f06351c07d804480cb0444123806480eb21f4213406580ea019430340758e7a18c43178111002e0e8403a8212822301a400940758c6218bc27c40738132431c34140718a2201c403a807313f101c6507807114e1031e3a2863b0c161d1414381a6813305cc194811680bf026421c805f05420f2a056c6fb1d0a01043f0404d849e3e1a014c6770549008602680ad055e1c9c32f85990dee1d1c00a873b0d06054c1ea80210052044406381190c0609c43df8e7e82331cec4088083002e19d41d440c79ebe372c79e8e351d163e3408c8595034500867c3876d00421bdc2518747018e1cec408868321da1c9c04180170cbe1f74138860309560532088c481250a120a056c6f70061013608880ad008201347c241118cee3e12056c0ef1f0901060348040815712040a781d48153343c24a8d2c80d3460487480830802082c0348155011204ac0f1800b02221d24099935f015a044c2218097015202ac41d81b4826705543a4844d010601a4044812b03c6002c088813b0632032441d8c1f15de2cd4285865c8257231c041866a8223020c8c090e902221d143984111a302020c04481e30ead04368ec9218811f044459b808e81f703ec87684ed236e2d042848b3a81f703eca058b3a81f7142c56640b1816206ca079cd791b9a12546df408d848a0232073c00b1f0e09ac12740d58ae60b44290409b8b06026a023c259008d03460f583d080530354014405b80b6034200ac0151921038e54e819e81b706fc13340ad848a079a054c74501c5029626584c8813715f41b340998016095a047c0b9145901660c3866f165d010e0668dca804f0cd4016400180020102004c50108b10006077881f00120f8c04b865f0ce61e24000802707220164021833b03260afc1f9830f0472092a021c0ef103e009c021839080b303bc0048097103e009c1c883850087010c20c40278012025c40f80270012025c04180ef103e002c1408043070a43b4575888b1459010e00480970106244c306887d062e010c1c5893511b9010e2cf86068003002404b865f0f1219cc077881f00020164489860d111a065419c84490831002604d859f074e420440f800b0012010c1d188f2808711740a080f907fa0852004c09b04c6167c1d580031e220e9c84080ef014a05040478215103e03bc005809901de167c84083a71e220eac001809b05ee029422e800104c6023c0af869d0012187c1ca84f7035e07845888703141a2d9c5b6804304060ee4286866515d50296094808301ce029435a824d035e0aaa052c083001615047c2409b813611742cf9081103e0d5204dc0ef103e002c04c859f103e03bc8408f110756001400480a5072a020c005809b1182032c0228d46813719cc094842900160f246e28e2f1ee2097c7428f89013622ec3e1906715820ffc783860303060a5a052c6730b3e0eac0048003025203bc40f82c923b61844052828f0b760aa2052c00b013329645f8408f801643b43a280f2808728345b38b6d00862d941018709077101b609982bd05760adc6ae40698106470a02fce7f1a320f7474440338c2a186429f4027817e0a12010c0270fde34840108d8e805700cc6ee802b1d5100ce019848c805320f46c780291c1501268698809029100e643d844d0027004c024803900be04ac19d405f8072004c02f80a5020e012419d806924e62ea41b940698026017c1d18107041600e4024833b015a00441cc80830bfe029410d800b01ea0d3477781f502ca0c540b4803d1622093c0be8aa91a9a3a2c4be85c3087500e610580490022004c1d1805f020e029400586e5066a00b41c0803f073209e403481eb01b649cc1b48eef00721bdc379809908a100e6008800b01062cbc5348b3d159a2d043128d4d1d1638d479e8f9500da00e4852813f24ee49c2034c01103b20b04121815a80bf012400880130746002c10582af08d24d7c3e680a9067e15145fe816706ce0ad4588845080930ce419980130016082c04180490b7e04240f18281011e044c02f844721ea09548db835f1726072c3a393210a2e0d8202fc01307460a9403480490b7e0424140801304160ccc0478113014a27fc0f182250672002c1cc818b10be209c2a189a301f6)))) (q (q (ReplayFast.packedGroup 6 0xe42011cf911a9a3ba40238f5e802b03bc084825f021203bc018806907c6008c0128029010600cc7628387002a2cf43318e84806703bc186803100d2008c0778109004a020c0198d6f0dd21bec00a8591167900ce08480ef006201a41f18023004a00a404180f505ce3fbc37486fb002a2cf43318f64805303d41ec402580620f8c03480ef021203d41ec8031004603bc03483e3004a1bec00a8109010603d41ad825f167a16440058f851eca03ac7424025864e285a011c5a1006201a4011902b2075008e07a810901de00c403483e307b2110c01181250459008e07a810901de00c403483e320b21294019849f090200a419383d50072097c505804300163e147428d471eca0e247b88211004a0a9c20b807706da1894113802318f5010e876931505e900ce6b48e4b202640547f489311f0500c6009802981de04240ca40278c921eb40ef401b8ef2360200ac08903c5003620f8699124d00161be90e9001a17bc19a8027003603bc00a800509662084014804300661f24018404380020aca014c00d286a0c2a00ac0ef0036009c0d6400d800203bc00d83c100260e9419a8339004e1b9402c800d005212cc41082a300da00cc3e4833d009e01440298043002a38ea029cd5f057234b2028cd1b05723542027cd131aea354c021d32d20e2010a006c51923820ae4054800c8053002c0098027003603bc0148a950009010e9388163024d009e01390430299009e1be8027028a00c600082ae804f00a41be8339003603bc397802121d20cd425691b700021bd40e885bf08ba11641f2802710ea490c5e78b95181628b459887e51811009e290843106c9008619284628037001c1be40158572343a006cd210572358a003c00700020a92003c6f70b32001c0588174800f00543a391b70036001c00680cd0b7e03bc22c800b0041006e00a8747000e003406680ef0882056413b91db00023b64341801c802b001c37b8599002a1af41b8868d0d161a2422f800b0036196c29b843f0a62141200dc5990dee1af4345868908be003420d85990dee1af434580070d12117c00586bf036600340668001089646dc0ac80ef0a2e09dc00d80f6801b001c37b8599010609ec0ac827707ca110c00686bd0d7e209c3aa88cd06f20ccc3e6937d048629dc0b6400d888603bc0418159048a0f540008747001a15cc005807304a1003622183e5010605642f0808302b21bdc941874701de00041bc801d06660dac006800b00e500363a380ef01060564122827b0dee16640038001001a11a49af811310ea038406a888908ce05ba006c243090229dc0c58107095e009c07481310019009e240816b08ce01fc006c00b0391001e003800d0396000481d400d8dee43b48228207000e1afc2549193000204d415940078dee410c876800700620562003c001038a02fc37b90ed0b321af434686bf027212ba002c00d183e009c57780051462009c0a68a8b04d22cd40088c21001601bc0038d4103420622002cc21004e28c41af800506d6010c0bf8c2480872c3c2a39102800b2bbc5f38c210ef20d7c0c08004804f081c0219043151600340138c21009e0dbc0288c250a12300a028c06f0ef212d4601404f840e013c1af836f249230845be809f2205013e1bd83391669009e006879116ee009c8c54041864e16b2006c00d184a0104610800d0c72139c6018a8b03fe083c00580bd0fae4924027809300e23532027c43f18210106020820f00871e44862802d141d01060068a8b1842010446981ff184a1dc4021804f15fa10fc5848c030c8a03640fb404f841e4924545804111a6010c610800d184a07fc5698c030c4602f43cf404398422a2c0068041184a234c0ff9405166a02e431287d70f3e304421f8bf4808321ec0a6800d1842010c528800b0081010e19c814d1516001c59a40418002139471a40078016001a006c87b0002300c8ba8c21001610443138042800f01bc1e6400590e6300a000c00521da10ac00290ed192e4d1c02780650106005c00080070b3e0aa422d810526ee0e2c0c74007800e02dc00290ed192e4d1c02b800b0082000403280bf010609140288325001a171c1bf91ef00be2e3c0294051808200148768c9700ca020c0008051020a256c1c592f50fd2032a029c1ab0f79014600290ed268e0104000806500a2041405f8083208603f406585c302e20a4a028c007016e00148768c97268e015c0008065017e002c0a880410336020c12280e303b606ac5c780f31e1a3a3414c829f0181013e028804f008201940418ef080a30b24308800521da109a027c0650b3e00148769311126a0412006c04f00ca003400080cb04620212027c05100a60014027820907c207d43e581c309b9013e032800521da109c307804e80af019404180170eb247f2027c67300ae04a2003c3390001001600280650002001c07c80830c6218bc00b80970ce602ba003c0050002019404180cd000e013c13a90970252476c042404f80ca000406580050666001c33980950251001e000833300ca0014041801707ee4d1c003859f103e356415483370195001e00580650106000464b8333088a43d41b88161019a0014003883117e1001e0328001017e4d1c2228083019a00145c9933f011e0b2a002c0650002112c1998339000a01042cf83e3192e244c988934710fa1b8c179800706e2) (ReplayFast.packedGroup 6 0x21ec19383f70006006c0058013150e01145208bb103fe44cc3cc87950f5220d48ce86491c2e3162009ca85000628ac00f887b066a0c9c1fb84450036002c182801303fe008c4968929016e2c74012806700d600743ca88350c9226141fc8026803b02f400e402786ee434c42681df0f5a20cc40092410fa6113c08f8782804b07fc08087990f2a1ea48698835233a009a011c1ff003e11141fb801310f60cd4193801b0006024c005806f02021e643ca87a921a6008c58882250b02077c8ce91e5176d008e00280ef02ba35346a18421082634048638d44803f000c00f801b0081007e011801f2316410c103800506d200948b2865102ba03741164025821640ea011c01f040e431200fc01f066a006c00580030126016469f401f97f2006c00f8aff0006280c101800b07b6008c52e401f950a02dc00f81fd0036002c001805900474f9c434879b0219007e0018a2a803b002c00980fe80370074041801b003e0a44011401f8036007c8db84ed21ea0d7c05f80050cf2193c8b28083001628ac5f88ae90176004c0fd818117c1006e00f91b721ea02fc00286790c9e459400d9045026e08040e584d51bda028a011c00b07e9008601780210736244476f4021805e3b740a38e7e803f020c05f80050259007605f8005010619e409690ed0cbe1df4002808300161a1c0a6852d019a043c6bc401b817e00140419249041e04b200cc00308b900563538128801f005c4b291252521003631c8005801a110400286770106005c000862f0c6216b4076800f0ec2048418e400f80020034002864f12be0df2002c001001a193c002800f1d7610f2007c60f084d0036041800f048e003c006800100fa0054067801f000201f433b811b00324c44339894f0ec201540418017010e066437d8197220a14c404081911d7602ca00cc0010559003e0068011002a002c00740158cee000413f86730c1e362c99284270e2e08d418e400f801a000433b827f002a00740cc808700aa091400f881f0036001404180170cbe1b340078019028603e432187eb180500760418001274d0066015801880370f5400a400d80020e4405f800c80333e2c7b389111eb5005600080ce8027035c06c8bb2801f00048c54005800200141be400d80020a12002c67700020034002800f050623041f189a4801f0f9c94791e708e500360028673001a257c03a400d800219dc8428083002e1b7437086d9097e0b342c484270c2200341418ebb0149003636e8083002e16242138611000219dc37083e701e209fa002c0110049000e00581091a8e4604105800d000a0054084832700260fc48748003001e002c1b5814b0159000e0848015000a004c1f884430416006c083855f033a008412183d300320dac00188ff0982119c1ce400380160b0c001801500c62a54990809c8033042408380130886005400283f10042157c0ce800b0586006c00e801900c50086403820b036e012c01040198416006400d80030052005401c810904860dc41e984a1232601cc24d838c8043030c92380c52259003e006801b003a003c001800500520054084808306ae0cec0058ba3049e0c147af8f9101223ba200dc32502ed003600780050416005401c81090f9a0d8c00683f123020d5c01f400d8416042408980e108d24d7c5fe80190f9a000c0028029002a006c493840b08121524010800d09d2107c26d84048043464c61f90e90e8e1882006c20b0212044c070801908d24d7c5fe84090f9a000c014801503c6235419d83df001a422200dc20b0072042400d8362803b120400780030052005408480830ba21afc005824f06a1006600c90e88037001400a83f0803346041af820b0212006408980d308d24d7c5fe87cd001e000c01c800b150e006c05b8b6700422c7c9f3836b06de218c5a4804915d5006e105810900321f3408980030052020c00e81e3232620dc50c40198032004c22190e90106032400d4021950e002c0418b3d16ce093c3338b5e803343a4543800b0316042400c401b950e002c01c80831802302460582e90ccd003e002810904bd000e0848015249646040098005041643141f8904716222cc48c080030de6082c084800f022614cc00a8029124d003e8c0924b000a082c8628109002a004c1f890471622020c59e83b108860e041938039001e006c05a8b1116622cec53480fb01ca1d4c0e58acc801f000c92580050416431408480152302004c1f890470d6a003a00dc083167a00e4601806314e22dbc5bb80fb0c8e037c00d400f800a2c4492586e500520054084808301ea002c127802280074604925800504164314084801500260fc48238b11007e110c37c91190da23bfc22a8003001e02ac1978b34800b002c01080052302004c018818b07aa001c10590c5002a00b412440318042460400984430416042404181130f9a03840bc8104804300cc0108007230100860418031020600dc02191e5020e07cc1058029002a04242a68047004212cc25b832f08fe03a428e831501cd011e0188109072100de04180310bfe110c08181f31e4e13840198107218e00dc8f28043867601ec37d4037806e082c0148015023a300c005846c8067020c01885ff07aa3c9c1058029002a042407a935f02261f3485c8307124e002c7718f591a8e12e474240318212460400381e2805300048c040258002)) (q (ReplayFast.packedGroup 4 0xd248c98072802f11bc81687a2802b000400f81cb00060c9404e90ed02ad002602d8022800f0004001801f03960c940038ac3096e300c04c8ba1001200541ea81b7037e066c00b873500e610cc876819b000204bc27382ee802f00040038ac3096e300c1f2809907aa09142f685e101c6073400b902d025d0056004801f001f072c8db80188013007c1928003000e000400480bf03962b0c0db81bf096e0f846018129013210cc217825b0582296c0d2826b16a5002605f801f064a000c0e58007158606dc0df80010bde05ec2f28c030132029c5d083ef088217544448125105e026c22f833b0b1a0c24016400381de003c1f5801f039646dc001801f037e00f4015880d00520a0400783e3003e06fc0158001002a19e40044015805e19ea001c01f21da0004001804d003e06dc0df8b1100ba2c4401e8029004a00ac05083150119000e007800117be007c225803d21da072c0df8027005200cc0158003014245cc0688b110351003e000800f002a0062007d3db003d000e001800e802f005c17c400980060022019c00305b900c6001808e805f000c10b402d8006036a015c00311b500a60018908804f000c483402580064dd2011c0170e35007e00180cc803b000c22c40178006005a00dc01b17f50016002903a8027007c2228bf3003e) (q (ReplayFast.packedGroup 3 0x7c6e2400185d2000c8c580050002410c001c01f00090006005801f03960c940008003000e002432f9261001e0f54030844122ca19e4171864b00e602740d880110a2609140108696801f001c004803b0006003c5c9805b2121003e32f801300360cea004c01f001e001c001801f21da06dc0e58325037e000400a84af096e002400b83f107c2007435483c507861e2c3d1818d07320b241ab825d01cd005e02d8035002e091404540178006005400c83d504a1002600f8325039612dc25781bf004608dc00b80088047029c1a49193218d006600f83250006072c25b84af000e43b40df80010132029c00b8009046e) (ReplayFast.packedGroup 0 0x3001a002c7c38001000743b4018800b21da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34823 : (runProg 6 (evenMask 217) (s34823,get4 s34823 0) p34823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6341 := (m.poolC false [20, 53] [30] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h82 h86 h88 h90 h96 h102 h104 h108 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34823 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7814,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z4754 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1896,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1896,Z1896⟩,⟨Z2699,Z7034,Z2699,Z2699⟩⟩,⟨⟨Z177,Z3813,Z177,Z177⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z378 u40 40),Z4130,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1285 u90 90),(R Z5158 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2358,(R Z6717 u88 88),Z2358,Z2358⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7400 u88 88),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4413 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5303,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2541,Z6898,Z2541,Z2541⟩,⟨Z3324,(R Z7556 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7851,(R u1 Z36 1)⟩,⟨(R u22 Z877 22),Z4809,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1943,(R (R Z5569 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2765,Z7074,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),(R Z5000 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2171,(R (R Z6152 u44 44) u108 108),Z2171,Z2171⟩,⟨Z2976,(R Z7248 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4198 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1390 u95 95),Z5215,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2384,(R Z6754 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3165 127),Z7459,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4488,Z688,Z688⟩,⟨Z1736,(R (R Z5428 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u113 Z2575 113),Z6929,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7625 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z967,(R Z4859 u102 102),Z967,Z967⟩,⟨(R u104 Z2062 104),Z5613,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2808 63),(R (R Z7140 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z269,Z3884,Z269,Z269⟩,⟨(R u22 Z1101 22),(R Z5049 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2230,(R Z6364 u88 88),Z2230,Z2230⟩,⟨(R Z3015 u90 90),(R Z7279 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4316 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1468,(R (R Z5234 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6795 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,(R Z7504 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z712,(R Z4612 u102 102),Z712,Z712⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨Z2652,(R Z6950 u88 88),Z2652,Z2652⟩,⟨Z3467,(R (R Z7723 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z984,(R Z4917 u76 76),Z984,Z984⟩,⟨Z2084,Z5761,Z2084,Z2084⟩,⟨Z2866,(R Z7186 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1185 22),(R Z5093 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R Z7312 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1508 22),(R Z5278 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7530 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5522 u26 26) u90 90),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2683,Z7000,Z2683,Z2683⟩,⟨Z3533,Z7766,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7834 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z4770 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),(R Z7041 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z186,Z3828,Z186,Z186⟩,⟨(R u22 Z1025 22),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2144,(R Z5964 u82 82),Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4135 u26 26) u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1363,Z5165,Z1363,Z1363⟩,⟨Z2362,(R (R Z6726 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u63 Z3127 63),(R Z7408 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4418 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5309,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4814 u26 26) u90 90),Z935,Z935⟩,⟨Z1977,(R (R Z5574 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u22 Z2771 22),Z7081,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1086 22),(R Z5020 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2181,(R Z6204 u82 82),Z2181,Z2181⟩,⟨(R Z2990 u26 26),(R Z7253 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4213,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨Z2393,(R Z6761 u82 82),Z2393,Z2393⟩,⟨Z3194,(R (R Z7481 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z692,Z4512,Z692,Z692⟩,⟨(R Z1760 u102 102),Z5433,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2610 49),Z6935,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R (R Z7662 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R Z4869 u102 102),Z972,Z972⟩,⟨(R u104 Z2066 104),Z5628,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2826 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3992,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,(R Z5056 u76 76),Z1154,Z1154⟩,⟨(R Z2237 u108 108),(R Z6391 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4344,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,(R Z5249 u102 102),Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6802 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3223,(R Z7512 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z716,Z4628,Z716,Z716⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨Z2658,(R Z6956 u88 88),Z2658,Z2658⟩,⟨Z3495,(R (R Z7736 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z150,Z3761,Z150,Z150⟩,⟨Z988,(R (R (R Z4923 u26 26) u76 76) u90 90),Z988,Z988⟩,⟨Z2112,Z5787,Z2112,Z2112⟩,⟨(R Z2882 u40 40),(R Z7191 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1194 22),(R (R Z5105 u26 26) u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2345,(R (R Z6656 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3086,(R Z7318 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4395 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1529 96),(R Z5282 u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2529 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z7536 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4716,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),(R (R Z5527 u26 26) u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2687,(R (R Z7011 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3542,(R (R Z7787 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z7841,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4780,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R (R Z5559 u26 26) u90 90),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z7049 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3832,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1071 u86 86),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2154,Z6008,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4156 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1370,Z5180,Z1370,Z1370⟩,⟨Z2366,(R Z6734 u88 88),Z2366,Z2366⟩,⟨(R u63 Z3140 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5419 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6908 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7564 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z949,(R (R Z4819 u26 26) u90 90),Z949,Z949⟩,⟨(R u104 Z2006 104),(R (R Z5579 u26 26) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2790,(R Z7091 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1090 22),(R (R Z5027 u76 76) u102 102),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2185 u108 108),(R Z6232 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4232,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R (R Z5226 u26 26) u90 90) u102 102),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2398 u102 102),Z6775,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,Z7486,Z3200,Z3200⟩⟩,⟨⟨Z696,Z4576,Z696,Z696⟩,⟨Z1765,(R Z5464 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R (R Z7680 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z976,Z4888,Z976,Z976⟩,⟨(R u104 Z2076 104),Z5648,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2841 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z3996 u26 26) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1171,(R Z5064 u102 102),Z1171,Z1171⟩,⟨Z2295,Z6496,Z2295,Z2295⟩,⟨(R u127 Z3045 127),(R Z7291 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4360,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1483,Z5269,Z1483,Z1483⟩,⟨(R (R Z2479 u40 40) u44 44),Z6807,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R Z7520 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,Z4648,Z721,Z721⟩,⟨Z1815,(R (R Z5513 u26 26) u90 90),Z1815,Z1815⟩,⟨Z2666,Z6980,Z2666,Z2666⟩,⟨Z3501,Z7746,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z995,(R Z4930 u76 76),Z995,Z995⟩,⟨Z2121,(R Z5800 u102 102),Z2121,Z2121⟩,⟨Z2886,(R Z7198 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),(R Z4092 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1207 u32 32),(R (R Z5110 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2350,(R (R Z6680 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3099,Z7340,Z3099,Z3099⟩⟩,⟨⟨Z579,(R (R Z4405 u26 26) u90 90),Z579,Z579⟩,⟨(R (R Z1551 u86 86) u90 90),Z5289,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6880,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z5542 u26 26) u90 90) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2691,(R (R Z7022 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3553,Z7804,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7846 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4799 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R (R Z5564 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R Z7054 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1077 22),(R (R Z4982 u76 76) u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2167,Z6064,Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R Z7236 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,(R (R Z5208 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2377,(R (R Z6750 u82 82) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4460,Z669,Z669⟩,⟨Z1723,(R (R Z5424 u26 26) u90 90),Z1723,Z1723⟩,⟨(R u113 Z2569 113),(R Z6914 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,(R (R Z7592 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R Z4823 u26 26) u90 90),Z961,Z961⟩,⟨(R u104 Z2013 104),(R (R Z5583 u26 26) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7113 u44 44) u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3880,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),(R Z5034 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨Z3008,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z460,Z4244,Z460,Z460⟩,⟨(R u96 Z1438 96),(R (R Z5230 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6782,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z706,(R Z4600 u102 102),Z706,Z706⟩,⟨Z1773,Z5469,Z1773,Z1773⟩,⟨(R u113 Z2635 113),Z6945,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7706,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R (R (R Z4907 u26 26) u76 76) u90 90),Z980,Z980⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5755 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2850 127),(R Z7176 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5069,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2319,Z6564,Z2319,Z2319⟩,⟨(R u127 Z3056 127),Z7305,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4376 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u95 95),Z5274,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),Z6826,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R (R Z5517 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2671,Z6993,Z2671,Z2671⟩,⟨Z3512,(R (R Z7760 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨Z1006,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1006,Z1006⟩,⟨Z2131,(R Z5811 u102 102),Z2131,Z2131⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7202 u82 82) u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z365,(R Z4108 u76 76),Z365,Z365⟩,⟨Z1274,(R (R Z5114 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2354,Z6713,Z2354,Z2354⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R Z7388 u44 44) u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4409 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1644 96),Z5295,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2537 113),(R Z6887 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R Z7545 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4744 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1875,(R (R Z5547 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2695,(R (R Z7029 u44 44) u108 108),Z2695,Z2695⟩,⟨Z3572,(R (R Z7810 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7816,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4758,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1897,Z1897⟩,⟨Z2700,Z7036,Z2700,Z2700⟩⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R Z1021 u88 88),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z5853,Z2141,Z2141⟩,⟨(R u49 Z2929 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z379 u40 40),Z4132,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1286 u90 90),(R Z5160 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2359,Z6720,Z2359,Z2359⟩,⟨Z3124,(R Z7401 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4414 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5306,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2542 49),Z6899,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7852,(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z4810,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1944,(R (R Z5570 u26 26) u90 90),Z1944,Z1944⟩,⟨Z2767,(R (R Z7077 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),(R (R Z5012 u76 76) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2172,(R (R Z6180 u82 82) u88 88),Z2172,Z2172⟩,⟨Z2977,(R Z7249 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4200 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1392 u95 95),Z5218,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2386,(R Z6755 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3166 127),Z7466,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4492,Z689,Z689⟩,⟨Z1737,(R (R Z5429 u26 26) u90 90),Z1737,Z1737⟩,⟨(R Z2593 u82 82),Z6930,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3420,(R (R Z7638 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,⟨Z969,Z4861,Z969,Z969⟩,⟨(R u104 Z2063 104),Z5615,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2811 63),Z7146,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1129,(R Z5052 u76 76),Z1129,Z1129⟩,⟨Z2231,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2231,Z2231⟩,⟨(R Z3016 u90 90),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4324,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1470,(R Z5238 u102 102),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6796 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z713,(R Z4616 u102 102),Z713,Z713⟩,⟨Z1796,Z5490,Z1796,Z1796⟩,⟨Z2655,(R Z6951 u88 88),Z2655,Z2655⟩,⟨Z3488,(R (R Z7724 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z985,(R Z4918 u76 76),Z985,Z985⟩,⟨Z2107,Z5769,Z2107,Z2107⟩,⟨Z2872,(R (R Z7188 u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1186 22),Z5095,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2342,(R (R Z6612 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3068,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4390 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1509 22),(R Z5279 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),Z6846,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7533 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2684,(R (R Z7004 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3534,Z7768,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7835 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4774,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1920 u102 102),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),(R Z7043 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3829,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1063,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1063,Z1063⟩,⟨Z2145,Z5972,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,(R (R Z4136 u26 26) u90 90),Z390,Z390⟩,⟨Z1364,Z5173,Z1364,Z1364⟩,⟨Z2363,Z6728,Z2363,Z2363⟩,⟨(R u63 Z3128 63),(R Z7409 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4420 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6905 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7561 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z4816 u26 26) u90 90),Z940,Z940⟩,⟨(R Z2001 u40 40),(R (R Z5575 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u22 Z2773 22),(R Z7084 u88 88),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1087 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2182,(R Z6212 u82 82),Z2182,Z2182⟩,⟨(R Z2991 u26 26),(R Z7254 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4214,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5222 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2395 u102 102),(R Z6762 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3195,(R (R Z7482 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z693,(R Z4556 u102 102),Z693,Z693⟩,⟨(R Z1761 u102 102),(R Z5434 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2621 113),Z6936,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3436,(R (R Z7673 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z973,Z4880,Z973,Z973⟩,⟨(R u104 Z2073 104),Z5639,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2834 127),(R (R Z7163 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z3993 u26 26) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1155,Z5058,Z1155,Z1155⟩,⟨(R Z2238 u108 108),(R Z6393 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),(R Z7288 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4348,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1480,Z5251,Z1480,Z1480⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6803 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3224 u128 128),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z717,Z4632,Z717,Z717⟩,⟨Z1812,(R (R Z5509 u26 26) u90 90),Z1812,Z1812⟩,⟨Z2663,(R Z6957 u88 88),Z2663,Z2663⟩,⟨Z3496,Z7742,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,⟨Z989,(R Z4925 u76 76),Z989,Z989⟩,⟨Z2113,(R Z5797 u102 102),Z2113,Z2113⟩,⟨(R Z2883 u40 40),(R Z7192 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4076 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1195 22),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2347,Z6660,Z2347,Z2347⟩,⟨(R Z3092 u44 44),(R Z7319 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4396 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1530 96),(R Z5283 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2530 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7537 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4720,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),(R (R Z5528 u26 26) u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2688,Z7012,Z2688,Z2688⟩,⟨Z3545,(R (R Z7788 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7843 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4781,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R (R Z5561 u26 26) u90 90),Z1930,Z1930⟩,⟨(R u113 Z2738 113),(R Z7050 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3842,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1072 u86 86),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2155,(R (R Z6012 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R Z7224 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4160,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,Z5183,Z1371,Z1371⟩,⟨Z2367,Z6746,Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z7432,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5421 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6909 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7565 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z950,(R (R Z4820 u26 26) u90 90),Z950,Z950⟩,⟨(R u104 Z2007 104),(R (R Z5580 u26 26) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2800 u102 102),(R Z7092 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨(R u22 Z1091 22),(R (R Z5028 u76 76) u102 102),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2186 u108 108),(R Z6240 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3002,(R Z7262 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),Z4236,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1425 96),(R (R Z5227 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2400 u102 102),Z6776,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3201,Z7488,Z3201,Z3201⟩⟩,⟨⟨Z697,Z4578,Z697,Z697⟩,⟨Z1770,Z5465,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6942,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R (R Z7681 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z977,Z4901,Z977,Z977⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5649,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2846 127),Z7170,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R Z4016 u102 102),Z300,Z300⟩,⟨Z1174,Z5066,Z1174,Z1174⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨(R u127 Z3049 127),(R Z7292 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4370 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨(R u104 Z2495 104),Z6816,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3233 63),(R Z7521 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4656,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R (R Z5514 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2667,Z6981,Z2667,Z2667⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3771,Z160,Z160⟩,⟨Z996,(R Z4933 u76 76),Z996,Z996⟩,⟨Z2125,(R Z5801 u102 102),Z2125,Z2125⟩,⟨(R u104 Z2888 104),(R Z7199 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,(R Z4098 u76 76),Z349,Z349⟩,⟨Z1235,(R (R Z5111 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2351,(R (R Z6684 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3101,(R (R Z7357 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4406 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5290,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6881,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7542 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4734 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5543 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2692,Z7026,Z2692,Z2692⟩,⟨Z3555,Z7806,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R (R Z7847 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4800,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R Z5565 u26 26) u90 90),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z7066,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1079 22),(R Z4987 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2168,Z6072,Z2168,Z2168⟩,⟨Z2961,(R Z7237 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5210,Z1382,Z1382⟩,⟨Z2378,(R Z6751 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3162 127),Z7449,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨Z1733,(R (R Z5425 u26 26) u90 90),Z1733,Z1733⟩,⟨(R u113 Z2570 113),(R Z6915 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R (R Z7607 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,(R (R Z4824 u26 26) u90 90),Z964,Z964⟩,⟨Z2015,(R (R Z5584 u26 26) u90 90),Z2015,Z2015⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7123 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u22 Z1095 22),(R Z5044 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2212 u44 44),Z6312,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,(R Z7268 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z463,Z4248,Z463,Z463⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5231 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6788 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,(R Z7498 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z707,(R Z4604 u102 102),Z707,Z707⟩,⟨Z1783,Z5470,Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6947 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R (R Z7707 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z981,(R Z4908 u76 76),Z981,Z981⟩,⟨(R u104 Z2081 104),(R Z5758 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4032,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5070,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨(R u127 Z3057 127),(R Z7308 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4381 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1497 u95 95),Z5275,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2515 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3240 63),(R Z7527 u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,(R (R Z5518 u26 26) u90 90),Z1828,Z1828⟩,⟨Z2678,(R (R Z6996 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3515,(R (R Z7761 u44 44) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z167,Z3794,Z167,Z167⟩,⟨Z1016,(R Z4953 u76 76),Z1016,Z1016⟩,⟨Z2133,(R Z5813 u102 102),Z2133,Z2133⟩,⟨Z2912,(R (R Z7203 u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),(R Z4112 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1280,(R Z5148 u102 102),Z1280,Z1280⟩,⟨Z2355,(R Z6714 u82 82),Z2355,Z2355⟩,⟨(R Z3119 u128 128),(R (R Z7389 u44 44) u108 108),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4410 u26 26) u90 90),Z618,Z618⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5296,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6889,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),(R Z4748 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R (R Z5548 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2696,(R (R Z7030 u44 44) u108 108),Z2696,Z2696⟩,⟨Z3574,(R (R Z7811 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7817,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4761,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1917,Z1917⟩,⟨(R u49 Z2706 49),(R Z7038 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z180,Z3826,Z180,Z180⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4969 u26 26) u76 76) u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,Z5870,Z2142,Z2142⟩,⟨(R u49 Z2930 49),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z380,(R (R Z4133 u26 26) u90 90),Z380,Z380⟩,⟨Z1341,(R Z5161 u102 102),Z1341,Z1341⟩,⟨Z2360,Z6721,Z2360,Z2360⟩,⟨(R u63 Z3125 63),(R Z7402 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4415 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,Z5307,Z1659,Z1659⟩,⟨(R u49 Z2543 49),(R Z6901 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z4811,Z917,Z917⟩,⟨(R Z1948 u40 40),(R (R Z5571 u26 26) u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u22 Z2768 22),Z7078,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1084 22),(R Z5014 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2179,(R Z6184 u82 82),Z2179,Z2179⟩,⟨(R Z2988 u26 26),(R Z7251 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4204,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1393 u95 95),Z5219,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2387,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2387,Z2387⟩,⟨Z3175,(R (R Z7474 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4500,Z690,Z690⟩,⟨Z1753,(R (R Z5430 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u49 Z2597 49),(R Z6932 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R (R Z7647 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z4864,Z970,Z970⟩,⟨(R u104 Z2064 104),(R Z5618 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2814 63),(R (R Z7147 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3980,Z284,Z284⟩,⟨Z1130,(R Z5053 u76 76),Z1130,Z1130⟩,⟨Z2235,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2235,Z2235⟩,⟨(R Z3017 u90 90),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z492,(R Z4336 u102 102),Z492,Z492⟩,⟨Z1471,Z5244,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6798 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z7509 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z714,(R Z4620 u102 102),Z714,Z714⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨Z2656,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2656,Z2656⟩,⟨Z3489,(R (R Z7725 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z986,(R Z4919 u76 76),Z986,Z986⟩,⟨Z2108,Z5771,Z2108,Z2108⟩,⟨(R Z2880 u40 40),(R Z7189 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4065 u26 26) u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,Z5099,Z1188,Z1188⟩,⟨Z2343,Z6616,Z2343,Z2343⟩,⟨Z3071,(R Z7316 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4392 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5280 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),(R (R Z5524 u26 26) u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2685,Z7007,Z2685,Z2685⟩,⟨Z3536,Z7772,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7836 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4775 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5557 u26 26) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),(R Z7047 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3830,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1064,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1064,Z1064⟩,⟨Z2146,(R Z5976 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4140,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1366,Z5174,Z1366,Z1366⟩,⟨Z2364,Z6729,Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R Z7410 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6906 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z7562 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R (R Z4817 u26 26) u90 90) u102 102),Z941,Z941⟩,⟨(R Z2002 u40 40),(R (R Z5577 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2774,(R Z7085 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1088 22),(R (R Z5025 u76 76) u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2183 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z7255 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4215,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5223 u26 26) u90 90),Z1404,Z1404⟩,⟨(R Z2396 u102 102),(R Z6763 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3196,Z7484,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4560,Z694,Z694⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u113 Z2622 113),Z6937,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R (R Z7678 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z974,Z4884,Z974,Z974⟩,⟨(R u104 Z2074 104),Z5640,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2837 127),(R (R Z7164 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z3994 u26 26) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1167,(R (R Z5059 u26 26) u90 90),Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R (R Z6432 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),(R Z7289 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4352,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,Z5255,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R Z6804 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3225 u128 128),(R Z7518 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z718,Z4636,Z718,Z718⟩,⟨Z1813,(R (R Z5511 u26 26) u90 90),Z1813,Z1813⟩,⟨Z2664,(R Z6958 u88 88),Z2664,Z2664⟩,⟨Z3498,(R (R Z7743 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,⟨Z990,(R Z4927 u76 76),Z990,Z990⟩,⟨Z2115,(R Z5798 u102 102),Z2115,Z2115⟩,⟨(R Z2884 u40 40),(R Z7193 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4086 u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1198 22),(R (R Z5107 u26 26) u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨(R Z3094 u44 44),Z7330,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z567,(R (R Z4400 u26 26) u90 90),Z567,Z567⟩,⟨Z1536,(R Z5284 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7538 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,(R (R Z5529 u26 26) u90 90),Z1860,Z1860⟩,⟨Z2689,Z7014,Z2689,Z2689⟩,⟨Z3546,(R (R Z7789 u44 44) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7844 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4782,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R (R Z5562 u26 26) u90 90),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R Z7051 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3847,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1074 u86 86),(R Z4979 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2156,Z6028,Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2368,(R Z6748 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3152 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7566 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z952,(R (R Z4821 u26 26) u90 90),Z952,Z952⟩,⟨(R u104 Z2009 104),(R (R Z5581 u26 26) u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2801 u86 86),(R Z7093 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u22 Z1092 22),(R Z5032 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨Z3003,(R Z7263 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z455,Z4240,Z455,Z455⟩,⟨(R u96 Z1427 96),(R (R Z5228 u26 26) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩,⟨Z3203,(R Z7490 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z703,(R Z4592 u102 102),Z703,Z703⟩,⟨Z1771,Z5466,Z1771,Z1771⟩,⟨(R u113 Z2633 113),Z6943,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7689,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z978,Z4902,Z978,Z978⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5665,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2847 127),(R Z7173 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4020,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5067,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2301,Z6540,Z2301,Z2301⟩,⟨(R u127 Z3050 127),(R Z7293 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R (R Z4372 u26 26) u90 90),Z512,Z512⟩,⟨Z1492,Z5272,Z1492,Z1492⟩,⟨(R (R Z2503 u108 108) u128 128),Z6817,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3234 63),(R Z7522 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4660,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R (R Z5515 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2668,(R (R Z6987 u44 44) u108 108),Z2668,Z2668⟩,⟨Z3506,(R (R Z7754 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z1004,(R Z4934 u76 76),Z1004,Z1004⟩,⟨Z2128,(R Z5807 u102 102),Z2128,Z2128⟩,⟨(R u104 Z2891 104),(R Z7200 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),Z353,Z353⟩,⟨(R Z1259 u26 26),(R (R Z5112 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,(R (R Z6688 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3106,Z7360,Z3106,Z3106⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4407 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5293,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6883,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7543 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1873,(R (R Z5544 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2693,(R (R Z7027 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3560,Z7807,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3639,(R (R Z7848 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4803,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,(R (R Z5567 u26 26) u90 90),Z1941,Z1941⟩,⟨Z2750,(R Z7068 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1080 22),(R Z4988 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2169,(R (R Z6084 u44 44) u108 108),Z2169,Z2169⟩,⟨Z2965,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z423 1),Z4180,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1387,Z5212,Z1387,Z1387⟩,⟨Z2380,(R Z6752 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3163 127),Z7451,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4476,Z676,Z676⟩,⟨Z1734,(R (R Z5426 u26 26) u90 90),Z1734,Z1734⟩,⟨(R u113 Z2572 113),(R Z6916 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R Z7618 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z965,(R (R Z4825 u26 26) u90 90),Z965,Z965⟩,⟨Z2029,(R (R Z5585 u26 26) u90 90),Z2029,Z2029⟩,⟨(R (R Z2805 u86 86) u102 102),Z7129,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z263 22),Z3882,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1096 22),(R Z5047 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2214 u44 44),(R (R Z6332 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3013 u90 90),(R Z7270 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z470,Z4252,Z470,Z470⟩,⟨Z1447,(R (R Z5232 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6791,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,(R Z7499 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z710,(R Z4608 u102 102),Z710,Z710⟩,⟨Z1784,Z5472,Z1784,Z1784⟩,⟨Z2645,(R Z6948 u88 88),Z2645,Z2645⟩,⟨Z3464,Z7711,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z982,(R Z4911 u76 76),Z982,Z982⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5759 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2855,(R Z7184 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),Z4036,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1181 u95 95),Z5071,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2327,(R (R Z6584 u44 44) u108 108),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R Z7310 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4383 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1499 u95 95),Z5276,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2522 49),Z6837,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3241 63),(R Z7528 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R (R Z5519 u26 26) u90 90),Z1834,Z1834⟩,⟨Z2680,Z6997,Z2680,Z2680⟩,⟨Z3528,(R (R Z7762 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4956 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2134,(R Z5814 u102 102),Z2134,Z2134⟩,⟨(R u49 Z2914 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4116 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1282 u90 90),Z5150,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2356,Z6715,Z2356,Z2356⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7391 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4411 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5297,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2539 113),Z6891,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R Z7553 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),Z4751,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R (R Z5549 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2697,Z7032,Z2697,Z2697⟩,⟨Z3575,Z7812,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R (R Z7833 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4769,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1918 u102 102),(R (R (R Z5554 u26 26) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z183,Z3827,Z183,Z183⟩,⟨Z1023,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z1023,Z1023⟩,⟨Z2143,(R (R Z5934 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4134 u26 26) u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1343,(R Z5164 u102 102),Z1343,Z1343⟩,⟨Z2361,Z6722,Z2361,Z2361⟩,⟨(R u63 Z3126 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4416 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6902 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4813 u26 26) u90 90),Z922,Z922⟩,⟨(R Z1950 u40 40),(R (R Z5573 u26 26) u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u22 Z2769 22),Z7080,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1085 22),(R Z5017 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2180,(R Z6196 u82 82),Z2180,Z2180⟩,⟨(R Z2989 u26 26),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨Z2390,(R Z6760 u82 82),Z2390,Z2390⟩,⟨Z3177,(R (R Z7479 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z691,Z4504,Z691,Z691⟩,⟨(R Z1759 u102 102),Z5431,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2598 49),Z6934,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R (R Z7655 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z4865,Z971,Z971⟩,⟨(R u104 Z2065 104),(R Z5621 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2815 63),Z7151,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3984,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1153,(R Z5055 u76 76),Z1153,Z1153⟩,⟨(R Z2236 u108 108),(R Z6389 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z503,Z4340,Z503,Z503⟩,⟨Z1478,Z5248,Z1478,Z1478⟩,⟨Z2454,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2454,Z2454⟩,⟨Z3222,(R Z7510 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z715,Z4624,Z715,Z715⟩,⟨Z1799,Z5504,Z1799,Z1799⟩,⟨Z2657,(R Z6955 u88 88),Z2657,Z2657⟩,⟨Z3493,(R (R Z7726 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,⟨Z987,(R Z4920 u76 76),Z987,Z987⟩,⟨Z2110,Z5772,Z2110,Z2110⟩,⟨Z2881,(R Z7190 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1192,(R (R Z5102 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨Z3082,(R Z7317 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4393 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1520 22),(R Z5281 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),Z6854,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z7535 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4712,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),(R (R Z5525 u26 26) u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2686,Z7010,Z2686,Z2686⟩,⟨Z3538,(R (R Z7782 u44 44) u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7838,(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4777,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1923,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z190,Z3831,Z190,Z190⟩,⟨(R Z1070 u86 86),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R Z7218 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4152,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨Z2365,(R Z6731 u82 82),Z2365,Z2365⟩,⟨(R u63 Z3139 63),Z7421,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4436 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5418 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6907 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7563 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z948,(R (R Z4818 u26 26) u90 90),Z948,Z948⟩,⟨(R u104 Z2004 104),(R (R Z5578 u26 26) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2781,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1089 22),(R (R Z5026 u76 76) u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2184 u108 108),(R Z6220 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,(R Z7256 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),(R Z4220 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R (R Z5225 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2397,(R (R Z6774 u44 44) u108 108),Z2397,Z2397⟩,⟨Z3198,Z7485,Z3198,Z3198⟩⟩,⟨⟨Z695,Z4572,Z695,Z695⟩,⟨(R Z1763 u102 102),Z5442,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),Z6938,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R (R Z7679 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z975,Z4885,Z975,Z975⟩,⟨(R u104 Z2075 104),Z5643,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2840 127),(R (R Z7165 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z3995 u26 26) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z5063,Z1168,Z1168⟩,⟨Z2241,(R (R Z6476 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z7290 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4356,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,(R Z5268 u102 102),Z1482,Z1482⟩,⟨(R Z2478 u40 40),(R Z6805 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u128 128),(R Z7519 u88 88),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨Z1814,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1814,Z1814⟩,⟨Z2665,(R (R Z6977 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3500,Z7744,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z991,(R (R Z4928 u76 76) u102 102),Z991,Z991⟩,⟨Z2116,(R Z5799 u102 102),Z2116,Z2116⟩,⟨(R Z2885 u40 40),(R (R (R Z7197 u44 44) u82 82) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4088 u76 76) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1201,(R (R Z5108 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2349,(R (R Z6676 u44 44) u108 108),Z2349,Z2349⟩,⟨(R Z3096 u44 44),(R (R Z7338 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,(R (R Z4404 u26 26) u90 90),Z576,Z576⟩,⟨(R u96 Z1542 96),Z5285,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2532 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7540 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4728,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1863 104),(R (R Z5530 u26 26) u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2690,Z7015,Z2690,Z2690⟩,⟨Z3547,(R (R Z7790 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7845 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4783,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R (R Z5563 u26 26) u90 90),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R Z7052 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨Z1075,(R Z4981 u76 76),Z1075,Z1075⟩,⟨(R Z2159 u44 44),(R Z6036 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2956 113),(R Z7235 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5187,Z1376,Z1376⟩,⟨Z2375,(R Z6749 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3153 127),Z7442,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z5423 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2568 113),(R Z6913 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,(R (R Z7573 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R (R Z4822 u26 26) u90 90),Z960,Z960⟩,⟨(R u104 Z2010 104),(R (R Z5582 u26 26) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7094 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z256,Z3879,Z256,Z256⟩,⟨(R u22 Z1093 22),(R Z5033 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2188 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3005,(R Z7264 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨Z1429,(R (R Z5229 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6779 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z7491 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z705,(R Z4596 u102 102),Z705,Z705⟩,⟨Z1772,Z5467,Z1772,Z1772⟩,⟨(R u113 Z2634 113),Z6944,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R (R Z7692 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R Z4904 u76 76),Z979,Z979⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5754 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4024,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5068,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2318,(R (R Z6552 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3051 127),(R (R Z7302 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4374 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1495 u95 95),Z5273,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R Z7523 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4672,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,(R (R Z5516 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2670,Z6990,Z2670,Z2670⟩,⟨Z3510,(R (R Z7759 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨Z1005,(R Z4936 u76 76),Z1005,Z1005⟩,⟨Z2130,(R Z5810 u102 102),Z2130,Z2130⟩,⟨(R u104 Z2897 104),(R Z7201 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z359,(R Z4104 u76 76),Z359,Z359⟩,⟨(R Z1260 u26 26),(R (R Z5113 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2353,Z6700,Z2353,Z2353⟩,⟨Z3112,Z7368,Z3112,Z3112⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4408 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5294,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6884 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7544 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R (R Z4742 u76 76) u102 102),Z758,Z758⟩,⟨Z1874,(R (R Z5546 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2694,(R (R Z7028 u44 44) u108 108),Z2694,Z2694⟩,⟨Z3561,(R (R Z7808 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z7850,Z35⟩,⟨(R u22 Z876 22),(R Z4804 u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1942,(R (R Z5568 u26 26) u90 90),Z1942,Z1942⟩,⟨Z2753,Z7072,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1081 22),(R Z4990 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2170,Z6096,Z2170,Z2170⟩,⟨Z2966,(R Z7246 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z4188,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1389 u95 95),(R Z5213 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2381,(R Z6753 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3164 127),Z7452,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,Z4484,Z678,Z678⟩,⟨Z1735,(R (R Z5427 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u113 Z2573 113),(R Z6918 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R (R Z7623 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z4828,Z966,Z966⟩,⟨(R u104 Z2061 104),(R (R Z5586 u26 26) u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2806,(R (R Z7132 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u22 Z267 22),Z3883,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1100 22),(R Z5048 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2229,Z6341,Z2229,Z2229⟩,⟨(R Z3014 u90 90),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z472,(R (R Z4314 u26 26) u90 90),Z472,Z472⟩,⟨Z1466,(R (R Z5233 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6794 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R Z7502 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z711,(R Z4610 u102 102),Z711,Z711⟩,⟨Z1788,(R Z5480 u102 102),Z1788,Z1788⟩,⟨Z2647,(R Z6949 u88 88),Z2647,Z2647⟩,⟨Z3465,(R (R Z7718 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z983,(R (R Z4912 u76 76) u102 102),Z983,Z983⟩,⟨Z2083,(R Z5760 u102 102),Z2083,Z2083⟩,⟨Z2859,(R Z7185 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1183 22),(R (R Z5088 u26 26) u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R Z7311 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4384 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5277 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6838,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R Z7529 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4692,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5520 u26 26) u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2681,Z6999,Z2681,Z2681⟩,⟨Z3530,Z7764,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z174,Z3800,Z174,Z174⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4964 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2135,Z5843,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4120 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1283 u90 90),Z5155,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2357,Z6716,Z2357,Z2357⟩,⟨(R (R Z3122 u108 108) u128 128),Z7395,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4412 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5300,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u113 Z2540 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7555 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),Z4753,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,(R (R Z5550 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2698,Z7033,Z2698,Z2698⟩,⟨Z3577,Z7813,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34823 ok34823)
