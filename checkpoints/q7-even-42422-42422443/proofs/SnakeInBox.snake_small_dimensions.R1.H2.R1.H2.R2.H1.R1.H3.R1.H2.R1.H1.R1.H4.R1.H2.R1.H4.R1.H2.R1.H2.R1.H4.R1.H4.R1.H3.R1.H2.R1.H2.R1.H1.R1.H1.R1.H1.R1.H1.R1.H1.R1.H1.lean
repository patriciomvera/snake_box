import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 9298140914424935563348) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045589) (lf 753712) (lf 64327672045589) (lf 64327672045589)) (lf 138554908754148)) (node (node (lf 9887580933094851559428) (lf 8855446040869469945872) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 118753631862832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 15570108508) (lf 53332555817045) (lf 53332555817045)) (lf 1139548161054703804)) (node (node (lf 712727) (lf 117659019165736) (lf 712727) (lf 712727)) (node (lf 869299194305118368) (lf 8707800026287440527368) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 7748479288848530505784) (lf 6912794663) (lf 6912794663)) (lf 3457297)) (node (node (lf 1237135) (lf 117661971955796) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297862) (lf 747678905225494548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211051) (lf 9003074071839315427408) (lf 7584211051) (lf 7584211051)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 7822122127965194256400) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 74773166784520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 108863999754296) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577781943)) (node (node (lf 11745222791) (lf 116558702215196) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 945866978798223434) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 972875381952888880) (lf 778327) (lf 778327)) (lf 2105535)) (node (node (lf 10330573028833030750216) (lf 131953073193006) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1468220762757849094) (lf 12616957964) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132506789404841) (lf 936849883737489464) (lf 132506789404841) (lf 132506789404841)) (lf 3490079)) (node (node (lf 12953329821) (lf 8043708257722201391158) (lf 12953329821) (lf 12953329821)) (node (lf 14027448465) (lf 9002839851673342902292) (lf 14027448465) (lf 14027448465)) (lf 1974385) (lf 3195219))) (node (node (node (lf 11208351879) (lf 9297942718657935556624) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 129749620613132) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 118760409858116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389615731)) (node (node (lf 114359947894926) (lf 8265096193911231774748) (lf 114359947894926) (lf 114359947894926)) (node (lf 1548349) (lf 1062977062656868447) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 103360267518000) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1056865)) (node (node (lf 14698111115) (lf 9298239972726016966702) (lf 14698111115) (lf 14698111115)) (node (lf 1486246156383641610) (lf 6174408716) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15906726059) (lf 7748569363040101335100) (lf 15906726059) (lf 15906726059)) (lf 3326257)) (node (node (lf 127005338427527) (lf 8855401031261475225664) (lf 127005338427527) (lf 127005338427527)) (node (lf 118211795902611) (lf 9002947938064399990804) (lf 118211795902611) (lf 118211795902611)) (lf 141303419347177) (lf 3440993))) (node (node (node (lf 92368641532038) (lf 8855301925681393827856) (lf 92368641532038) (lf 92368641532038)) (node (lf 133053390676114) (lf 13288333382) (lf 133053390676114) (lf 133053390676114)) (node (lf 15034163414) (lf 134153975529546) (lf 15034163414) (lf 15034163414)) (lf 68727732084845)) (node (node (lf 7748434236364146507923) (lf 113260972589096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 127552476479496) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1098992666072973360) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 103364630364308) (lf 131953878499386) (lf 103364630364308) (lf 103364630364308)) (node (lf 129756332376260) (lf 1062968266563715084) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177963) (lf 7969930299621600002122) (lf 16175177963) (lf 16175177963)) (lf 3408193)) (node (node (lf 57728185999369) (lf 123159932829786) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610195) (lf 127554489745446) (lf 64327403610195) (lf 64327403610195)) (lf 16443662515) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 9298167937122211463254) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311307530389) (lf 101167015591986) (lf 119311307530389) (lf 119311307530389)) (lf 138554908639444)) (node (node (lf 1206980094371930116) (lf 7084306414808068325404) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4362543159) (lf 909828284765167672) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 134155988795496) (lf 51133398294557) (lf 51133398294557)) (lf 1056863)) (node (node (lf 14429642899) (lf 138549740404776) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 9932275724) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 8707709980683172020280) (lf 15638257831) (lf 15638257831)) (lf 3277077)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 891794094777827348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1098993765584699474) (lf 7449927727) (lf 7449927727)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 6420223621556246741008) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 778252) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 118759604551736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913369)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 1062960569982378058) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 891813885987192880) (lf 1827031) (lf 1827031)) (lf 2056383)) (node (node (lf 3959660571) (lf 7896071250339426730030) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 13959299084) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 7969939296925250109496) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227943)) (node (node (lf 15101075617) (lf 8265105217603160948794) (lf 15101075617) (lf 15101075617)) (node (lf 16175079633) (lf 9002857866071852417044) (lf 16175079633) (lf 16175079633)) (lf 62129722695761) (lf 3359063))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (node (lf 11216124826914795094032) (lf 891794096455729172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510288983) (lf 134153572876356) (lf 6510288983) (lf 6510288983)) (lf 8255135803)) (node (node (lf 5570207763) (lf 8855419025868775440412) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 972852292208394248) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 972885277557686320) (lf 876645) (lf 876645)) (lf 8657838145)) (node (node (lf 33537050976269) (lf 113261912113206) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772278987) (lf 846777889042399244) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 9002947960054632546364) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 1035927981128999046) (lf 117661569302606) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361377491) (lf 972858889547218964) (lf 133605361377491) (lf 133605361377491)) (lf 1153054011731837160) (lf 3539297))) (node (node (node (lf 5033271307) (lf 119856431841296) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 14497079384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 127557308317776) (lf 51133398278171) (lf 51133398278171)) (lf 68726792364093)) (node (node (lf 10182981046450943836164) (lf 123156577386536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564859) (lf 846751500763267080) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 118753430536240) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 221207) (lf 119859653066816) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 97866467393556) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 1098989367538188362) (lf 1941739) (lf 1941739)) (lf 3522881)) (node (node (lf 128105521160329) (lf 138553498501216) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995624981) (lf 101166478721066) (lf 51132995624981) (lf 51132995624981)) (lf 16846315699) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 15839232170) (lf 74773166129160) (lf 15839232170) (lf 15839232170)) (node (lf 134704738771141) (lf 114361155321906) (lf 134704738771141) (lf 134704738771141)) (lf 974935)) (node (node (lf 5301739535) (lf 9297915703657241051164) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 945863680263340100) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 936839987327270950) (lf 68725987057693) (lf 68725987057693)) (lf 974943)) (node (node (lf 963870385950048390) (lf 9298167911833444024360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221260487139332) (lf 936830091722391564) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577781927) (lf 882806688208945208) (lf 16577781927) (lf 16577781927)) (lf 3424537)) (node (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 972858889278455828) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 8707908156658962727000) (lf 16175194319) (lf 16175194319)) (lf 3359055))) (node (node (node (lf 1105927) (lf 7822176171160722800656) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 107758515421196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 134152767569976) (lf 119311441748119) (lf 119311441748119)) (lf 7047159865)) (node (node (lf 44533509398537) (lf 113260167282716) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393259) (lf 115455097012306) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 972878680487821360) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 1958079)) (node (node (lf 85232590957988797898440714) (lf 113261375242286) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 126458200178887) (lf 15570108428) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925227) (lf 8707836081472738623544) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 10847144912192706764806) (lf 119859653066816) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1080987069898670224) (lf 9002893894868871446548) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 111225898279995991999184976) (lf 3178845))) (node (node (node (lf 1140924421) (lf 123154966773776) (lf 1140924421) (lf 1140924421)) (node (lf 1378164162030886930) (lf 972858889748545556) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 6510288981) (lf 13288308806) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 10403094675) (lf 7084333443002902364200) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 9127198728) (lf 12685107357) (lf 12685107357)) (node (lf 1594336947366314084) (lf 972886377069330480) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17248952545)) (node (node (lf 85837127537679366701088780) (lf 123157516910646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 936852081955274764) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 7969930296323065118788) (lf 68727060930667) (lf 68727060930667)) (lf 3522871)) (node (node (lf 26940786663433) (lf 138552290541646) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089990970954121427) (lf 1098959680724238356) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1153054011597586640) (lf 3260771))) (node (node (node (lf 11476787339) (lf 7896134284241535614992) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 15570108511) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 14093615186) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672121417788)) (node (node (lf 116558702747794) (lf 8264961092519480180776) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222010417) (lf 1062924286098276360) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 127550328897584) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 1319067) (lf 1736788) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 108861583835156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 9002956978249003581520) (lf 16980517101) (lf 16980517101)) (lf 3227973)) (node (node (lf 1044936279962468488) (lf 9298113889528636407886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133264076869) (lf 12348489776) (lf 51133264076869) (lf 51133264076869)) (lf 7852679253) (lf 3506545)))) (node (node (node (node (lf 80273610948740) (lf 3506559) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 882780300131205128) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109380) (lf 129754318340146) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 7986667575)) (node (node (lf 11745239183) (lf 102265050841116) (lf 11745239183) (lf 11745239183)) (node (lf 12886417590) (lf 909835982755938374) (lf 12886417590) (lf 12886417590)) (node (lf 12839492372788973043740) (lf 828755793683021866) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105595)) (node (node (lf 3825377289) (lf 1425454) (lf 3825377289) (lf 3825377289)) (node (lf 15369543813) (lf 11140382732) (lf 15369543813) (lf 15369543813)) (node (lf 7584161895) (lf 7969903268128231079992) (lf 7584161895) (lf 7584161895)) (lf 3490077)) (node (node (lf 4362346513) (lf 105565330604086) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 6936804515414115024916) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 9003074085033454960744) (lf 16040911055) (lf 16040911055)) (lf 3211601))) (node (node (node (lf 9597689991) (lf 7822203192758487072784) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 115455096930316) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 12617220156) (lf 118211661586583) (lf 118211661586583)) (lf 13872483031964266987576)) (node (node (lf 114909770817673) (lf 131951865233436) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150620029098) (lf 1044953867785855064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 1098979471933243440) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658067569)) (node (node (lf 14698127515) (lf 138550143057966) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442438) (lf 101158828245004) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181262891) (lf 9003074058645175894072) (lf 7181262891) (lf 7181262891)) (lf 3359023)) (node (node (lf 100616656707719) (lf 7896134310629814681664) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512451469814947858) (lf 8707754996888236507156) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 111225898279994892218925104) (lf 3342685))) (node (node (node (lf 92918464454789) (lf 105562780467216) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213598867) (lf 516144) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159866687700) (lf 115462277578826) (lf 123159866687700) (lf 123159866687700)) (lf 16846250171)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472861) (lf 114358336749576) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 945870276460675120) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 103914654638229) (lf 113262180548666) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906463941) (lf 1044949469739221004) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868458) (lf 972885277826285636) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522875)) (node (node (lf 57727112241161) (lf 131955623329876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954113170) (lf 114360350015526) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 7718199347) (lf 3211625))) (node (node (node (lf 13624500363) (lf 8265105194513416765456) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 107758515421232) (lf 135801968418983) (lf 135801968418983)) (node (lf 999919527894007962) (lf 14496268376) (lf 999919527894007962) (lf 999919527894007962)) (lf 141304224719037)) (node (node (lf 1237015) (lf 8265006128515753967656) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268019740704) (lf 8560136001704948105224) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 1099005860212703280) (lf 16443547845) (lf 16443547845)) (lf 3260685)) (node (node (lf 1269911) (lf 1966192) (lf 1269911) (lf 1269911)) (node (lf 131405666967751) (lf 118757188632596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1044949469739319376) (lf 16980484325) (lf 16980484325)) (lf 3162439)) (node (node (lf 1342130966160039946) (lf 9298122896727891165262) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48933972254741) (lf 13556596784) (lf 48933972254741) (lf 48933972254741)) (lf 13724936101522781798484) (lf 3309941))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 9298167936022699835476) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 15570108464) (lf 64327135043605) (lf 64327135043605)) (lf 138554908754132)) (node (node (lf 1206973497100812292) (lf 9298167898639304491024) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 6376095792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 15838576732) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609204256956)) (node (node (lf 3691175955) (lf 119858042454056) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231151800) (lf 9002947931467330224136) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 7969840217733447778360) (lf 16040927463) (lf 16040927463)) (lf 3490065)) (node (node (lf 1564823) (lf 119860995244116) (lf 1564823) (lf 1564823)) (node (lf 8191291231262545068174) (lf 828743699055116308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 972892974407680082) (lf 7584211047) (lf 7584211047)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 8043483056850111528976) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 1044909887320743944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098997070629994644) (lf 111063023042616) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16577650871)) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (node (lf 33539064422427) (lf 972888576562495562) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1062947375842476080) (lf 778319) (lf 778319)) (lf 2056439)) (node (node (lf 10330573028833030733832) (lf 138550143057966) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1468229558850871302) (lf 13153894412) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789388457) (lf 8560226100085774745656) (lf 132506789388457) (lf 132506789388457)) (lf 3522847)) (node (node (lf 15100813469) (lf 105565599039546) (lf 15100813469) (lf 15100813469)) (node (lf 132506252353743) (lf 7231970434992514236436) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946281) (lf 3227987))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 62125695639569) (lf 9932890132) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798001593970114710) (lf 13154091076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615723)) (node (node (lf 936836693155233928) (lf 9298113862040845713436) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 9126903816) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 1062952873400696880) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1056833)) (node (node (lf 14698373275) (lf 102266795671606) (lf 14698373275) (lf 14698373275)) (node (lf 1486246157188947978) (lf 129749620228108) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943819) (lf 7969930291925018607676) (lf 16040943819) (lf 16040943819)) (lf 3162419)) (node (node (lf 819750800968704134) (lf 8855446067257749012544) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361361107) (lf 7969939277134040809492) (lf 133605361361107) (lf 133605361361107)) (lf 132507057856721) (lf 3473761))) (node (node (node (lf 92368641532036) (lf 9298023783451228373008) (lf 92368641532036) (lf 92368641532036)) (node (lf 1499191) (lf 13556768842) (lf 1499191) (lf 1499191)) (node (lf 15034163412) (lf 115462680232016) (lf 15034163412) (lf 15034163412)) (lf 68727329366109)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 129751499767816) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 972892974139195440) (lf 7315726437) (lf 7315726437)) (lf 3260675)) (node (node (lf 103364831715476) (lf 138550948364346) (lf 103364831715476) (lf 103364831715476)) (node (lf 15839396042) (lf 91269397528596) (lf 15839396042) (lf 15839396042)) (node (lf 16175177963) (lf 9002947967751213940810) (lf 16175177963) (lf 16175177963)) (lf 3440961)) (node (node (lf 101716168335497) (lf 131956025983066) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933972369429) (lf 129753513033766) (lf 48933972369429) (lf 48933972369429)) (lf 16577880275) (lf 3260781)))) (node (node (node (node (lf 1161938600137375748) (lf 3375485) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1053944579064422538) (lf 9298167939321234718810) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470319301) (lf 103366038880306) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 891820484734795844) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605853) (lf 134156257230956) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 12282159239) (lf 8265069178910537269288) (lf 12282159239) (lf 12282159239)) (node (lf 178127595274309) (lf 81367081844748) (lf 178127595274309) (lf 178127595274309)) (node (lf 16040911047) (lf 9002857885863061717048) (lf 16040911047) (lf 16040911047)) (lf 3293461)) (node (node (lf 270365) (lf 123159932829786) (lf 270365) (lf 270365)) (node (lf 1712209) (lf 909808493555744788) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1044953867785830488) (lf 7449731119) (lf 7449731119)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 93464864047116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 12348784696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852597337)) (node (node (lf 26939175837705) (lf 138548935098396) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916399648939) (lf 945870277333106768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 909828284765110320) (lf 1827023) (lf 1827023)) (lf 2023663)) (node (node (lf 6107144219) (lf 8265006131814288850990) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 14093533196) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108541542568) (lf 9002956965054864048184) (lf 128108541542568) (lf 128108541542568)) (lf 3260711)) (node (node (lf 1008911880453062800) (lf 113262583201856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15101206673) (lf 7748515297854340235284) (lf 15101206673) (lf 15101206673)) (lf 62129722695729) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124835161333628944) (lf 909808494965243924) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6510288983) (lf 114362497499206) (lf 6510288983) (lf 6510288983)) (lf 16980599027)) (node (node (lf 3422773267) (lf 9298140883638609985564) (lf 3422773267) (lf 3422773267)) (node (lf 1423205656265465884) (lf 74772964802568) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 942181) (lf 107758314094640) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 51129237020685) (lf 116560447045686) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893197963) (lf 936849882931986444) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 8560262131081817030716) (lf 15772246187) (lf 15772246187)) (lf 3408183)) (node (node (lf 1035927981531652230) (lf 119860592590926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 8560262109091584475156) (lf 120410953375891) (lf 120410953375891)) (lf 1085498367919587536) (lf 3162467))) (node (node (node (lf 2885902347) (lf 123154966773776) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407757334) (lf 14496292952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 129756331606096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419804)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564855) (lf 972852292208689160) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1044953867785797680) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 188431) (lf 123158187999296) (lf 188431) (lf 188431)) (node (lf 44535523139655) (lf 101165002326036) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 9003074068540780544074) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 101166412513416) (lf 138554572243056) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 111062083518506) (lf 64327135158341) (lf 64327135158341)) (lf 16309182643) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 1933482) (lf 666607518017028104) (lf 1933482) (lf 1933482)) (node (lf 119311307415701) (lf 115460666966066) (lf 119311307415701) (lf 119311307415701)) (lf 974903)) (node (node (lf 5301985295) (lf 95667980976156) (lf 5301985295) (lf 5301985295)) (node (lf 532537) (lf 972885278027612228) (lf 532537) (lf 532537)) (node (lf 68725718556701) (lf 972868784883105830) (lf 68725718556701) (lf 68725718556701)) (lf 909407)) (node (node (lf 5972877333) (lf 100067235512366) (lf 5972877333) (lf 5972877333)) (node (lf 1459221260487139332) (lf 945837291111350284) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15503777959) (lf 9002893914660080746552) (lf 15503777959) (lf 15503777959)) (lf 3490073)) (node (node (lf 270353) (lf 138553498501216) (lf 270353) (lf 270353)) (node (lf 62128917192721) (lf 81370034864148) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 9003056061838852423768) (lf 16175194287) (lf 16175194287)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 8855193839290336739344) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622121) (lf 108858027065356) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 107764756545596) (lf 135804250415303) (lf 135804250415303)) (lf 13872528069060857757784)) (node (node (lf 82209907429036952849072140) (lf 117658213859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816351084699) (lf 1044950569250971730) (lf 102816351084699) (lf 102816351084699)) (node (lf 106389051217826615441096736) (lf 101161244229680) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 9445859000902036996286)) (node (node (lf 10537361555) (lf 116559910174766) (lf 10537361555) (lf 10537361555)) (node (lf 117661570228358) (lf 15838576652) (lf 117661570228358) (lf 117661570228358)) (node (lf 8255283307) (lf 9002983986652628320312) (lf 8255283307) (lf 8255283307)) (lf 3244331)) (node (node (lf 100617059377319) (lf 123158187999296) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 7748524305053594992660) (lf 1728595) (lf 1728595)) (lf 111225344864161882050265136) (lf 3244381))) (node (node (node (lf 2751602697) (lf 131951059927056) (lf 2751602697) (lf 2751602697)) (node (lf 102816619585683) (lf 81370236551188) (lf 102816619585683) (lf 102816619585683)) (node (lf 729173) (lf 129755660517446) (lf 729173) (lf 729173)) (lf 16846315739)) (node (node (lf 12013707411) (lf 95668786282536) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 101164197019656) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 108857825738800) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 85837127663781805736280084) (lf 131953610063926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212746) (lf 1098987168514752524) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930661) (lf 7969939303522319876164) (lf 68727060930661) (lf 68727060930661)) (lf 3359035)) (node (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (node (lf 981902380739747986) (lf 11140464678) (lf 981902380739747986) (lf 981902380739747986)) (lf 1990771) (lf 3309923))) (node (node (node (lf 13624270987) (lf 8043708236831480463376) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 15838576735) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 127557442535506) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805)) (node (node (lf 116558232961156) (lf 7084387486198430908456) (lf 116558232961156) (lf 116558232961156)) (node (lf 96716463925156082222497824) (lf 7674674271766769500168) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241477) (lf 129749620588592) (lf 15638241477) (lf 15638241477)) (lf 3178765)) (node (node (lf 1319063) (lf 1753174) (lf 1319063) (lf 1319063)) (node (lf 114912858300615) (lf 111060607123476) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 972891874896052304) (lf 16980517101) (lf 16980517101)) (lf 3260741)) (node (node (lf 1044936279962468488) (lf 8043744299713359953998) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672078421) (lf 12616958000) (lf 64327672078421) (lf 64327672078421)) (lf 8389566565) (lf 3539313)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 909801897895477256) (lf 26941189349415) (lf 26941189349415)) (node (lf 972894631594852500) (lf 134152364916786) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577880279)) (node (node (lf 13892722831) (lf 105563585773596) (lf 13892722831) (lf 13892722831)) (node (lf 12416630952) (lf 108858027245638) (lf 12416630952) (lf 12416630952)) (node (lf 1826911) (lf 93464662769706) (lf 1826911) (lf 1826911)) (lf 2105591)) (node (node (lf 5973155861) (lf 116559910174766) (lf 5973155861) (lf 5973155861)) (node (lf 125358554259588) (lf 11408850956) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584161893) (lf 909828285973217336) (lf 7584161893) (lf 7584161893)) (lf 3522845)) (node (node (lf 6509830161) (lf 113261912113206) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756624) (lf 7231952420594004721684) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16040911023) (lf 3244369))) (node (node (node (lf 10134560903) (lf 7895990169053459496976) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 118753631862796) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 108864805060676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872528069060052320312)) (node (node (lf 87970662170760) (lf 138548935098396) (lf 87970662170760) (lf 87970662170760)) (node (lf 9224227824150620029082) (lf 1062968266563772504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441489) (lf 909830483788398640) (lf 141302345441489) (lf 141302345441489)) (lf 8658067553)) (node (node (lf 12550627475) (lf 8855392014166615818286) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 103358119936012) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7969876248729490063420) (lf 16040960235) (lf 16040960235)) (lf 3506479)) (node (node (lf 127005875314855) (lf 8043708263219759530048) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512453668838203410) (lf 9002902902068126203924) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 132507192107241) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 7822284257551779889168) (lf 79174032212100) (lf 79174032212100)) (node (lf 102266796662930) (lf 778288) (lf 102266796662930) (lf 102266796662930)) (node (lf 123159866687700) (lf 118760812511306) (lf 123159866687700) (lf 123159866687700)) (lf 16846119099)) (node (node (lf 12013756563) (lf 102265856147496) (lf 12013756563) (lf 12013756563)) (node (lf 16980091037) (lf 115457848393736) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 972891874627551280) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 117660227125306) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15906513093) (lf 1062963868517138444) (lf 15906513093) (lf 15906513093)) (node (lf 1639378441399517284) (lf 8560262135479863541828) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309885)) (node (node (lf 31339370061833) (lf 138552693194836) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 115459861659686) (lf 1744981) (lf 1744981)) (lf 16577896691) (lf 3309929))) (node (node (node (lf 909820593553129611) (lf 8855401004873196158992) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7010591510958326464662) (lf 108858027065392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868826) (lf 127557845188696) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 139104664527037)) (node (node (lf 188435) (lf 8855301938875533361192) (lf 188435) (lf 188435)) (node (lf 106115557171361) (lf 7969930263337716285448) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611204) (lf 1099008059235991600) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 1269903) (lf 2064508) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 9932865556) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941733) (lf 1062963868517236816) (lf 1941733) (lf 1941733)) (lf 3211591)) (node (node (lf 1342130966965346314) (lf 8265123242996786741326) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 64327403610133) (lf 13959299120) (lf 64327403610133) (lf 64327403610133)) (lf 139104664576213) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 15772115115) (lf 8265123247394833252438) (lf 15772115115) (lf 15772115115)) (node (lf 119311307530437) (lf 15838576688) (lf 119311307530437) (lf 119311307530437)) (lf 134706416615636)) (node (node (lf 1206980094371930122) (lf 9298239956233342550032) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1515577) (lf 127550328922160) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 16375513180) (lf 53332555816989) (lf 53332555816989)) (lf 1056887)) (node (node (lf 5838921751) (lf 123156577386536) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151776) (lf 972852292477452296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 846777891189915704) (lf 16577798375) (lf 16577798375)) (lf 3522833)) (node (node (lf 1564815) (lf 123159530176596) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297806) (lf 846758097833033748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 8707836095766389784658) (lf 7584211023) (lf 7584211023)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 8264843985735028801552) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 1062924286098661384) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 114361557975096) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 13892968591) (lf 119857237147676) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949019) (lf 111057050501194) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843423) (lf 846777889042399280) (lf 1843423) (lf 1843423)) (lf 2056431)) (node (node (lf 1269787) (lf 105564793733166) (lf 1269787) (lf 1269787)) (node (lf 1468229559387742214) (lf 13288128524) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131957033582820) (lf 8707800052675719594040) (lf 131957033582820) (lf 131957033582820)) (lf 3162407)) (node (node (lf 12953329809) (lf 123157785346106) (lf 12953329809) (lf 12953329809)) (node (lf 123709085573265) (lf 7674692292762348781588) (lf 123709085573265) (lf 123709085573265)) (lf 62129856913489) (lf 3277139))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 747678908379611156) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 127556503011396) (lf 1777753) (lf 1777753)) (lf 8389615707)) (node (node (lf 114359947894920) (lf 8265105201110486532124) (lf 114359947894920) (lf 114359947894920)) (node (lf 68723839311931) (lf 828737101985054728) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 1098981670956531760) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8657969249)) (node (node (lf 8043618171440365453450) (lf 105565330604086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694858) (lf 134148203610124) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943787) (lf 936852082760745020) (lf 16040943787) (lf 16040943787)) (lf 3195187)) (node (node (lf 1035927981531660455) (lf 9298239982621621616704) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410819158163) (lf 945837291782946836) (lf 120410819158163) (lf 120410819158163)) (lf 141303419314385) (lf 3490145))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 13959422032) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 118761215164496) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 1946329107) (lf 117659019165736) (lf 1946329107) (lf 1946329107)) (node (lf 516143) (lf 134149546344456) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 115454895603760) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 270351) (lf 1572928) (lf 270351) (lf 270351)) (node (lf 15839346884) (lf 93468420816916) (lf 15839346884) (lf 15839346884)) (node (lf 16980484331) (lf 972888576361168970) (lf 16980484331) (lf 16980484331)) (lf 3473729)) (node (node (lf 128105521160359) (lf 138553095848026) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 134151559610406) (lf 51132995625029) (lf 51132995625029)) (lf 16577880243) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 15906349227) (lf 9298240000213807661152) (lf 15906349227) (lf 15906349227)) (node (lf 117112149942421) (lf 107764085456946) (lf 117112149942421) (lf 117112149942421)) (lf 974963)) (node (node (lf 1140973575) (lf 8043537106642709839900) (lf 1140973575) (lf 1140973575)) (node (lf 466999) (lf 909834883244310596) (lf 466999) (lf 466999)) (node (lf 68725987057749) (lf 828753594659766310) (lf 68725987057749) (lf 68725987057749)) (lf 1007711)) (node (node (lf 14429642887) (lf 8265105207707556298792) (lf 14429642887) (lf 14429642887)) (node (lf 178126521409540) (lf 828743699054886924) (lf 178126521409540) (lf 178126521409540)) (node (lf 16040911015) (lf 7748515317645549535288) (lf 16040911015) (lf 16040911015)) (lf 3326229)) (node (node (lf 2214830097) (lf 131956025983066) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 936830091722620948) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1062968266563747928) (lf 16175194347) (lf 16175194347)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 7084306408210998558736) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 6375735308) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 127555697705016) (lf 119311441748167) (lf 119311441748167)) (lf 7852597305)) (node (node (lf 44531361882121) (lf 105563585773596) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 114355585384528) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 936849882931986480) (lf 1843297) (lf 1843297)) (lf 2023615)) (node (node (lf 3959644179) (lf 8855301942174068244526) (lf 3959644179) (lf 3959644179)) (node (lf 127007486173319) (lf 14496235532) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957033582760) (lf 972878680756518968) (lf 131957033582760) (lf 131957033582760)) (lf 3309863)) (node (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (node (lf 16174948497) (lf 7969876226739257507860) (lf 16174948497) (lf 16174948497)) (lf 62129722499121) (lf 3391835))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 936830092729516052) (lf 1466419) (lf 1466419)) (node (lf 729175) (lf 115462009143366) (lf 729175) (lf 729175)) (lf 16980599019)) (node (node (lf 5570453523) (lf 9298167905236374257692) (lf 5570453523) (lf 5570453523)) (node (lf 12953559227) (lf 81372987424776) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 1098986069003108400) (lf 876647) (lf 876647)) (lf 17249050849)) (node (node (lf 51131384569877) (lf 117659958689846) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772377291) (lf 972878680487821324) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 9002983988851651575868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424567)) (node (node (lf 1384489) (lf 123159127523406) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 8707836061681529323540) (lf 133605092909203) (lf 133605092909203)) (lf 1153054011731837136) (lf 3195235))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (node (lf 101717107957927) (lf 14967046232) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 134154378182736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419772)) (node (node (lf 117108525670533) (lf 138549740404776) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564847) (lf 74772965097480) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1062968266563715120) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 778263) (lf 131954281152576) (lf 778263) (lf 778263)) (node (lf 44535523106831) (lf 103364025614356) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 7969939310119389642832) (lf 16175177957) (lf 16175177957)) (lf 3178821)) (node (node (lf 127555698237606) (lf 8043735292514105196622) (lf 127555698237606) (lf 127555698237606)) (node (lf 46734814781461) (lf 114360618450986) (lf 46734814781461) (lf 46734814781461)) (lf 9224480056519836713138) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 15839232170) (lf 9127583752) (lf 15839232170) (lf 15839232170)) (node (lf 134704738771093) (lf 118759201898546) (lf 134704738771093) (lf 134704738771093)) (lf 7986896951)) (node (node (lf 9731956875) (lf 95667980976156) (lf 9731956875) (lf 9731956875)) (node (lf 466985) (lf 107758515617860) (lf 466985) (lf 466985)) (node (lf 12839492374438441861204) (lf 1098969576328527910) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 909375)) (node (node (lf 3825393673) (lf 102266258800686) (lf 3825393673) (lf 3825393673)) (node (lf 15369674949) (lf 1062930883167813644) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 7453376419664914595896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326235)) (node (node (lf 532513) (lf 138554572243056) (lf 532513) (lf 532513)) (node (lf 1513271053890756686) (lf 1062930883168043028) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943823) (lf 9003074076237361938520) (lf 16040943823) (lf 16040943823)) (lf 3490127))) (node (node (node (lf 4764803079) (lf 7084333429808762830864) (lf 4764803079) (lf 4764803079)) (node (lf 26941189333009) (lf 111057050353676) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311441649815) (lf 114361826410556) (lf 119311441649815) (lf 119311441649815)) (lf 13872528069060857757752)) (node (node (lf 82209907429036952849072136) (lf 119857237147676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260109995) (lf 1062964968028889170) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 1044936275599491120) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105473)) (node (node (lf 10537361547) (lf 123156980039726) (lf 10537361547) (lf 10537361547)) (node (lf 126457663250566) (lf 16375513100) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742795) (lf 1098979471933538360) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 96218610196615) (lf 131954281152576) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512453668972429395) (lf 7969885233938512265236) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 111225898279995991998988336) (lf 3277149))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213631667) (lf 1044916484390510612) (lf 133603213631667) (lf 133603213631667)) (node (lf 794713) (lf 134153707094086) (lf 794713) (lf 794713)) (lf 16846315707)) (node (node (lf 14161191059) (lf 8264925063722461151272) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 103363220307976) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1098987168514752560) (lf 1925349) (lf 1925349)) (lf 17248821441)) (node (node (lf 85837127663781805736280076) (lf 138550679928886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027415749) (lf 972891874627551244) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314408036) (lf 945863680062013508) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803)) (node (node (lf 31338833174537) (lf 119860995244116) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771796639890) (lf 101166210285606) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7852679251) (lf 3342691))) (node (node (node (lf 11476885643) (lf 8855391997673941401616) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 16375513183) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 129756465823826) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245757)) (node (node (lf 954848892909928580) (lf 102265856147496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96718788228421268288241696) (lf 7969822176946659196936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 134148203970608) (lf 16443613413) (lf 16443613413)) (lf 3195149)) (node (node (lf 1319055) (lf 1785946) (lf 1319055) (lf 1319055)) (node (lf 131405666967755) (lf 114359142055956) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974509) (lf 8560262142076933308496) (lf 1974509) (lf 1974509)) (lf 3293509)) (node (node (lf 127555698237576) (lf 8265105228598277226574) (lf 127555698237576) (lf 127555698237576)) (node (lf 51133264076821) (lf 13153894448) (lf 51133264076821) (lf 51133264076821)) (lf 8389566549) (lf 3178869)))) (node (node (node (node (lf 872488965) (lf 7084252365015470014480) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 936823495659749384) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098997070630109332) (lf 103366441533496) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577880247)) (node (node (lf 11745222795) (lf 1277980) (lf 11745222795) (lf 11745222795)) (node (lf 105565532897448) (lf 1062958370959122502) (lf 105565532897448) (lf 105565532897448)) (node (lf 794719) (lf 828760191729549360) (lf 794719) (lf 794719)) (lf 2105583)) (node (node (lf 10330573015638220111880) (lf 119858445107246) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1630279) (lf 393228) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 9002920936257845018680) (lf 7584161833) (lf 7584161833)) (lf 3359007)) (node (node (lf 6510092321) (lf 117659958689846) (lf 6510092321) (lf 6510092321)) (node (lf 15101206735) (lf 7969822183543728963604) (lf 15101206735) (lf 15101206735)) (lf 16040714415) (lf 3260753))) (node (node (node (lf 11208302727) (lf 8264925050528321617936) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 6376095756) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191327264458147414166) (lf 114362363281476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872528067960540692536)) (node (node (lf 936836693155233928) (lf 8043708243428550230044) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150619963546) (lf 127550328922204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622460577) (lf 936852081955274800) (lf 123709622460577) (lf 123709622460577)) (lf 8658067521)) (node (node (lf 14698111123) (lf 8855401021365870575662) (lf 14698111123) (lf 14698111123)) (node (lf 1486246157188972619) (lf 107756703318028) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846266603) (lf 9002893916859104002108) (lf 16846266603) (lf 16846266603)) (lf 3211569)) (node (node (lf 100617059360903) (lf 8855392024062220468288) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953392339) (lf 7969930269934786052116) (lf 120410953392339) (lf 120410953392339)) (lf 132507192107217) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 7896071233846752313360) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133053390700723) (lf 12819300408) (lf 133053390700723) (lf 133053390700723)) (node (lf 123159866687700) (lf 13556744266) (lf 123159866687700) (lf 123159866687700)) (lf 9298289549712696230074)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730652) (lf 118756383326216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 114355383959600) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 87971467575444) (lf 119859250413626) (lf 87971467575444) (lf 87971467575444)) (node (lf 129756332376260) (lf 1098992666072973324) (lf 129756332376260) (lf 129756332376260)) (node (lf 1639378441600868452) (lf 9002983993249698086980) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3350935)) (node (node (lf 57728186064937) (lf 119861129461846) (lf 57728186064937) (lf 57728186064937)) (node (lf 51133264076883) (lf 118758396592166) (lf 51133264076883) (lf 51133264076883)) (lf 16846332147) (lf 3178861))) (node (node (node (lf 15944059559947) (lf 8265123208911926280208) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 111057050353712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 129756868477016) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1153060609606975724)) (node (node (lf 188423) (lf 9298023796645367906344) (lf 188423) (lf 188423)) (node (lf 141300197728441) (lf 936823495458422792) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 7453331383668640809016) (lf 7047274567) (lf 7047274567)) (lf 3326221)) (node (node (lf 1564827) (lf 116562057658446) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 129752305074196) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072813) (lf 1098992666073071696) (lf 2072813) (lf 2072813)) (lf 3227975)) (node (node (lf 12550791339) (lf 8855419053356566134862) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045637) (lf 14093533232) (lf 64327672045637) (lf 64327672045637)) (lf 139104664461525) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 8855446079352376918102) (lf 15771984011) (lf 15771984011)) (node (lf 134704738771155) (lf 16375513136) (lf 134704738771155) (lf 134704738771155)) (lf 1135041812513980628)) (node (node (lf 1206980094170578948) (lf 92369446043676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543159) (lf 129749620613168) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605909) (lf 129757942218856) (lf 68725718605909) (lf 68725718605909)) (lf 1056879)) (node (node (lf 12282159251) (lf 131952670539816) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 8707908112678497615880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 8560136028093227171896) (lf 15638257863) (lf 15638257863)) (lf 3178773)) (node (node (lf 8191210140627507527822) (lf 131955623329876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125265038) (lf 882786895388868628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 9002984000946279481426) (lf 7584210991) (lf 7584210991)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 9297861653864642740240) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 81370235961356) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 115461069619256) (lf 48934106587207) (lf 48934106587207)) (lf 7986913385)) (node (node (lf 7600842263877932630150) (lf 123155772080156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 1044946171204460618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 882806686598234160) (lf 1827035) (lf 1827035)) (lf 2056415)) (node (node (lf 1946378259) (lf 7822284274044454305838) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504854511622) (lf 13556596748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1080992019110461608) (lf 9002947957855609290808) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211559)) (node (node (lf 15100813457) (lf 131953878499386) (lf 15100813457) (lf 15100813457)) (node (lf 132505178595473) (lf 7969840197942238478356) (lf 132505178595473) (lf 132505178595473)) (lf 70926084186217) (lf 3342675))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (node (lf 11215908654132681310224) (lf 882786897200971796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973401685) (lf 129755526299716) (lf 5973401685) (lf 5973401685)) (lf 8389615675)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 846751500762972168) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397715736690848) (lf 945863679390810160) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 8657969217)) (node (node (lf 1286173) (lf 1490998) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 1098976173398310924) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 8560226102284798001212) (lf 16846250187) (lf 16846250187)) (lf 3277107)) (node (node (lf 1035923583082487942) (lf 116562057658446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133604958691475) (lf 9002956945263654748180) (lf 133604958691475) (lf 133604958691475)) (lf 9445818464107210014928) (lf 3514795))) (node (node (node (lf 2885787659) (lf 116557896908816) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 14093639762) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 13959397456) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 5704491029) (lf 119858042454056) (lf 5704491029) (lf 5704491029)) (node (lf 1581247) (lf 828737101985349640) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1098993765584617520) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 778273) (lf 116561118134336) (lf 778273) (lf 778273)) (node (lf 15839396036) (lf 9932505108) (lf 15839396036) (lf 15839396036)) (node (lf 16980484331) (lf 8707836091368343273546) (lf 16980484331) (lf 16980484331)) (lf 3506497)) (node (node (lf 128104447402121) (lf 131956428636256) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045651) (lf 11408900138) (lf 64327672045651) (lf 64327672045651)) (lf 16846315731) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1540266) (lf 12818571312) (lf 1540266) (lf 1540266)) (node (lf 134704470319253) (lf 111062620389426) (lf 134704470319253) (lf 134704470319253)) (lf 974951)) (node (node (lf 3154255887) (lf 8264898035527627112476) (lf 3154255887) (lf 3154255887)) (node (lf 4362543145) (lf 936856481008582724) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 891803990382477350) (lf 53332555767837) (lf 53332555767837)) (lf 974959)) (node (node (lf 14429905047) (lf 8855446054063609479208) (lf 14429905047) (lf 14429905047)) (node (lf 178127595151364) (lf 909808493555515404) (lf 178127595151364) (lf 178127595151364)) (node (lf 16577781959) (lf 7969876246530466807864) (lf 16577781959) (lf 16577781959)) (lf 3375385)) (node (node (lf 4362346525) (lf 138553095848026) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 945837291111579668) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 1098997064119582808) (lf 16175194343) (lf 16175194343)) (lf 3342667))) (node (node (node (lf 107762072748165) (lf 92368640737296) (lf 107762072748165) (lf 107762072748165)) (node (lf 1071961176664260750) (lf 103360468844556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 129754720993336) (lf 135804250415315) (lf 135804250415315)) (lf 7852466233)) (node (node (lf 44533509398541) (lf 8265006121918684200988) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001394393267) (lf 972892974609006674) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 945857082320945200) (lf 53332555800657) (lf 53332555800657)) (lf 1958111)) (node (node (lf 6107389979) (lf 9298023799943902789678) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044231) (lf 753676) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033566376) (lf 8560262128882793775160) (lf 131957033566376) (lf 131957033566376)) (lf 3326247)) (node (node (lf 10847144907794660253702) (lf 117660629778496) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 132506252353681) (lf 882786896999645204) (lf 132506252353681) (lf 132506252353681)) (lf 62129454063665) (lf 3490139))) (node (node (node (lf 1140924423) (lf 117657408552976) (lf 1140924423) (lf 1140924423)) (node (lf 1378164161762451474) (lf 945837291984273428) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 6510288981) (lf 118760544075846) (lf 6510288981) (lf 6510288981)) (lf 16980599003)) (node (node (lf 10134659219) (lf 95668786282536) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472891) (lf 91268592222216) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 936857579513495600) (lf 942187) (lf 942187)) (lf 17249050817)) (node (node (lf 51131384569869) (lf 119858981978166) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698504331) (lf 101161244229644) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 9003056046445689634876) (lf 1941613) (lf 1941613)) (lf 3506487)) (node (node (lf 31339370061863) (lf 131955220676686) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 9002983966861419020308) (lf 133605361344659) (lf 133605361344659)) (lf 1153054011731804368) (lf 3228003))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 778332) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 118761349382226) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 85771907383428) (lf 100066832859176) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 1044909887320358920) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1098997064119550000) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 86441664369572614215221262) (lf 1687630) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929465358) (lf 107762072190996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 8560235120479169036368) (lf 16175177957) (lf 16175177957)) (lf 3195205)) (node (node (lf 127554691580040) (lf 8265096221399022469198) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158293) (lf 11945787440) (lf 64327135158293) (lf 64327135158293)) (lf 2007157) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1933500) (lf 74773166424072) (lf 1933500) (lf 1933500)) (node (lf 134704470204565) (lf 11946131506) (lf 134704470204565) (lf 134704470204565)) (lf 7986798647)) (node (node (lf 9731956871) (lf 100066027552796) (lf 9731956871) (lf 9731956871)) (node (lf 106115288719529) (lf 1044942872669577284) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839366271999406669852) (lf 7453313359374526644262) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138689183988937637950)) (node (node (lf 5972959253) (lf 105564793733166) (lf 5972959253) (lf 5972959253)) (node (lf 14295801989) (lf 1098959680723648524) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 7748542339243313807416) (lf 1908841) (lf 1908841)) (lf 3391773)) (node (node (lf 794657) (lf 102266795671606) (lf 794657) (lf 794657)) (node (lf 1513262256791076880) (lf 1098959680723877908) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943791) (lf 1062977062656868444) (lf 16040943791) (lf 16040943791)) (lf 3178833))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688745) (lf 114355585286156) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164807) (lf 118759872987196) (lf 135804116164807) (lf 135804116164807)) (lf 13872528069060857626680)) (node (node (lf 114908697059465) (lf 123155772080156) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010609527555859234970) (lf 118753631895640) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 1062950674377408560) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1056893)) (node (node (lf 12550643867) (lf 131953073193006) (lf 12550643867) (lf 12550643867)) (node (lf 126458200121478) (lf 1098969576328445964) (lf 126458200121478) (lf 126458200121478)) (node (lf 7315742763) (lf 8707908139066776682552) (lf 7315742763) (lf 7315742763)) (lf 3326251)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470404365078758055954) (lf 891794096254402580) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 111225898279995991730552880) (lf 3293533))) (node (node (node (lf 92918464454791) (lf 7084369458605781860368) (lf 92918464454791) (lf 92918464454791)) (node (lf 133602945163411) (lf 1062930883168428052) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709622509781) (lf 114362765934666) (lf 123709622509781) (lf 123709622509781)) (lf 16846250203)) (node (node (lf 12013723795) (lf 8855220874082240544808) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 107761266884616) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 972888576092618800) (lf 1990885) (lf 1990885)) (lf 1157563658807279808)) (node (node (lf 103914386186389) (lf 1523770) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906513099) (lf 114355383959564) (lf 15906513099) (lf 15906513099)) (node (lf 1639371844329750628) (lf 9002956971651933814852) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506491)) (node (node (lf 57728185999399) (lf 123159530176596) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970819895442) (lf 107763280150566) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 7852679219) (lf 3178857))) (node (node (node (lf 13624369291) (lf 9298113855443775946768) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 882798991828877354) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 134154512400466) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304224719085)) (node (node (lf 116558702747780) (lf 105564391079976) (lf 116558702747780) (lf 116558702747780)) (node (lf 96718788228421268288176160) (lf 7674692286165279014920) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676933) (lf 1062977062656868400) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 1564833) (lf 1835104) (lf 1564833) (lf 1564833)) (node (lf 114912858300559) (lf 115458653700116) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 9002983999846767853648) (lf 16980484325) (lf 16980484325)) (lf 3342661)) (node (node (lf 1400875) (lf 8855401038958056620110) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 13288128560) (lf 64327403610181) (lf 64327403610181)) (lf 7852564565) (lf 3277173)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169894) (lf 972852292678778888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 107764488110136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 13892706443) (lf 113260167282716) (lf 13892706443) (lf 13892706443)) (node (lf 12886417576) (lf 936859779543466058) (lf 12886417576) (lf 12886417576)) (node (lf 778331) (lf 936846584397054000) (lf 778331) (lf 778331)) (lf 2105567)) (node (node (lf 10330573028833030750228) (lf 123156980039726) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1468229559387799623) (lf 12348489740) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13282160193960349040680) (lf 7969930289725995352120) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440927)) (node (node (lf 10805813393) (lf 123157516910646) (lf 10805813393) (lf 10805813393)) (node (lf 16174948559) (lf 828743701471100948) (lf 16174948559) (lf 16174948559)) (lf 8855513644349823500462) (lf 3162451))) (node (node (node (lf 13355786375) (lf 8855220860888101011472) (lf 13355786375) (lf 13355786375)) (node (lf 35737416572945) (lf 127550328922124) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571222) (lf 115461874925636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056315)) (node (node (lf 114358941237384) (lf 8043735265026314502172) (lf 114358941237384) (lf 114358941237384)) (node (lf 9224227823600260169882) (lf 129749620613212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 945859281344233520) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 1056881)) (node (node (lf 12550627467) (lf 8855446057362144362542) (lf 12550627467) (lf 12550627467)) (node (lf 1486237360290619402) (lf 118753161773068) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726091) (lf 7674755365147364638780) (lf 15906726091) (lf 15906726091)) (lf 3244337)) (node (node (lf 127005875364007) (lf 8265105220901695832128) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 936830092528189460) (lf 133605092925651) (lf 133605092925651)) (lf 132507192074449) (lf 3408225))) (node (node (node (lf 92368171745412) (lf 8265006115321614434320) (lf 92368171745412) (lf 92368171745412)) (node (lf 133053122240658) (lf 13154115652) (lf 133053122240658) (lf 133053122240658)) (node (lf 14564376788) (lf 129755928952906) (lf 14564376788) (lf 14564376788)) (lf 2072701)) (node (node (lf 14161436819) (lf 1376296) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 9127559176) (lf 532543) (lf 532543)) (node (lf 133056612319460) (lf 1062963868517138480) (lf 133056612319460) (lf 133056612319460)) (lf 3219847)) (node (node (lf 103364831715482) (lf 123157785346106) (lf 103364831715482) (lf 103364831715482)) (node (lf 13960298692) (lf 118753430536204) (lf 13960298692) (lf 13960298692)) (node (lf 139104396091627) (lf 1098986069003305028) (lf 139104396091627) (lf 139104396091627)) (lf 3375425)) (node (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972369477) (lf 11140825126) (lf 48933972369477) (lf 48933972369477)) (lf 16443662547) (lf 3195245))) (node (node (node (lf 15944059559941) (lf 9298140877041540218896) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 115455096930352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 134154915053656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606910140)) (node (node (lf 450583) (lf 113260972589096) (lf 450583) (lf 450583)) (node (lf 141300197728417) (lf 8560226073697495678984) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274535) (lf 7674692312553558081592) (lf 7047274535) (lf 7047274535)) (lf 3375377)) (node (node (lf 1826971) (lf 123159127523406) (lf 1826971) (lf 1826971)) (node (lf 131405532684431) (lf 134150351650836) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 9003056057440805912656) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 11745452171) (lf 8265123246295321624660) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 14496235568) (lf 51132995510293) (lf 51132995510293)) (lf 1135041812513980628) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p30205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa06175828085070bac14142bf85d20afa15bc2e9056d110e2548442888312a4220443f895210fa13dc2eb04f509fe175827e8c130274304443b895210ea21ec4a908790c0e173830286030b9c180447f894e11fa23dc4a708f511e6253847888fb129c23e44c1894a130225fc4a5097d131625284c485b3068416c4ded895237b26fcc2eb1bf13b3627886009d97047c764c7c10e232004388422f83860724286822e9d8f035407a4ec5804e0c42761c4db0c011d36400874c9d83164c2e44ebf826e056a75ec70b0ff115ae2af856b09bd3aee024851306713ae6050809d00313ade24e86c909693ad65c98cc102922d02477c8ef07c20fec1fb8baa9d270b0c74948ef91de0fbc1f58bac91df2f0c2018d5285170a2c147828711dd0a2e4cc828b11ed3a4e2478e929d670bb404c8dda9d63063c1618eaf8252054a756c3ef1aa93aae277852a9d5306443e481530e371dac38d4e93833a3a4a715ce2b187e2dbc1f48c428973127425c4ea780560c6a752c5090a553a8e2c7858d09bd3a863e087ff90021ffa74fc49d0322123c25a4e9d8a12149a74dcbb11aba0f8c6ab4e9997a2357c1f68d889d2f1a6c351867c9d2b17ac06f83d49d27127436484b51c620bda748c54b09bd0aee17482ba8e6f14dc03384d103f21f543ae87369d1f3a2c746c03d03913a2e288850d0d650ae60fe82b89d1303541ea4e2b9c562ddc1f28b7a9c570ffc1f68c708fb71b2c71546ef8fb61eec3774e878052017a742c2810216017a741c5070669372e28481c48e73372c39c4223811e088a15ec2e905793a0609b815e9cff067c060423185da08c273ec2e703420c0273dc22d1cf3166c2cb84de9cef019c0fd43078daa0c1a73ac4e7062139ce1a9837506cd2b165628ae7015a2ce2562c0af01622b124a2c28d0526251235cc6b90cdd39c617485dd0bc20afa737c025062539b630185df08350c4e27583128eeb1eec3ba470b8f761c2a735c4f50cf61802710c14b1be63884734c7770e1b1d7438646a783461a9c34c839d0989399e26c84db0cb9399626a84d70cb936be2898dae8e67113c25a47018daa0eac26246158d9e19fa081c39303361b1424e858705ca023c15087bd0f8620543f7871d0e72204c38087ed1cc2088c05980b50b6a16dc0fb84ff0066019c00e853709c607ec39a87330f761fec37387cf0e52002c26881b1020618540b78697024a18fc15e4e638daa06a41824e618b0e0b9411e808f0441397e04c80c085b30b6472ec6cf0609396e35e82f49cb312743628393096d395e0d283048e8713ac18744c78daa131a062c8070e8502fe0628175017d20d611b82411069131e25281a9098d395662384e91891394e06f83d884d30b8c1344e518dda1dba717c2df1c5d393e010830e9c9b09b46d74e4b803236d412b827e9c931d7c723c8150e71054624e84b702a239163df8717901e1c5a721c64d0c96137a720c5430b3d38fe17383069c7b193c33f4e3b834a031271cc587046e16da1c2c4ab014a0e1271bc653078611ea71ac099017d38ce24e819d1c5e12dc718c7670f8b1f1c3e24e2f833a0be2716c2e90cb238ae2c686b2898712942614e29894e0ba432d86b29c4f06a41834e258bd6037c12f4e23813238260d280ba82c7176c302416182c205c40b1455b89a238242ad4e218806031c0744e1f8a0200dc1924e1d80ea1364105813b00311bb640486ec9c37164c2e64e198ca21aca70bc6cb0cf93856327867c9c271ea440a870e9c23198c2ad4e0f8db61db2706c4d30669382e2688e098fba201c3e54e078cc610042fc4e058152016a701c5a91c0314d42ab4dff8a6e155a6fec30f0ab637ee3b887e18ff61f826fcc623021e09fa3c2c785100e1db26fbcaf5015632c26fac013001e016a6f9c4ed004e100c1894df18bd2196c1304def87de03240744ded8c46043c21f47098fd21c226f5c785100e1bca6f4c14b0111379e090863b1bcb1c4c3e388029bc710540314de1873e377e2c885cc9bbb05d40b982310d560a026edc593046103de3a488150ff903c6327847a80c703dc00880f080c3018c00680609bb312942634dd78a120794139855d808a07222acc55d099215622e8c7d701dd172e2e5869d0ba1375629a855a9ba7137c2cf85dd0d653746266851e8faf034406781868e4b1f5c39243858b3a0e126e7c2ed045d1a0e255859d07111a0634086990d051cbe25583848dd71bac39747818f761e026e6c6970b6e204c6e5c8150fd51de640387848db71b6c3bc47d7900e1f5a398c8070e611f663bd87868f4b14dc0fc46e58dca1e9236fc6df0fb11d1e37287468ef71b7c3bd4dc9873a118a6e3c53506811d163c487fb0f451c9e39388090e8937162ad8dc38f0a201c3ee478d90121c9a115c2ed04551ba6374878c9b831afc31b4dbf88260c6a6dec8070e4936ee3e18db98fde1c026dbc109021a00626dac10b020e0062182c2e7060936ce0478239016936c62e684ef0b9d36be02481c890171d4c40a880a85ef0b7c17b4dad80ae016400c46098d421a740ff822e8c07182426b86029b5716bc2d68d369b53034c2f0825e9b4f05cc0bc815e9b4b05d40bd815e9b4709b414c4da189b609540e54d9f81a600626cec041008a061a34fc69f0d32050c23d401f803e367400e8b089b3b2b3400fc01f00462b0a6cdc19d05e9) (ReplayFast.packedGroup 6 0x9a27d4c02900b63e9e00a80ee9f470d1c7d14fa5820a18643e84fa38d321a747d0c47d1f3f05ec3974f9d852e38fc7cdc69b0d3a3e5a3abc7190ead1d76388871488db07fc6e742a9855211b43ae87569f3305ec23e4f4b836608b411586ab1e953e4634e8699014a0d1c118838908ee06dc0da8f909f2f06cc1188f4b83020a0234fc1431e961a7a7cac3bd1bd93e4e2898049066d3e461de83369e9f0b347a74f8f83fa3b8e0528ee29f1b020c7c5c6fd0eed3e260fd80331f0f002c39a4f858dbe1dba7c1c04d035a145c0f94d3b8052396c00c4ba79a9a2e9c2018d3a9f033b5c25a4f0b8c9e3c2a74fc5730b99048e0c8845101ce048c74f4f7f882e0c6a77ec19d1df93df606980f29ef7135426e86049ee3080c7b84f798aea085a7bbc6d5035213127bac7ad0f7d3d4e38c87669e2f1b3478b4ddd8da237727a2c5911e893d3e7a981fd060a05c40ba8f4e9ee71ea43de84b89ee3094c00c4f6f8da6395a09ac133026a36b2127c0fd01f6093c3a386e29e9b04a47a64f6d826604d400c4f4d858e3d327b5c1a51cb93da609c815e9d9312e4091cec902453d9e34d86a30cfd3d9637e87e69ec71b34328867e9ec3186c35945e58bca1aca7afc6d306093d7634e82309eb71d9c38fc7c509711ba6374871e9eb300fc02d47058a92082a35ec08f0b0e1c1217bc2c90d7a0bda7abc18d1eaa031616380c49eab124435d84b69ea707f434c869d057a05ec7934f518f861fa46dc87bd1c8e090c04785871c72088c0ec80b4820708f40814f4f9e4e1a9415e4f4d8c8e0aa27a5ce2505753d2627c831a9e8f1b4478b4f458da6173a7a1c7d50ec13d060d982810302376a776ceed0b693cfe25c8ec902413cf6076815c9e771b7c3ef4f398d9a3bba79bc2010a993cd602c80be9e670bd477581209e4b36d4140483581260dc230bc56f09bd1626792844283f315d42e540c58c8e04a417084910d76064424e87bd0f7e1d4c38b87d505520a9c0a981550ce219bc41a80670a6e175c06385570fba1cc4062872303f2093c30b85890f9d3cc61c982451df93cbe3688eee9df3161477c4f2d85ee3c140594f2b8caa04ec12c82be9023161c11d88109e530264793c1fd1b9d3c9671282be90233c243f985b48e371c6c4084f23834e026c0614f21825e19241544f1f84a609ea78ec20b04253c6e04c8e7e9db33b6425b4f198a12071a78bc1a309893c5628383809e2704e423e4f11877a11da787c58506dd3c36095848b0c8a11b2785c34708f91a1e72382208b73050c32d847c8b6716e434385b29e13063c783c6c705ed3c1638187669e0702646e74f018d920bda77fc5770bfa19f277ec6c905ee3bee71884b69df302441b74ef789e214aa77ac7e90b6d3bce2be83669de3193c23e47f38ed21fca777c1a707561312776cee709713bae38987669dd312dc773c7c50fe13b9604c81fd0b26373a771c59d1b9d3b8622b83369dbf13cc283852a9dbb0eac6ec4edb8dca1dca235c64508d53b663388ed78faa1efa76ace591d3736ec05a4e8583b2300a183c2e7060d39ee37387bc9cb700e401d81869c97002c38f4e3389de149a3e8c16f0fa11c1605985b50e0a1fca713c591070d38862c885c69c232fd42768c069c0f1aec6f4c491096937762ba8e1a9b67164c11647598eb21f226cdc0df0bd6098241ac66f09d219c2081c2e9020520661758e4a902f0bac742481585da39ea0a8c19102a1204e4778e9a8e671b04399480f804637a2406c4e91c0d20262748e10900f0b7c7194801804239d23edc64d0fb5088e172822285730bb415c47fb848620d2380c4a50e011fde16f8e5a8fdf009c71047ed8da617323e3c1771bb91eee3688e2685f30b7c17c422185ca08823d7c1991b6512de24e84b684d70b8c135421d85ca0872133c2e304cd087e172821e8ed70b7c6cd42f585be0bd2179c2df05e511b624f846c86df128c1b7471d8ed61c723b4c76b0ed11d663b587588ea31dac3a847058ed61c120b7c7c702dd1c663e387188f2b1f1c3ca475d8f8e1eba381c7c70e051c4e3e3871282631d7409847418eba1d0237ec75d0df91bc63ae86f080171eec00547b78f761eda37dc7bb0df51fa63f787ec8f271fbc3c947ab90021eaa3eac80f10191eb640787ac8eab203c3aa47cf902a1f3a373c8150dcd1ea640a87a88f2320543c84753902a1d4a3a4c8150e911f4e3f487f68f6b1fa43da47b38ff61eca3cdc7fb0f351e263fd87888e7f1fec39f46f78ff61bda3ccc8090f311cf6404873c8e47201c39146d9900e1b623cfc8070f3d1a5e40b86968fa3206434b47cf90261a5a268c7d109a11f363e784d08f971f3426847238f961342390c7d509a11c7e3e984d082df1c840b7471d8e4605ba38ac71f02dd1b9e38e816e82631c54098400b8dce002a371c6e300151b86370800a8dbb1b7400546d98db2002a75bc35306e60d9a153c2e1054d0aa617082a888d7127c2354429894210a2215c4a108550dc62518370896b127425a44b1893a12c2259c49d0965129e0ce8eb681e3129c078430783520c1a726c5131c9939660cd8e589c5f1b247174ed3834a397a729c5eb1ca53b460d184c29c1b00fc7064e37894e38da6edc2ed1bb53b3e2798dbe845b0bb4116438989560e2223bc4a708ed0e0e2558382870312ac1c0438789560e1a13ec2eb04f9)) (q (ReplayFast.packedGroup 6 0xb5c7b545958b2a137a887c347221b3e8c262817102ea11f4885c6a50e5d1bfe11e808f07261bfc72c48078d92201a884c091072216141b8510783521b5426151058d3a1a9433e51038742440604d90ff834a0302856c7c90ed238ba7b9c6c1032e3dcc7fb50838192420a536c4272055129685684a514d943f601e805aa1f71ffc31b48c1848602d245fc5e10c011ff645f88c08f531ea43fe50a388ce428c83d50f99166112445b50f7807a3f9a87ac21b0e7d43ce3bb86fd20b943c606980ee86470dac19150ef8fba1de46e350ed89fe00cc0ec81aea1d7067436482f91c62129a874cf8b061d1d76008831a823b1d7408e46e98dd241ea371d0dd019a1b8a873c02903c642ca872c02d21c713dc18d50e19dce16d286fc57d0c054376233908ca1b7178486cc0d304c1435e0a780869b5309b46d450978bc2425a86ac77306190c8e01b850106453af62ea8ebd1bdd434e233866313c921de33188768dc71b9437150d19d4218ea867c7850625433627c84112045432e25484ab215543262028ea6a18f13741ec50c58cbe1802861c0790a960d4a860c5e104c142de2c280910fa13d0e12290b68cdb3d0c33650bf85060a6285ec02d082603ca75ecebd0bf126fe71f89bea1771bdc25b4fd78126162c7eb50b98192175472550b78d8e16140cc83910ecb1d9417c4ef58d8a0e4c72c86f79dce16da370c6f70dc11d9677a8764a16b098c14d50b3807a017a858c21b035d129625284a9215f11547f950898a3e422402a50ad894a12a423050ab807e0cca461c6cd1da122fe4618483117d41fe29a84eb20fd42a61d48f468e67127424685f50e663a8431b50a788163a9a70cc6cb1c313e167c2851ea14b00dc0d750a3899e0eea850c0e90e121be284fc5d5101942763528476a137193c23b509980d2020a84bc2ab04c1371e0348dc6a12b13f401a83229f9b13fc7e6509384da097a6e2c6231fe10d0603485351b8a0d0215bc203027e0ada39fc1af04921ca639f8728a1231b0c17a90850c6d423e2ef8604a11b03342ec83baa11713d43035089847a06ba843c6c30c6e0be4842c7691009420e23383baa1031bac3bb507f862237ec2ab506589de419283ec537101141ee0348467068541e627e85a90a3d41de27e851ea0b7416c3ef5075807a3f0a3ecc7d906811cd639a86fb207d41ce11e8245124941c62ef83d4a0df13c4208831aa0db1734292506b85d20bb483342cb8cce0b2a834c0210622394402a5067842e083c2a0820aa0cb170c29247158e9a1c52831cde5023d1ce611e8fc90e72088a493c245047a249a52ec2eb05ce251452e5029a0522592830c4dd0c01297614c8a5ca0bf097412d84db002a072a82ec0670105416e36f851ea0b313640e5505785d20bb43a7c54b00f2082a38fc71f0e9d41562ea83b8a0a71b943bf50518a2601240e5431f89fa0c7a827c42d209b00fc19b504b80de14e41a1504980d2021a823c5df0bfd3b3e0168ecea08b25b411c8920a087178412e50418586258a7b2c8091eca021a81fc067010d40f600b80f29cef14dc73b4f7f805a3dfa81dc67b0c0540e62788604a06f226c44c82c5115540d61738298a067052c450503189fa0c9601a8324a05f10b4744502d8a0e0cda815c5d9019a0ee2814c919047625e2813c0d501e5409627c84111d4d3dfe27c8f7ea04700b418d502189f23a9a80fc4f31d4d407617582ed203700f40e14fc98b0e3f22713c3a71c4d3fde2268ff6a0330b8432387cea02f05d40bd815aa02b259416289568e931d243af4f2d8d8e06641228f2ca027404c80a89cd072221aa80ac393071a2192809c86d139e0e3c4f35011913a25ec1638956a01f136c19a83cd088517962f485e4a01b191c338446d80323ae4236500b8bf617f473c41b79b9e08c410081b709bd402634d8440a00f1a6c35585c886df066c048836f097140160cf815ea007050c32d847a9daf1aec76b5001812a025c00c4fff8d9a1312782cf0505f10a9e0948647054d3ff6366857d05a619fa7fdc62105053fe616a83049fef040430884289feb2b4c61681df17e13fae3e087c30ffe1fa431d868f0b611d463a887c89407122c2448a029b330a347f54d39851a03fc135c61304d534de69c8d370c5e366269cc62b0c6234e27f9c44d13bd3fc608784429e7f065c79f4fef832e04827f6c6110c6d3fae07f8fe0826704cc0ad4fe981ba03640c34fe78056017a7f2c3bd08753f8e007801300bd3f86360819708aa3cfa7efc6d31bc13cf679e8fbd00313f762ce80a5070d3eae0828faa9fb705643eb4fd98eaa1d827ebce4904413c060ce8f009fab0b6c7e9c57d042d14be0cc8e610d8e391c3af82f88a5b14b4269852e8dff36ec05941bd814206f4118469f8d321a7a089c19b093a02d437f8db90dce1f0c08984b89fa30ef421f4e7b893a112c0808e7b09713f167e2813d04b53f3e27a86009f9b00cc0d84faf8b3a3eba7e5c18105053f167128fc504b93f2611e85b48eaf1d5c0a94df184c237c42f5847a9f8f1a8c30e86231d1211ea7e2c5e908f53f0e014805a9f83041c13d436f86de1e4c3e14fbf85a23a027dec13301d605727ddc0d304b53ee608784409daf12d476b866e9f6f0f642104fb58c02108276cc6bb1db13ece11881b5037a0a6a7d8ceb904613ebe05282309f5b05ac05a4fab8c32) (ReplayFast.packedGroup 6 0x12ca405c80b201912ce229811e88a3114424784b2a4770ea47bb52398b1e1644355844508a63fcc90489d7077e3a8a91bcd9b04fd48d61468912a0c7418c31d52338d6e062c22980e70bea48b2918c0e711c51a163428442a3a703fc8e94429851a10a2917c7950ecd03de07b80888e33136c26e859e823f039c0ca82c909261fdc3b187670e221c6408f522d81fe184c8f7522b817e03048a38fbd02ba00a4800522983020302342c6850881489e1d680be8853065c8f48ea108aa1b042145225877e10fa911c1391c6d48862b8867ca43f15c42e5521d866a371290dc19f01360e84060521987860d1c23b51ad9d4218e208fd1ad023d485e2818526a42b140c2925213852e45a22cac5990b29482e22b920aa423043c9088dc49bcb379488c41058ffe04142f78feca42317ac141520f8de6021a906c1b303dd482e1df9209887e10ec0868334a40f17ac26f4f9d852e3e7430cc1b30f8d10a638f8d991f060222082c619020a1a9435587ab0e9a10a27d5c38b1eed1a161df84628c7b36dc220442988523eac1d9824d0bd918e631e86850c71450e8a181db1fe948162fa866ea3ab11048ea843aa4070eb42e5520182f2110a38dc19701fe12ca0a9c71b02a547fe0808f32a3fb06b40f64f819f0240328b6c29322d947de23091f708c547ee35d8f3ea3f3101422151f7877a37128fac1df03a22f828f9c5230ad943f60f690fd03e947c62fe9104a3df418c31b51ed8c2640628f5cff109f547a622a8ecb8d8212e22b6c56d0752172a259cecb0965479e0558122a3cb043c14151e39152039c4c34ea99d5212da8f0c1b303d9477e01f8382a3bb1b14376471381fe1afc6cc8fef0b5e1c4c4018088a3b71aec24684b4a3b305c423d4e139c2604828ebc4910592129a8e3c197238d475608483d68ddb03fc79f415182d2054236ecc6903be2b62134c0ff04d1015602a86ed0db9474e12682689df711f423b813d07a91dae3648efb0ed54746360871e88571844215471f832e1c7a8e7c6c5097112c636284b0a39b07bc0d991cb853207d238fcd3908aa1c7a83bc10d03951bbe3779076a393184c146863aa38f1b142d884b8a38b37940905175a2ea07ba330c6610f9d470e23183bd08c147062128460a37f140419351bd821e0a0216cc2d90c0546ee01590fca373005402d50a58a0242928dbc25f0575461e06d9186a36b063c16487f68f5b1eb43b051b3834e0eac06051b18d3a3bba8d7c3bd200546b60b48152a3570b840948647230546a619a80a1045545568cb804922a906be28080370e5206ba8d3c13b1b5946960ee81cf17c1468e3618f329b570a344214953851a254a692cdab1a4a16ac69151a183b6073c567519f87561182799c1951e65467610d8b64a33700ec221519982860afa8cbc049038d465656781d315c1464e56e81d117b946467bb90128e931b0c0ca8748a31f00cc728518d88aa26428c5c6130e6546260238435066d461e1568260a30b02bc59651838c2603fc3e8518198f6074c5ee517f9bae061a8bec03d00760a0a8bdc6c1032e115425c47298e5a1e0470f42478e52091a8b9d17b0b5a45ca8bdcc870b5e31aa8bcc0211bf945de0ce8f5aa2eb06cc14c51738b5631a23a4cd390e920bd28b8c3ab08c53b760d38edca2db06548b6516f9d9612e28b6c4551eb545ae0c080ba894f129c718876a9eb71b247ad876a8ddf1bbc02a5169834a38fa8b3c0351ca136563168d94a2cb3fa41ec50d1a1a212e28b1c1b305010226309863a810b022400180849ca300847285161807e3a0a728c0551ca2393a8afc099045516c63e187e90b614576149896ca2b7089c2cf46e380d21b8a8acc17102f602ea0adc19f02b5455e01f8334a2ab16748925153804a45467c2830ea29f0de4892514d81d200240435089833e02ea378c0330eda1ddc3b78dbd0de21b7c844514b8d4a1a7433f4ebd87de3af20dbce79036d3b260cb8ec89cf7065c73d4fb381423eca35ec23d0d7939ce2a18e729bfb13ac6fe42f383320bca399c6b70e650dbe1c7836e8e73161c39c48118d8e2042747d01d1d1d449e2819126a23b036c88e46ff83361bfa7b9c4491ee5420e1f490829d8b139c7624e1985d238628a4c025062141e627190789c07138c7014a03890a280a297c2450a5d3cc60cd8f30a27b079c89e51218da638fa085c10b22413fc63118ff09f9b07647e650a789f2429a153c2c7054d40be204902e9ffb19447fe42f7831e0bda7b4c1a31ed13d560c88f548e03069438047bb85ce1eea3b5c6c90ed5443e1ce910e9c4f026c713514782e205ec060514589ce393a8a1cff503ba2b823d2c0670f4945063eb80f4a27f00a40794fb98c463ee289ec4f11d4944ee28185050d653fe60d08ff88e67113c39942698c2609a289cc9e110d20e3c4e55137827211ea89ac1a3098144ce015805aa2631aac35285ed1d4544be0238332a25b05e40b9815ca2570f2423d500f802a042480751298a860d4a893c53b09de137a892c50b0669448e0218186a24306e41404b3f83b607846014aeba2422b2656480ad01622cfa564cac9015e2baa890ccdb1c932bec0558b5485e708e41798e490445447e0cf8097030d44760bf817d2237179413044ab8956026c0c35119832a047a7f8cff1021e101c2205117893244563d987a2a227226c0738966a223))) (q (q (ReplayFast.packedGroup 6 0x99a4dec6c70b6916ce77385b292b732c4675862d19dd25661c689aa92931b14776493b88aa26ca498c19d0d9212e47188f00925f0d1c1c148a383fe084a44fc4630782118244ac0df083d22160fe813705a20af2338c1fd05a608420a9c1530ce1212e06a85ec8eb33d543ac8f4c8fef11144de471f89ea22fa358c2db1c791abe35886af0a8a082c93f8071030d18e649d8245125d0dc62fa844f091a3b5a036d29500da42a494a857500da4a7c1b8806d0d3a3fe44b24371910a08e449a888504724a542c88931110a0dc422a82931eb50dc603682d1042d01b694a806d0ae60dc42dec2d7042d0dc6065888486df0e3c4d540cb81962592150c3a906cd0226842863880db4a54044923b00d904c66fa81ee811302242de881f115a08e444a408981122592082cb4b01562bca044c089019708e448c408980da4a542de80cb0262211c04490450b1a163c2c884b31096128c0c587f70ebe137c08286b70b22163c2bf86ab109a211490590190c22213a082c18b0fee1d8c25986b70b1e163426f87ff0f561644355884d2416213c22681051a4e0954421413180da47cc94a40cb8b7a2152044d073108d01b64bb9131252a1644442897b00da0e3c4b7406da52a16444a4819723d21ef43c884550d8212742bf8893113e0b94047836f06e20c740448897051a01b2044c69d0afe1aac14b83031c7e0b340b9889904fe40646cd86111b8a228a036c19723d21f043ff874d0f7a1154360849d112e47b430980ff0e3e09a404482a10f9e18dc37384ff0bae032c32286430be601b409887209293065c8f487bd0f221d4c22a86c10d3a4a542c885a10d4a15fc3558949050a0a341818e3f059a05c40b98f5705ca023c951836f06e20cec18e895912b609fa4acc0c5128525260cb91e90f7a1e443a984550d821a7494a85a10d4a15fc355894901220dbc1b8833b063a256414b83031c7e0b340b881731eae09fc172895b849a366c1538dc508fe256c9358e7a92b302443608197093a251c3e0874d0f7a1a942bf82e30c2603fc13490190dce255c1268125059a0aea4a4c7c10e9a1a742c885a10d4a03144ac82cd06060c1414b81711292474c15d51c59b363712898c5bd238a493489852a5806e06c2926c5bd252a16448e2845512ca08e49268931871e24c28e2c851208a065c42390730d920bd43b387c510de37a440d4fed820247147f6529f85b61a9434e929e9bd31adc22a8de89017202c7a6529d82e6130a928c23d126944c694e896a9a4f11347fb8fed076617bc89849bd8c7a42ba4a0c1f504e607ba493c71924a2181242dc92710b626f240ec1950316207249dc92f0472250242dc239127520e641c885a9a47348c3158d2690eb347c6bb862d1ae920e643a823b10714a8e0628958a3db225c8f68898a49b0a4c9264f5791263d5c48a4f5b833608e47ad8915058a248a926c19b047249347ad4863833a12e2420c84110c515e62bc84dea5431f54335529f8afa19fa30ac2d70afa1852868c6c10c221124868525581be0f5a822c293108d21ee822887a925f271411e892ea37f00dc8df485785260a3442b523392e22274919897aa0e72154164881a938305c4262493d873a3dda494c39312f122162de88489083210411d88849103366c6f6487b90b24a84436485d8b76495241dc87b10ba20ea41ec881107921ee43d823d04722702440d2a3048a4a7a43dc929048a24f241ec83d1101217642e823b10f541168399044a547270c11c893ea54308ec41b529f847a24aa94ec239123d20f641e823b10bd4a6e22a845313ad4a6606a8418a52f2124724cac91c914a562de91b1923246c44bc5293847a27aa8d8c23d10911a1614989648b7b46c479785bd23621aac34283ad03f248a40f481e7050148e68578d1e8d0b46c42ba85bd23621a74342916903d2480a342c9450b7a46c490180570b2244942df81e90a4648a491c868518514a3e1429169128946c68d8928ea52304d40ae528fa51e25e27c0c4911f014a3e34e928f22d240a2947c2850b7a013434e9029242625dc22a8713128d4a36101807aa34f04fc8d3525f8426151492f528b834e026c1d280c0a5130a64943cdb50505342668485ab1a0d4a1636382f4a5070b0410b528184fe078c141527f80ea49b293ec4631851497e929859f0a1a07b26cbc5ad1b2d495e36182f48b7b497c05f85bd0a76495a580c26d03dd2bfe57f85af0b562c0257fcaff0b5a2c1a93dc09b070549e604b804aa2cf13ac8b35277808a491293ac3c1087d1ba628086e8a4e70e849295271928a30a2937c453089a274a936c545041549ae095812912b949a613090be9bb3069c6ec52679f7242ba932c4f12429498e2799214a4c3142c198516b82e645aa928c4d324a1492e8bb924aa4bf489c05f82130a8a495e1d09256933b040407f899c9033042c40c468588c21aac3428ea2a4bb084c10b82d1041522be0c588aea4af167c9299256a4b7276411d8932a4b30aec10552578a1a07ba92ac4ef2429494e35886a50d5e1a7489d921524a313542cf494d8c222532927c4eb1ca1493644982c91245491635886a50d5e1a74922524b932208ec48f524980860cd2923c3ab017d491674581caa487140c28681f2a483106c21185df0c0148fe20c80d501dd48f60cf914702b948e622a9238a45305cc91444b38526) (ReplayFast.packedGroup 6 0x298427984f713c60e2c2e585a9139d278e27b84f307162a1c2e585af139f128c24f849d139e279c88789e294c300042798a708003297c53a8a6100014cb6251849d26592a1624f84a113b92986251849d09c2288c3b78799072a16bc52d4a2394d60c2a50ac49f094210b4190834713b90c8625184a1139104b6251849f2671000653a8001064213bc09684e11c9e2852096c7730f6a04b45128a2107fa299a096c76d0db6135c27084a309420084530812d07ee0ff42018ab71562294c81781fb153504b63b987b509c204b4533934301622a0a190c4e114462af41fe934301622a12000c00114e900c624f89d4800304b427084a309420004018803f14d60c2c3b687730db61ed41908a67153529ae1fe8a6e800300047e18a6aa6830ff455b4a6b825a128c24e8a431be61dbc3cc83950b5a296a533c49f093a4cf2530c3eb269104b69a28a70800302a426b84a3094212749a583f708060fac09683970f2e1e6436d876f0e8600041908a611486299c8178a6a825b02a427084a3093a4d04096830ea69702a42709342a6930c4476d9347893e12842ea83b4a6834d049a2c4ef14e54d0e251849d072e4c041855341804a28fa53cc0af14f1445624f84a10baa0f9c9a0911507694d0624f849d0cc60f9c24a533f834e016a99ec66309290cf6251849f0a6a0cf218fc4a309420c7a99dc02b03d2017299cc069067d4cde0a59331266b445424b53338296125a998c49f094203241db532f867e1de43d8532d8b520e52995c0d500314ca636d9030a64f128c992c49d13991cc636884be83f700d4190412da6020e5a035c73100d607ec09686d8a6471b3c18143438a6a0d0a990c5f50c06364a25bc6c5096d1dae0ce876a8c2f158c30b531f874e02646ed931b80924c6a6cecd9d03954c760298848a637144c19a5181a3022ffa98cc61f08814c5e26c84d50a554c561d484c6a627179412e531192f617d44b8530f80a6222a3abc1290eae3d328bfd17f1bb54c36009809d0392376a985c5e70bc61aca984c3e7187d4c1e1f58c70a60b3a0c28392490092376a981c50903914c063cd8770a5ff17742ed86b2a5fb079475252198ca64862782c645090e19aa2bcc4ef0a49159e2b385789a5306647824d0f9a5234cc1f58d0ea5f71844226863aa5f3069c36a8e3ea5ef42646f58dc69e0b3c1405a52f5848a2d2a215c101089a10aa775ceeb16954bce36292f28c671afc1c992f30f821f0c3ff87e90c661a3c2db52f383360e4c25c4e2f852638ba47dc19f02b9235e21c8047066d20a641488d7106608e447d485b8bea25ea41cc85b1071075e5f88c0303ae2f4a978c53f06a54bbe198926125db143c35952eba2761492974d2d50a594b9e36a8ff891a30d8c871835e90532344122823b10512346468823d10594b967c982310b3a4982971c39d1fb94b8600c8eb9007a08c296fc97910924b761c8896ea5b7066478352d99e0a02ca044c19901114b5e278852509b640e2926c38b24994b560f585090a49495626d8524a49b3c5c3014b97972e495492652d389b64922666cccd199633d42018b92998f0ffc66352d180ba00e401f83869e5b0e4479652cf999633941f68b92a59b0b6c2be8680a5971a9434c85c8a5931a9434c85cca58f14842918e42a58b141c29452c383ca14b2377c0350b56138c0ef86eea1771b140c890baa583052c0a78b8491fb23d444582c311ed23ce44488fd058e23ca4e2c6c50d762712495c9110916223a46ac92b11a948964f489b3059222da8adc54522b53d6e2a78f5a903b064c40e52118c364892134c28d04d146f63119210906b162c41a500f8c36403a8cdc6232379465e2899196849f03fc1275155807e466a776ceed239d14362869154938716ec4e152bf93ce278c24288b8a57b110c23052bb8a16137a3efc7990fbd4ae60d384c4a1e70094879830e99f3256c317863119f14ade008801500bd4ad628184f30a512e5e92683f707f22e5a959c03f224947ce40988ef07f20f7c5e34937a3e64acc49b823313694ace11b824112494ac6285837b22ad4abe01e927ea55b1a943558443232b05e423d4ccd999a2e5c1fe8b86999b10041ff8ccca1c332c465a8ae7191a07648f44ee98d8a43842584af5813202ea49fccb11a5e077c57a492b925608cc120893e8b6b1b1477485b49d0b465474252ab852623da46ac8d511f126f64de8b4a8b631b142d884b6a2b714348ad52a9985e2b8c0ea8be288a306440738450a54f142c1bc859e9e0f26f478352a387fa0c424dec7f313790f8e1f183f51b112f161fd83f307c22f128facb1d16ce052c6004e4b806e392a8cad1f523294a7e2768c88959f4a7c5708acf03ae2b4a94fd29f03c207545f0529f97aa0764616529589d6139c643527f8a1a071a92accef08062e42926cccd19920fec5c34e8595a23a145e9522d8fa6482e2ea85f89387140c719492b938608dc49548d5921e08ec46a51f99b8a11828f9c8d311ee08ec48351ed920a112448051d3a3a62b628f4c4551209474e63481d917b144c62718c7a9c830dec72050738bd649527adc4eb1ca93d5e216845a915f06544574eed8d8a1bda773c46323f2118276bc28d245922be0cb88ae81131b0c04482f89cf71aac285920924c1349e5e283eb175d25664d9895913692d2e36382f895e7110485742678c26)) (q (ReplayFast.packedGroup 6 0x177c4d841438286196c15d46358a0e4132018c0310aa9126e17c847fa10a18d21bfc603000100c61bf8347006205ec785910f030a126c00092ff07b64a6c2ff846309ea13c423f8aba86ff1aac018818106fe110c220910f238500c62aa838b0f6615540188797085a0dec50b4797871624ba3c3c4f909bd155624f8974817b1d14096403180620e2c25f887080630e2c3d98031068e02f2018c001071600c42ef8594817b000427880bd08ff11fc19e8a6288ff1e1c3cc932d14e102f600084f514e500c63558797087e0dec23f4001871600c443384bf00020e2c018855510ce288c34d879d143e29d425189d3138d00061c580310aaa219c511869b0f3a287c05e800114ea128c18d800d005a13040b984411d06286c4e3479d8f3a3f42511c4a30942272450fc867221e155250dcab907f62952508c13d0031274e50883f713a5219e251849d139a155401880010716219c4fd83c90b2a286c194865709be0d447d04a1b8b2a0e041c3835103024c6426f49fb894212744ef48678aaa0d1c1c589b10aa911fe0bc8181221611fa3d9c3470e5d1e5e21e843b03021aac1c34555893a1ecc250849f13ba1e5c018838b0aaa10fc3cec17309811e5e1c580310d3612fa17acf5305e91556438803100020e2c3ce8797097e130434d869d02e6128c24f84a113ba272c1df84410e5e0ca42aa479790e200c453a849f071612fc36687968f3b00c41c58175098115561a484de8063155424f849d13c2219c018838b13f6155450d879d07b63d5a50dc8670062285e1c589b093f70e041c186a51f3126c623b84790d4a3e7a4bfc5070885219e251849d0aaa25fa3cec555093e12744c58555094612744bf838b00621e74433872f070205ec216847890cf00c43ce86a51e22155424e89d68f3b128424e89df0aab1554542803107164434190855594ea1e741c58001017a00c422b88670aaa27ec50d872f070205d419484c50da214922aaca75000202f401884570f3a27ec90a885d0a0616842c9852b00da29f454384e90aaa198c541486789363ffc4fd81751362219c3b7872e90cf128c24f89ca8caf194c32b84de8f3b02f4222845707163ddc3ce48058b221cba3cec6910946059c344838b138e26b4149863b0f3a2014026876905f202c47918866806312842518031068e27240188347017a000453a84a3143e2af450b89fb138d285e05e83db077a285c5594a1f80621274251834712fe00c41a384a308ae271c1c5849b000226c453a8a1b894617d44e849b19ffe1b34327817724424baa018c445150a21c422b803107163ddc05e8a75093e1e5c4d88f17052622d4073869102ce05b434490628063115c0184a17817a29d488a934715821b941ac8773152e28fc2769148941f026c1c349fb957a0ff42008a97204629524f6d2150a4a141c1c34871893e12744f047b3893e27823cec69102ce05b43448de68f371aac1bd84428f2f27542fa89e48edf164490a461b8946127c24e89fb08ae27b21cac09b1cfd0ce6282861b09bd02f619c8a6f017a16a453a8001094612741ca879d0f6a299c1ed8401063600b452143d380563d6219cca75017a0ce452f4345805a103418d433989ca4cb43cc876f144502f61a2838b06be1ecc1a28a7509ca128c24e80bd07a60c2c3b6876f0db61e6418f83950b5e29ec251849d14ea1394185876f0f320e542d78a2d09461274272830b0ede1e641ca85af268602b450b84e506161db43cf934714fe283c19c43d3868a297a19cc03f093e126c250849d085a413c85584db068e0df450283d91fd2004499f40bd8f362a541f38a910802291c06a8a3107b6128c250849d071629e41cb87970db60c7c545842d205e0f4c26d8347209e21c44fa81a7017a010c19c479b89ca128c24e83fd080628f45298025061e1db43b786db0f320c7c3cd8397153600a401f8e048f670d1453a87b30c5628469a08a9293a70fcc54a47b3868a29d42729339152628ec9a180af15010d160008a75093e127499c8a2506b20d1451d8ab7154604b43c587870dca1ed43cc87b3143e3a9c1ed8497268e052c557840d14a10d160008a75068a0f6c50887970ef2286c0968a3d0802274a50dc3db154a10048118a4a942300041a283db1d4e29d43cd840113a61ecc51549d3a046289a3cdca3d0f6628821a2c00114ea0d14753879b268e1e843d187990f12274c3d9812d1435274e251849d146a28423cdcea70946128424e8a2f147228444e98a33063e1df43cd8a35872e02c45164a2f9d4e1284517812d1542286c3d987970db640c44e98a98945f3a9c3c587870f6a1e643d98a211d4e127c24e8497029628ae8118a128f67128c24e8a60868b127c24e8413080a0d143d1934714722ac45508a4f025a052c3c587b5092d0d1624f849d0f121ecc5208a3d146a289c24b8345029a28ac1068a2e94831ecc3c4849f093a04b455293331495289699c8a75093e127455d934514822afc5128413080a295c55a814b266a4d1a512ca41268a4ce455d800114ea128c250849d1d4e289405683970f2e1b6c3cf9031268e2a7455a89d3885a274a9a2c00107b629d418d8abf005a100452b53398c5629d229fc53d0a7e11da6e1c79b0ef92986056839693c700940968785061d0d16251849f00de14e41a249cf8d9a12fa2aac535067a370c2aa40018002) (ReplayFast.packedGroup 6 0xc403045cf846e20da2c5d30b07ad10ae3a78364875f17342e785071d550e561688ebe863b08f44694031872a440c1ca8031007e017c95b8fe32442465c865831d21560cd489284d91ede0ebc2a791e51aee4444215906705820b54405442b895a47a40d282cd060a1ad40cb84b90f7a1e44469883511fd0ebe10b82cd1ae90e561ca8575126d0e560189221072a24dc1d385ca872b00fc02f82131fc6085c8d284ad21960cd489284d90a1e35d417482d30d66480c36b4121885a1082049c50f0c464132018c03f256e3f8c9109197009a0c7494f92b3252a0e548558335053e134c26d919b012624dc1d786d10061024e14582e511f247a448588f10d86065425180930b16184c07f81211e661c3c16086e70f9e419c092863f236d0e5694588d511f247a41d38293032a0e5490f842b111e244448682c9053e468c8cd80ff11e14ace8cb92c1256624127b7c6d31ede45a2959d19725824a7c01f92b72442432c8318237220642ac89289e71edf0b9c3698f6f059a4aca94fd197253e24d4960c2e7256e00fc86586d51cc60c1c94582cd21564494959c29b223639da94fc8d3252b48848cb928d853e418a926c13f251935de4838d51871a23fa5decd511aee100c5de4ea98322121475452218a5a3b7c28391611d560e9c1b34ed98922064476c480b920e234c48488f51016222a8d2c5490562082a831d1a520c547be01f8fe6a3cb25e411b8918a38b164495951858576419a29dc53b0a7a1aca5d3c45501fe0a347f7423991ba20ac11c88ce9017191c248819110163b6410d85af17c124b64968304908f211c5d3512b89ea411a5d3c96d174e214a423d12b108e090c46e512b84820914415510d8af615a426f510ba30a319287dc6990bd917ce2f98b7890171aec248880aa0c312142534f9989aa4182104c2090b2e3c0a7c2ce7701be37b26cac5df07ad364694a8c4709c6311269ec2d51cf934366ca8d909753069c0604ba7847e23aa5d1cba71a1a2e8c1fb8ba89a1b0fe41fd8d3c975f188c14d48619a1a0f84689483f97620fcc5d7430b861613fc7c244dd89ba3e623fdc7fb10c220fa496c1750461218611a823310c120fe41f823f125943a6013830ea1af175c128508589ce13fc8a8506397aa074c616502f8b2601b251fc4e7015e28fa7ffd1971b5e3b8c6fc8eba9f47077463d4e139b3637e2215c44d0202384c2154fa1813208c27cfc09b0b220e9c3974ecb83363b2a73bc62323c91cd639a8e769f33080440a46ef803a1bba7c6c37326353d8626d84d70a49372e0e48dcb0082373a7afc02921653d4e1b983349e5b06cc118471581fe1c541344f0985863c22791c287047626f20aac129058e0552788d1c51bf135d60078f1c9a3f35d40f48d1e9b17362c2d58d8c9cdb39b43004f0780d2435a77dc0ab1ca1393e16b83049c3f129497f44a989523d82702c4db09ae14aa6f3c759071603026f2c6d10aea0ea42e64ccd87b6018c6664ac1848a0e447834abb813246ca4fdc1a113f52ae608786231bf20a0c559c1b3053d2abe09e83c508f12a663eb80f2952f079c549c85d04612a2e014932a8cd70b8c07f871c8be717cc20083f518fd17ce64283fb18f1154e2f985530cd52a1e0488f2c950b0a7c1404a81859a398a53fc6d3060529f616b932294f74c6c7dc47eb8da645a2343c03309ce41a2303c4d309b6181a2d9c3930b6639620b2c1650d0e1faa53cc23d0b0e1bde36292f307261bda538c35f25e20d9a530c4e7253d29060128a3fa1d2021251ec4d909aa149a51dc4d909aa149251ccfb9232e466a51ac6c30202379497d4a339d461722517c37322c128b605580829457005c00780ee944f1f5c89f4a258da614b2511d2c11616053459d4a1f884e387a377c0ab0ddd286e1b584271391285e0f390f693ef3e3472748bd884e40c23cec0c907de1a462ea83ba8d1304f4070466d8da6172224dd197014a4c6a1bfd2f31c624bd20b6c2ed0b361aca018cea30b9d00061c584a10d1205b40b3849f09461a4400085ef006219b424d837f13e6186c3ce88bd142e0a4c7bb89ba8f3b128c1bf8031093e126c33684a113e6115c926800086ff128c018838b0cda3ddc4d5879d13ee0dfa3cec66d14360e2c4fb80010d22059c34486cd0c9e3ffc0b8912b0c0a13d433f82930f39286e4fb845f093527de24d866d0062128c2508457139126e628383308d1b273c27c84c102e2286c259c5df081617fa24dc0310946127c4e5838b0cda131c01884a3139e1a344dc81711436126c1de89c713a212cc4d549b987161304336468d871600c4251866d226a22c224dc38b0cda273c2638031000217bc34684a302ce1a2425089b913f20b2425f86d10526126c4fb4a1b88f61a6425f4a118282284250bc0e708a647ba4fdc2d51ebd19b699380318aaa00c41c58fa28937126c336925693a7079c29649b1834a0c02497c4f10a49126e00085ef0d22059c34485a90b5a126a3d9c1a709811e5e208846280631e5c43887b30f2e00c424e838b068e26c41de89d690cf0d1c7d047b38f2e27ea1a8c65709be0d4423e479787161e5c25f84570062127c88789d48f2f443c5424031871600c43cb83db08be12fa3cec5ef0582495c25f8763088a43ea3ccc5dd0bbe44da3cbc3db0002180c01880010716127c24e84a1140a193c1ed83471df6)))) (q (q (q (ReplayFast.packedGroup 6 0xaac6cd4eb189263ac275dc3731d754eb60228041030d37be011814b1bdd0ace15981869a4f3fec08383d8978f04d40af4bb1805217424cfc28d133d2eae6938bb1178e0ff45d54bb187ca0f9c5d84d279a4e2f429d5cdb701da44b29d4c075030d4e9e113926ca74b061c7b685d0a747103c89553a1875a15d41b3539f8d56143c9a18334a4ab17fc25285db0bba16fc2e286b2894b49542ff4047894a011a976c4a525d94dbe252936ea6271294989453b894a14ea486c4a51219162e252858a9533129454c416d894a05b2513c4a5144d446e252911aa5d71294975517f894a45fa985c4a526154bbe25292ee9b3b12946ce5141894a450288fc4a5223d44ee252913a9c33129470c45e5894a17927edc4a51fb53fa62528fe89a77129469d4e5b894a396a3edc4a50fb53a3e2528e8e9c5b12947164dd3894a374a2e8c4a50ba11f5e25287d68d6712943594187894a061a59fc285167e450c568522b894a13c42e692eaa40b067c9154eb18d6e481217ac18f05860bd47585165894a4c2c8b2539d80120014041539b851a41029ccc03d03ce3c629cbc2c90ed5149e26d85269d5304ac754452789ae149a9cac44b135d39a60638e68a72715842e6539185aa0a7a378c8df12ca08fc42441d383a61bc29c7c26304b91bc63788800a71b42ac28a4fa7801a3e9a851c7790f3e428a81bd0372717124424188a4a0a7109c50f905320554e2610b8213040a0b729c3c02901dd431e8638352a70b098c12f488d89062232734c0271cd203a29c1c34300121a42413c5370ab520962d589ea9047209c4118483104920362eb880c9d7b198c75e5381820245ba74fc6cb1d3d347e73c8fb095f7347c57d537fa32e3ee29bec44d13914dee0f68060a6f313c445f53778de640fa8ffc44d23fd02ce0cd80b2a6eb0ef421e4de5a05e37929b9c6d1075212fa891c13911f5011e0239122a6e30f0c20c536f9a7605729b6c19f26d73db40ae4e8b894a3a2a9b4c0a300310dc60cd8370a6cf0a2492b49038906240a76ac39303363b529b2c5090a0e012c00c536381fe45ba9b0cf112636466a9afc457098605cc7e8535d85b605829adc02d01aa103407947298e5241029acc5df08160f52976c50b25d90f1e1e385e101c14d5e8a3807a9e6704043648f32a6ab4d4c5be9353101e2cca9a9c6630ab14d461138212a69f203c33186f90dfa1f4c3f385f9099e20229a6c58705e54d2e16880eea69311ec538417f82fa05fa7c0c1911f011c4e146871287c30fcc1f0511980ae44628d1c58723451436177850ca68b297470f437f833a0dfa6f4c3bf1bd14bfe09d92fe9e5b164c796521d8da6386a4e2c6c9138929360008a4c951f00045474a1d80022872556c001155929960008a64946f000451b4a9f80022a7a555c001155543860f990e0a3070b8c8c14f818d763e02389c4550e2533e61428cf89033187440c4de989b648721f1c3fb07c5062e0c58de88e930a1c3a441d597a62fc40ea8ad0a687026c3974e3d8d9a38f29a0c51d0b6d4cfe34e81751c7d34a60488d28a673124477e532d9cee117a995c2910a3a1d92560c19915814ca609c8a70a64715f4108531f8346057297fc253057d4bd64f49037916e122c4f04bcf89ce300a477c98507262132409c8ef102640dc5e74e4b805601726aac5011c950f861fb83e11aa93ad61f983f107ba355a505c4890926123c5054a2394463ad2414cb511a8a052c5d247fb8ff620a2960c989059222823b2c6c70ec944660da92789dd706547759118a5671e7c84148638d92218a321c389076112d635d84b48c83190c32087caa54b184c1448636911f191c0ce888ea543371422c529f85264a560ca92f4a45b09144de50ad8d56110a431d0ad10c545be0cb916ea44301b41c0521fa05e17228f9c461083147963679168a38b067c57a4e9b83363a6a8dbc0991e593abe1638eae9c9f4a843df4d2b8d9e393a560c5851581218643083f707be34aa8dac21704260b3410551a38d8e08ec2db45b183220e342c285b09cd339a4186417f82fe1aca0e7cbff039e2f727a8cdbd2081202e91687e28a1b202c286410382060e4c7a850cba6521db2825c4672095410628092a4979f2f3c1f68d8683af418c0eb5037888a47ca460c19300a62302806c27503913dbe355822c9e67112c79f4edb85ae3f4a75fc2d71cc53aae3238ed89c9b0b1c8064d779b0635641f58d8e8d0702943414d75a182366c06d80f091ab179c1e847a98c220a4c7fb87a90c6d1d460cb8de90ea209a2405c2c9206d1436820903689373b6c1dd43af873e4c6a018c50d1016471498d8031073e0eba018c0310a1a202c24d91c51e4e018498f8f79093639fc36586d305b9223e1628370906b3f648da47919f263ebc855450d806200fc3c880611f2636bc018931b0a1a3934447450d80623e4c2868daf0126043c6fc8835087e3ca46cd48358a1a126c98d8f931b5e043c01882ed1aea12ac05c872f034a37e401f90cb1dc6024c945805f005600a495b8513085a20d446a86d72235235617682b50dae1aca41acdf908c620d412a88d51d2135d698d83a1228d24467d7912504612436359846f0b15242e22a897691e30e8498d48d58bfa1082447cab907423b4a41ad0c108410e669808398901700c401f87919f5e4494118809900c11c3e16e82168063) (ReplayFast.packedGroup 6 0x17543178c7d17ba14d427486e8836331e46288c7117be320c21385d50a0214d427487230f96134470586f30f1a1b9485281b107710b2e06f8141203e10342098265039e079c1ed916106b60b2c6338c7918a231c41b580af14362194914843c85970b2c1b7c62f189d0b2e1dd836f17b20b2c5ee43bb98c631bc1b580af095e21943d989cc86df01a423383bb18ca442c1b5833f0f1e1e2c37e86e506dd0eee2ea842706870ed43d0877b143d050680f840d082e104c13281cf03ce07341ed916118aa321463b8b3517ca31fc2338427099605041ad8c6d05970dac4e84141966a01a46458343162e0b2a06fc265039e079c0e6901f07b64584015814106b60d545bd8b7116c62dcc5848b7d006e140429a80df16fe41bc2058b7916ee109c233907b162e132c165c78f0f161bcc3ee86eb0dca380485283b7036308f49ce40df8a6a0f6c33188090f9a13a42ad87dd16ee174c2eb8dbd16d206c406f93848283407c2b5840516ee458480f83db039e07340f382650ad610442028b7505960eec0158b7b16e22d8c5bf8b7306d6140423387cd16fa217458480af10e61cfc55784790b7214fc3968fb10282082c8ce90a487770d641dd8bb317762edc3a28bb887772dec5b18b7f16ee2df458480370a0217542d684e90cc602bc9a9855b21ea1f743f28b650f3e1bec03c939d07751d162d6880a8777133c29883bb08ca0d4a265c4670992132c83d874507692c5e3bc879f068600241db475ba0061d3a2b5c1cf03ce1d6c2b581cd16c62de49e08b7693a3286c257900913991d6e2b582cb04ca073c0159161176a079c0f4875b0f030c1c26084bf02ea1a74368823110f51d6e8b091388ad72de480f90a707660b2c13281cf0ad61d6c057862f162d1d6e85381e90c5e2f44257886b1bca0c1c4e8887a85970b2c5ba456b8c5e2f021b7d39d0d210bc66db843c8597407c165802b20de1ecc20581cf22c213cc914843d215e29a491481e905e225140d2916925a21b3c45f42f183ce07a4140827b0d361a8c35585050c3a22fc975856b24550b2e16580a904ca073c0f381cd203e45845be8b7116c616b401b850121ea2d9405481cd06dd0b2e5bf81cf04ca079c0e6916106b22dec5b88b0916c62dcc39f872d0eb6429410d8b65041a2db4178814f05951cfe3c0832286df1cfc10c836300f2430c3a78dad078a400a132c1cf03ce07a48b0901f00560dbc9be81cd19ae2e045b3841304ca324c646862f192909962068413039a13cc3d98b8904ca136429293930d3610ec8578cd1273632c2132c7b31fe609948208cd10c5e3352132c7b304ca33bc65080d3240a03ba677ccef215d3fce6588cb3095e3fcc677c33908752e26396878119de2e246588ca9143e32ba677ccef19aa287c6734b898c5e2ffa5c0d06f082e102c5c88b8117122e0c5c793c1884e0a34394537d839e0dbc0f39161203e0d6c1aa83ab075a4df420b8b66a6fb2d9c1ed84f3082610349e08525215e141421d436fa03e45840e781e906de335c1aa835b03ce2d9c20b83db17a62d9c20693bf0a022fda89cc05b215e00ec21e4cd7995a2e342098cdb082e18bc67049d18056016c6fa801524c64b824d5c1e7242a18f602d80151f610dbe4d581cf095a404c1c581e9203e4584279802b00b637d466b913906de15849c9869b0d961fdc4e88b9119da105c674866319dd0dbe256863d215e32c4149836ea273407c279840508c2455434d93930671335e6fa802b00b6073c2569013071607a48b0901f09e6448453f82ff03424e4c66b840508c2338e19c915499af13cc256863d215e3e9c5c849ab8716073c0f49161203e13cc01593db1356404c290937d224229fc17f8df502e24e4c31e84df215e2e442068e3719d2338c89c835308ce335a9bed01f22c2073c0f489ab26fa4f7614989b2a6fb00ac6588b8319521034657842713be10f4086805a93570e2c0e781e922c2407c279802b098e130425f900900b637d40b8869b0d321b44085852509b24df4206847b06a6215c6588ca9195e286c655485790ae0a4c4d5839113694df65c88b8310ae4df41c8915ca7b73b3c5b341cf839e01829e0ccd1192614049e053d98a5a3cbc23053938b1a4e4a0e7cfe7203e4f24902916100764ed401c803d21fe46cc46f8fa708c242bc14f81cf17394f5e71b8352a76b407c27993b50a5610142828442a56b376c95a8230a7ab1ecc0304bc19ae210345e04233906e2164119882ea143008c8508084a7a7179412f53d18a8e0d4a239c47302fd4f3e6358c670cd230d29e6c82f071e23fa1b7c36f10b1274643789d1071e27a29e5c65708f9202e274866310164d4a705c53509d217547058e00a79301841d6852ca78f03249e2c14b0e0f008c851870701d14f0e29a907aa78333b46718cd719d21f3467753bf980e2fe46028c010f9a2ff29c1cd9b0b72394a3e6c4e90a6a119c2ea87cd09a21e243729382a77b28441a7807a827f04fc00c53bb963e30ac0a58b6aa77325e44b7838d12ed4b46060914701c2400202ec4f3276e00ac968835507420e24051805ca76f164490b53b5a6324eca516c01d1459402626084bf02e64022718c10701c138be8bd8e311c5d4b4650792d09aa3241c4178905141e3542836c69b0d561414836463d867218f208ec2e301fe04729d9c4f30a554ec627792c4a75f)) (q (ReplayFast.packedGroup 6 0x29742f282790a76137a3c6ca5d030e36d46ce4783802a4b823c0c8ef130d12be01f931b12210e5e25783f1072e4c04186477f95660a623bec25909bd1d16367892c8e7f19dc70f472189fa1c82394c3db20711c8627391508e2b119c464470989ce454a37cc719224d1bae14989248dd33a2c0e546698cc619a466246d98072477a259c4f909650e560cf83948d2335ec2d58cdc8d1b390c33e46898cae4f422b5c4610a7f466c4a244cf97f230045fe93c7163911a6508847a878705dc0c280c087770d8c1dbc07904250e6e32b8476836300ec1dd41418d361aac2e640df8a4a1fb44a24081873602041428a1701be038c80f84f30056084c10b81b106aa430c83680791e4a0f0c1db8411080a400c0a0874f08d23ec435285ed1cf111a609e86891c6e06040db43c385563f121dbc39b042606c48618a1701be038c80f84f300560edc20582cb2006140c3a782311f62060434443b783620d54279839b042641b4861901f01020a140158079142e3c9482b821701be038c20e83c308e20f142378e91003244ec72d82ff128906c61cd82170426020450b80df203e0f6c8b08363279207340d890a7080a4ebc26783b708d2052c26887f9181e31844068c5e89a3008c38586fb229911a66b2862f1ad10ede1db811b18f10ede03480230296021c08d86f90e1203a40638c148363407c2348411076e2cac0118c7718e2316463a814b03610ede80f846908220f6c1db8b27165e13443fa8b33213e2cd2268c467019236f43cf869121ba420c59b8b53168e174c82082ab271d0ede80f83db0046134462e8c6118be052c1db44d18046032403493c7190a320c6288bdf0baa13a429a8d5488d3407c1ed8469023631ba234c469099f046c5964469899e11a408d8c4e899f046c5ee4469899e046c26884c908d1133e267811b08d311a462d8c790f1e41ea268c50109a2046c62d853518f91346390811b08d1132e0a2818688d3008c38686fd229a052c63c43b789d23af21cdc575076e0e6c04080df22c20d6c08d8c65203e13cc292850500561014230844322aa0eee914805a873715d41ad8081050a285c279802b060e1494282839b1bea3c944a2439b89e60a141839229073625121dbc57501020a1450b84f300560edc02d901300760c1c1cd8856876f15d41ad8081050a285c279922907364ee4183894487370a04282852486df15d4296436d818e42821a1c6690cce360219fc235047e245a040c08103d2018404081e91fce00e49e480c1034a0a7a193c7ed053d02068b08081039a3f9c01d93b5064e4f640304327810207349e48fe727aa458401d93b5039f42bc61441419fce285c01c92b500264f2480f840502820d8a08bd06d0885020680f88df01020d5406f811706b213cc0158a17039e0994071834d2446448c09c8c25263e137c2909012839f0c9c0e7821300f2430c00c8a11078a38dc801847b1d221d3c35285211f4226aa193c3271139073e13285ef01c60d3461281cf077a338a193ccb302962ce20e7c1cf09be14941e1902f083a17343688460839f015c00a80130a42140c80992e1060e21ea040c11701be038c0408c23185630941ad8b1f277630bc01181b180d214d47b24081942e037c8b08c2118460dac0718bd5163e4eec5f880370a02008c03480af01021bcc36d87790db20c9c19f80c9018e10942328c271ca6302208bca17203e13cc08b83591862102c0d881cf04260b2e8618e91200638dc3a7852502f6376a0e7c359039e09968618212839f00ac837901f08164584282843b0a42136c1aa84f30d1a073c50880f10c01073e02b9013247106c680f840b06b2285c7f3801300724ad40a0d3b309b20d4c801874f0425045e06f901f07b645840158117186241bc2058c2506b6308c0718c2118564eec58f8c2f1852309c233802300d2109c58b920e822f458480f802b022e32a465c8cab196641bc2058cb1028232ba08bc00101be407c1ed91610056073c68e8d15192e2a2468d906f0816346468b84270362032450f872906da1dfc37283b714da11a408b8714839f45840158c3120de30841b58c2b185206c61c581b081bf407c0e781e901be09945b584171861099606f81cf03ce07a480f916104ca0b2c6118c2507b60d6c5ea8c2116d630ac6178501081a1f3461342cb86aa3092132c0df04ca073c0f381e922c2407c1658c2b16d6104c2068bd5184630846148c2706b230bc50f85ad0efa1f849a942cb81be073c0f49161203e30845b58413081a30a46158141184d06c625789cd0f661e020a0c36b0716274206fd01f01be103420b841304ca073c0f39161028206c462a8c8518ee2cd45f28c7f18c20d541ac8c6d191612bc05785ad143e370c1cd41b1a2c2407c1ed81cf01be104c206814104ca079c0d88c7918ba31446388b2f17be109c1aa85d518ce02bc50f87830efe1bf4372939d077106c680f80df082610340a0826503622cac62c8c6f06aa0d646318c75095e02bc2d6839b0fbe4d4a0d8d01f07b6037c209814104ca18bc62d835506b231943a28c7c8283407c06f840d0826073c0f383db22c205040d88b2d165e2c645958b25084e119c2ea83428363037c0a0901f081a104c13281cf03ce07341ed9161059606c41b783bb18ea2f6c29a84e90cc61404404855b0fba174c2eb8dbd1826410406993848777) (ReplayFast.packedGroup 6 0x2eb62c38f2294830bb48bf4a35848a4b6a3d4c44d0f5120fe2738a408aa71afc2a94757889a28d21fdc2c70ead08166fc81bf240d04ee09d8204867f0fc419f43f787ee0fec41f43f79ab235742008bac867f0fdc5e84233867e08ca2b0d17d213d0e9e79783a68a1b14342b047d98b7e17140bf470f9b6a09fa2b0d015136d0eb600c900126ad0e9e91383ad0aea1c3c91483a7028209fc2b082830fb20c9a6abc2130fd6082a607c3e9181e355a387c3ad0e1d1fae10982ab042d1c3e75687eb0aea15841d39229017e05042e582810fb24e6474f8ee51e361c3a756c5750ac20e9c175827104da09bc14f8eb30da6069472b82cd1d5a3e7c2df86b3223a3e049684f9f8aea0e9c1368eb30ac20a7c36981a51cae0b3413792bd0b913ab69ce82128ac315d42b092029c4f1184231919923d537a62308de908c536c6230889f1b8915867568575074e480c6d88560906b0b4c6cd841a874f489c9cd937d0a4614842ba8213106a11841d391571c4e0eb491481169c4f1184231889f077e36b410384de874f11842318213042e079c75985230a423e7c71383a71d221d3c03c8435086610b49649147055636b42f684151a7d20d69cd82130a424ecc8ab83ad106a1fac0a0922915e649c29d9c05900ae148c2908f9f1c4e0e9c7488079066e05046d683cd27152bce2228af2a7430b4c1054205840a0af206dc0db030d1dae89c89050ed623da9cdd39b244d4e7691486af0b994e6e9be8edf2741222e4458909059223da9cac09504154e161458ce2a01f096c807825c823f27a44eb89b3023e22da41ad38505351df64f488b7136620d43be5393a34e3a623bec8b71e9a2692102c2050efa0aea1e3c603078e3f3a12cc203057609646d6538fa0a207ba9c5cdb7087d4e169be8ead83d2489a74cc0750415302674c8c091d5a2eaa9bfc4ad215d4df61d681f8a60322744b282c912f523ce28688f2a5a3084c704809523494af63578212809736dc216804aa56b3fa42c552afa34a084a933d2c70d6536c60d98eb28ac30eb405f922927320a0434d86ab0a0a05046d885609f0302e405b8186895312a43594617858e3e022e0cbf115a607445ea456185d617042b0861716d217941415249a75a071a91cd3d709bd48ae8c98bfea41f065c86851df88c2118c2048dc4a33b0abc88d418f831e0be281cce1f20711536351854ca33311843118ee69d1729747454e219cee465c6e245c78b8e38848945153a6fe39da8a8c6990d4a171a8a6d2f5271622ec4f2c48513c944e648489050922222a891c15f02c200a47b650f5942211e286ec3e9278d42860bc807b1b69427e1758db50032061c06d82829feb2c940c34d4fa23e353a59fcb3f1fe90f5e2dc83d69c27387c2ff4b09804e2c22465ceef08c104260848e12879f0f3c07847d98b264aba3a1c4811195189620886028a7336d414e439980ee28441a9436b87321d0a191cdb71b6a1892037c53900de0dac3ec83229dbf020476f805ca107175c636506f91ee218c4824a7b94f639da836d0af192e4c6c73b42b385d60aca820cc7b03c22b72159c10f056637e2312c5050c49407e0098e828e4b1c9482044cf899e2d9a806d3190395402680090889fe72da413f4fcb8302375c1184f7380f20d925d7cbaf08c13d967e58dda9ebb0f248944f5b88aa261275ecb6905052ece70f8bb29c5b06848904e1d8c4642ba709c3c10879382e26f8f2b200118ee35f863a941b1b0435b8a0c9b9f13b47ad8c8a9b8713c433a92ea8cb30afc32a86589b7f13c470f860097a30fec5e84d698a1236726b2c02f2001107e70f930b083d355611381ea9a9f025479e4d4d87561eca6a5c50726312f6e17486b31c5a2f6a2a6c54d0671350632a82be9a7f227c0704d358d5a060c5798a688cb7196c8cc4d1d8d96172268dc51509bd346670f8fce964b004c5924d1788f21972397cdf91f250f5698583d4830b0d2c397417782ee061405d4d159c2637b2689c6a3055e0a0a688cf7310a134365b486b29a171a8c157827e992b0bb41168dcf00823252681c04103911e0e009878299df011c1994ce391ee45dc4824cd7805a36fa66ac2ed0d6608c45b48511039132861128282992f11149334c959d16072262cc6b31d162da40e44c1384ea1aca607c3ff175530265d584031d3114f629e8bdb8caa137a3c1c00d0f0512a6254861f09bd2f061468954977739ac2114bb987b6118c2c5881286e3066c1b8868b0e652ede4a591d113092ed621c8186822317b47f483bf02212ece9858420974b3c0c34e91688cb3196426f4b899a6e34325c0cfe907a92dde5bb83ff0802344a5bbcd11080634d25b9c3fd173d0fee1fc83fb07ea357a5b8d2ed06692da6310861d09bd2d96508847c8a8f151c3594b63862e00625a9c4a91d212d462318461085e10825a3d177133118f67d0863c966f150426f4b25802e044258cc35b017d2c5e9a28e6a95ef02ac5964a89a72a26ca371c0330dc5287e6fc846094374b1c33f4a1780e2029a4e8c33322ae10d470e8186935736b4800807a9017202c4d58d4f0c5e352a4d5c62d0c623532432c86516a10486090846291df026c92448c9913e4af2432cd451a7e2e949e38d4090af0c04181880d82ea3d72405cd0b1a0e18ac68147ed8fda2d423fac69905751fb605780ab15ed1f7e288900c8f43))) (q (q (ReplayFast.packedGroup 6 0x483c4c045b1853e11ae7a88c288567236c7cf88e8846f25944bc824111bd08be4bd89570eb22272092c061053a0eac11b8125053a3cbc296806120ba00c41c5804d08c208bc17389b1056611ac80d9063267d11ae03089b123ca0b3469e829d1e5e02e405b905d009a11ac5d242b39bf2043c6e285eb26e108be11b829d08c20494030905d00620acc1d0822f0afa085c1098365147e430c8e192ad0c9e10847d086791d1d08be82e8f2f126e3cbc36b829d20ba00c40308125046e118415984450a5a0e2c11781fd0b62418c9c282c102c223ca2d8ce8d1e66134c26d91c31f690ace05c80b705d637e40878dc5056617ac7c09187041d0ace1598f10846f0a7403083ab1e5e14b4092905d046e42bc7d188de846f41740188fb9024a0a747978061017202dc0268237136245a48f28d3d059a1a6c21d83bf1776084c235c1f712f625dc44e8de7132e1c4c4d34237824a3d444858c28831715ec9204125853a31ec030919f18f6111414d806120ba00c422b810f1b8a47dc1d9829f05ce0a747c08125256e3f8c14280b720ba0e2c7978e8722224e6c26581451e9e0e840c5854f042d062e0c588ed206e16c20c5ca0d08d608dc5e8891f1246062c449446b932a26444c6903708d6065c7ba84b8a7370b540b05371a30e3e0263dc29b20ba00c47dc829d1e5e14b4030939b1d0e31ea99fc8e91b322362734c14b1cd1238610988e1042d29b63b6879f14d947be4bb886312c947765c383e5171d08be117915ea26f26144a591dd130d43de23992b4a0bb3cbc296901d98063a1e46f851d12f1132e17382fb059a132a536cbf717fa29b45f7483fa26e0b7214ec061228e0f0c14e802b278220fa1cbcfa1220a4f2214ec06110a620fc14e8397187a3b4c0548c691652319c2738025061e1ddc37e808520ba053c5f693db186920fe7a88397053e30921cbc397005620fc03083c3228e3a1a41fc397005601841e1914721ee01848a383c3072e00ac9e0829d072e20fc1ac9371072e47bc02e93e1203943de0d390f6907f20fc030914707860e5c0158e87a7823d4241fd3e117e10e5e797852d107e4f7c1cb4e7d85ce4e1c0d093d91cf90e5e1b38397107e018487f809527c245a434c829d228e0c1c97891c3269128fe2be8213042e0b4c3a7483f9ea220fc0309229228e0f0c9f08e87185a2c7c60f93bb147d20fe7a880612452451c1e193e101523a1c5c18ca7196a2ce4659814b107d0e5e1cb933f27bf4404030533fa7be0e5e79793e3267e01849f1836901524f847a88cb1194e32cc8f58396a7c7018479787b327714f8614f93e327c23ddc23153e380c20a7c95b92d10056451c17381a51cb648a42558fe3053a4f84380829b08c237a49f191f714e14f8e19a931b09b23fec1a991af04c14f86030829f05ce48a48a381a509564f7e79784c727714f6e166874e8a8f1c6470f45438a86151a9ecc15726dd23ae41588eb072623a25f3c53717cd4d3e12b8282a67f00c47ee8936a51b25dc8758964967b10049a74027967a009c0128b0aa23f13648da4f9f91da185c443429d853a018495b92d100560d7a4e1c383267e0e02294c5f513290a76797829d0062447c030805d06c213bc4e185290a123e7a88fc29d06be00ac859928d11bd3a1e95b8e8700c13cce746822f1d1e07f473348e591ca23a479988dc90a73cbc296429d9ea23cbc429835f23de018493d802b256e40045d4829d277232b2743ce87223e4e1a9ebd0ab209a16649a1485380c21ecc42953d585a24e529e4cf1b11c307f416e45b1910e238447585b111d13e7e7d08936912b03549c3485380c22254018927b10a63e7c63253c1834a43de72d805e9f3f3cbc9dc485390a63e7c1af4921a3d2325c14d9062912b0d7c4298f9f17fd214e87b835e8b9f034c44a431d8b9e23ac18e882a8b9f173c11a82431241173e2e78852a76b0e0c1c08fdd02ea060435753b38fd60982829d05317f93e7e8f7805d1f3e47a414d81d6a73b1fac8604d4582ea0e22686c2eb1a192efe6a28b5702922efa23ac47506c94dc60308f2f256e00c491483670056017c8008ba91dce1aac9b84d2f9a5e34c42d58906a7370eac85753999ab62f2c2018d92a703123c24688ba9aa30e2c6a8537d9fc64adc9708936a6e31e0c49b4b09804a2c229abc9b510c6279a990c1371d314b6e01f914e993f1aac64f52d1a00243fa77cc6b71df14af62a58364a5571b5c71452a587ca361a913c4f71d4d33e69b8910c993f1a942f64c919922333c64f905319b1256e67c895b196a18ac65c4fa39f4630a2901c595070d47fe73c8230967b2cf40118b86a3d7009458e517f88de0d7a7a8c295255532ae0de846c8a73147465a429da56e3f8c14e91ef005614e480091b3233132665fb8c8d97a63d443b6406f995a32346548c9900de32aa80ed0f703ae47a4614422fa03a00f480d8099045d205e85988169fd70e849a14caf995e2ce46558cb321ba2e0a792cb691e493e9635582829f3f47bc64b4f2f874e0182791c79f21193c7e22593809df30a4c8ff4ee5812a4d5a5d6c19517591be62dd86f89d671b0c95247a98d861ea251fc025147d137626a84dc8eaf0a4c3ab4a0d8d7e2832703c1911c0d017602e8080820f041c78f4ddd87523772756c3911df13a7e2508fa49ab30f6c99049f7804227da5e8c6bf1fd5) (ReplayFast.packedGroup 6 0x14f401784090bd93ba60c58445050a21244bc896506fe25da6c4c13f03dd2c5e8408fcc8e3f1c7c48d491f907a3c7c41d491b9f323af414c45e79ede3ba20c5c57d0316179a3c0c17b02ea057232dc87b172e1e0448d45e78c06167e94d8d88831715f42cf818a827f0a6413681b903760b742bd910d0cb23cac09f459f841e0a7c0f78a5d0afa0a1436b82991b46250413a81bb036614ec32d815901d603b40ab8187013e3dd42cf8b170832179c886465b841e0b7432d891f22b23504886491f915e153c424914d10f6247c56490af2422443280dd15911f50ab60bc82ad0505402607580ed20114056742876a909708b440a822b0d561a9475c80d310951b7636e8bfa9fcf0d5c2dc8fe3a29a30027cfcf9f01e636d406982829dd320541158181269e3ae2560c96f109225945608978924b4d5c4318949124926d64d98935102222da195c1611b4a03b419593a4923f247c49289b5136624ec774491f900e247a195c46108120cac2214fd9a602453461c4ee98b0e3ba27bacf750d65027e04f93689f8301041c34f3390c6247e4c88f33123d3ed61ce85468acf3a2c2b34eb5923225e44248eb512c93e8e356843e9f3f003c81e4f759d16167a7b6c8ad136e268e30b89a29ebb01ec6db491b909a259c48d89871d6b06647994d89a62231fa6bbc9671c5e26125dacbb50d5610dc1ea4bb58a764a9c1ea90f71769357e48c897912ca2eb44a3495192d6254448f8bad1321235632788d493831a644e04c85a40211e258dcc851636357a6acc2c51ab1354e9858e8887bf354c1ef4d5fa6123122642cc85260e310a4eac9d5131135764c288a1092215f44c44d539d6a35741fe8d529abb3ad49528d5c89031204246898e93ab120c4ea4b278d362c9a1f0cded215d0f7e6bb83e11abe0f7c6c444938926123c246857d1155124e45384930afa264a799c587137938e628e8e38919b04e423c48c7919a121c463464386ae190a5f5c51d17a12c9e35186ab09512c6e1fe83e518ed29865309148861b305c8468c70810f0c343b687770ef21bf40438b2716562cbc8258b1a810f40fc043806917d51ab635186ab0d5a12a26a9c3e71aa53cbe16e8e2922993b0e76185568ed7222c3b54e4f81564bda563cdfb26a526be8bb90d1135d1fb63f680af01622b1a574cb3b197a02b45744df7891e43aa69fc07127513316069911a998737dc5a6482d852a20b25d0d2c71c2d2436217890c814f0054053805c896b1aec72784b48a930ad42a440c591da236c47480c5110d2e366628cc30cc63302585cb0b015a2e325cdc1eb1bcd2dde23180191eda03ac69f4b7396ee2e6c5b98ba09e433d747514ec39bf60c3a747c18121412d4e82b8b529d1b152c03c868909512236248888c847317ec2fe84de846708cc11c4e7d889a2402687d26f185121864308d0e87a34c2c1e84e6989e63a92703c8e911da221c3ac88da86ef0ddc0534de783aa237a6e5c39f1829364e075846c90fb3ee443e4d5b89e6408a6acc82f11ee23fc56089068a93152432e4d2f874e14b260ad31b182932b620b8364958b4f3448240c5818a381a2e0cadd1852076c5ff41d583aa46842e04105958a04146564c7ba276137a619cb69050130568cd8331225e143c140493fa08224fa416c2931059303e2848dca969713bc7524a3989e63a7243ec55d088114460ca8b4a8917122c43e41c5874e21220e1cded1b5e10ec21e85110ab9043651c81c3232e071408693189293161c4a44c0b852a237a604c4f325892f5e279836697970174130483f8b2a0e023a1ca0b091a1d0a1fbd003107d0cfe19f83f697774ca40af48f58a3a26d2162c90911ee0b1447a48d991b20cda5d5d01512f52e968a6928c96db4b044d649a797ae429461d4997a49a00622eccc6f0bb230524c0d083182124867ec8f2091e709bc156818691cb2c846058b6d186639a461c48d99cce4bb240bc64f0c291c6632b847a8b6316a467945618f0244da14ecbf717a6414c5f741d785d601747e0413789a63b0a092c29501b70a3446c405f84c21c6488d405d81ae036a018c29d00ba017c173803106b63f9c0308fe3256e3e9c05c8d3b02ae085a018c05f05ce0174014905d00620a740308fe3256e42cc05b80b91cfa34ec9c380f302ae04dc73183050d360a6c2b090db21b2366c8de91f280bf0a7403083ab00ba00a402f92b701e5017e02e802920ba3cbc02f8125081211848aa86ab26f9049602e802900be00ec7a8829f20ba00c47978c2926fa1aac579405d853a0184472829d024a01842d8802b21664174018805d07160134183916903ae1a6c40b933e91cb0eac0928fe7007600ac859905d0062017414d89212332460446f45b1853a01841d581250b620a741ad905d042e0b0401590b3006201741c5829f03ae11142f5cf5119c516c614e81251e5e417401590b30062017414f81d7005642cc1ad803100ba3d444908d2e824b0a7403083ab0249100e6048bab0802303a092c12508c6100c14e8f2f0a5a049482e838b009a4a6c14d8fa3267d100e14e8f2f0a5a0494030905d00620e2c0268fb9215e100c30185b123ca3e8c7a888e48b63444414f4403824a41740188fb9215e3cbc29680610b62100c8f28fa31d0e238c6ac88ec8807417414e8f2f0a5a04940188fb907160a148578e871796356c6c98403130a)) (q (ReplayFast.packedGroup 6 0x14b4043411f8afa021c5f5811f017e0e2c5e8820d010e07948af916b058213bc28b82850a4a141c2828d4b15e62ffc92589b3032e26ba08fc0870afa07945e8820d0ad2357436b84ef0a9e0a641758b69055e0b4408f8423083205640768d9b1cee0a0c0c08e8f1b6a0d2c1a786f922c9047e14c86d7050a047c6cd826f1f462bf208fce770cb642bc08f8bfe855f13bc16e8727055e09548938d0c8e4f39dc857872710913576277921504592f465e88177017e45ac8ac838b200a021c0f2857d09de1b5c975852510ba1a8c2838fa1050a2bcc5ff9301249625926a9c57d17d713bc09b852497a32f4404384ef0532149443d8507192e2ffa5e8c08703ca3ebc10781fd0afa2c862a78bab15812bf643d90af17fd2b5656a88488eff05340a78b108e7319cc33b92ea86574a64211411f80da20e408f83df14d2354a043c08706561ce41d58e3a8e73021c1958e6305ae0b3410692e70e72212446f8e8700a62b8239ccfab0a9e0a5c0f781ad113a25ec4248979128e255c35b81930e720b8c30980ff0c8e04a448c8ee30efe25ba3a8d233128d0cae043832b05ae0b5416682c10a9e1d4471d8af7871621b2460c2e7052e36740f74751810e0cac16a82d712521d42436c97b12ee227475589568eff128c85b472797fe2bdc56e432b8afa021c1958e0902f638ec8028e570d320d5c23e914d0132060439388df053630e480882bb04da3a12393ce570d3211f48a682971cae1a6c3bf86a71c4a2bcc221846118f112e657e89768657021c17388c11ff2068434d8d5d0972404c4248ac908c6369c19544b985ce06847fc869b1aba2c8439382850a9e2c84436819b1ff21ad425c897917d6237a436c86d105e14748bd845517a12c867fc869b03420b9c2a78285052e35744bb8b2110913576222929b215e05846d28da701da4e945799211065e4432590cff90d6a1a740cd84b90f861fa44bc894716423f248e880e3123206b4688d0170461230649488c08e4f1c9c4354929909224a44bb48c18afa021c3a8c285109218dc393829b0ea2111494d90af192e47a40879211221a144c74247518336283446f84b90f821f0c3888db900a63fbc0b588c112f11c9e48289e700a614741218aee8c6f153c14282970c2f25dc485897b141a066c25c8d110f821f0c4bc8947113a1ffc3f48bd10c2636648e887510c2e039431b8fc921da1c9c86b4d59a482038c4bb8d11941a2c869b18946909f34444274ad597e62b5459048a7912e47444534493892635726a0ceb9045533e6113846c95ab02ac56a4b57832212e257ed1d1128d29b64a191d112bd1dfe7118e570d32083c70491590a8201c492c46a7852e4e3a223ccdd16ae02ac57e413f8d8218da08fc83b088e20e2043c11f248e0a7c08f857d0efe07bc043802f041a33e2043c77f03de047c2be86a7210221ec9d18603082a268c20a83db274607bc106813f028e44d41ab8086827f368c5ff820d027e006c5fa8bcf14da0c3a353c11f248e1a9c14f4d27850a06b4424897912ca4d3448c46a78efe08342be811f03de1a9c0178cf9853204fc0dc81a326d51a9e3bf81ef210221ec10682c10afa047c2a78285136e0a646d181bb04ea443467c84091e5617b43538ac099f3331c1c5913509820b740b88d40998f21ec75a49b7a622301a49cc9b713d608ec49c4b77832a495a3bfc11f248e15f42a7877f050a07bc1078e8503ee2ddc8414ba3a6022eac0d18fbe96ef3ebc1078e8503fa35624dacf8b22891dfe3bf857d023e083c2a088ad248e249643d930117e522b60d1815f82be3a0474c44a7834e2bd2225cba312e1062e96783e9198d056e26d8e531a4d050e07980d102bd047e0a1818b16ee02fc1c5820d0a9e0a1408f815b115e129c2be844b088a24dc4da89252449112e2be84a7031608345bb811f02b60f6c0a180bf07160a1449b9015232e2fd48f58bcf06221db436d8bff17e62fdc5688c03244a112c81844a7831608345bb811f02b602fc1c581f70a9e0a140fe857d0a1a1df47b6818b050a08345bb811f02b615f405f838b202a07f4286916b186e0e8498d8c39229a4dd4857414383162ddc08f857d03de45d467c8445041a056c05f838b0a9e0a146d19301094e2fcc9258143115a26da67cc18b16ee047c1068cf902b74564804815a99f315f436b818b16ee047c8ba81ef02ee083414c930103762fcc0368d1919f23f627b6c44522ee3db25b6c00713ed047e231857d03162ddc8ac820d050a4a6c8028c79023e4e045b68c3696ef2ddc14f508391ee241c417852f11a52dde840887b031608340f7857d21062fcc8508bab2602080c0b08da70532368c07681b916ed42860c5820d210221ec8418bf303de15f42bd8bab2602490410180ed01d60a640dc8018a107118c840887b25362ffa840d175053d418e1d883570d0525b64a4896c9b2703b46c9501583de405282fc97912ca0914424505d84da417a829c5470c093ba64ab8965058622724d1cf931bda4142456c9b3134622b247dc8fb05b9062e10782c11dd202fc1c5818b088a0a144bb917712c9412e13a8298a08325ec4b2897723ae2272253c965229a129c4bb49b5a6ae22bc49289b481470e0c1c080a324fd40fe0558b34a07b259c8bb89849edf3b8c98d881525a608aa043cbf523d6021a795d10d1b460a7c2bd82dd027e) (q (ReplayFast.packedGroup 6 0x1fb60f18faf1f42181e1d88e630df114a600891b88a1f20f44e2891e8453005c355820f0452427c14c4435860a1fd4833433f867e17ca1ebc029227e409c06985ec878f027c1c34253a70e0b7406880cf1a260afa090c0870fda021c1eb803f0afa04841298839078e115c303928b06690f1e0438839086a13d401881e300b2118c20a850f228e22fc1e392d11235143e3c8808684a7021c1eb803103c604847d080590afa20e421984350a1e115c38091b3200202541d5914705320a0c7cf825311f6419a287c3d7010e15f40908839086a10b4219803103c601642a784630ad214a48a38881034a43fc880865b012a4d245388699235e0c14160850e944f25dc4a393b90dd92206043803100b2078c14c8283240a43c42104529807e02e405b84210a5240d49d2483988c24a2c8554121810e0f5c01f857d024220e409b8ee10c0520e609085690af6021c1eb803103c615f42a78461086a1c7c32d8617852e0a1449486168243021c01f83d700b600a4008857d1102048422b89b7010e0f5c01f805b002200a44408433086a048451388391eee21ea513c03103c6056c7d7820d03fa455c73184db24d104861eb8087007e016c008802902422206230845f2156413488784db1f6d20e604383d70062078c2be854f050a0e2c2bd85691072220421a8a27073a0ca488685e10e3e39dc32d86178c2e2122513c3b122ae115c30348d985d2096a41cc3570ad2021c01f83d700b600a401881e30afa2204219842d0842100c23184bb073a455c46c89b7050a20e497382970ea1236626d815b122205b40fe817b1a2d2206230839d21550f5e1eb80870fdb4ac496d835e88a707fc6a043d7810e0f5c01f857d0062016422987ed03623f3c09b860324220cda3f6c453010e0f5c2be8791874204dc8ab450fa77221b2229c3d7010e00c40f18fa108a601642be81b1228e0f0c28784c7034e2ea414c8ae9012a3e146d6450f8786451c018805903621e443f681a521fe4404574809522ae36b428792748fdb00fc01882990dae024c94086b30b9e446c8ce8f71041d1e461e19147006201640d88791034a43fc8808ae9012a455c6d6850f087e0f2c538479180b20a6436b809325021acc3c88ded22fe41ca3c8c03f27ae42ac1a3818504a62362229c0870afa0eac1d090ab010e02dc05c803100b200fc2298423083214a444a8299026a1fb2229c087253629a42298a27273615862498c788a530bac08793a488a70a6436b8ded1fd22ed20c2c019013e06121ebc087007e15f41eb84f500b600a473643d7810e00c41eb803f0afa0134142805b005214a414b8423098e114c2b04529810e00fc02d8029053214a4211887b172e25c2294c79102b607f44408ab888a72e5c2298bbd273231fc2d785288ac33d6c2b0459f95aa22a21ebc59f010e00fc2be805b002200a42bd8357073a441c8ab90ab09b6490414c8a7b1bda0f5c13048e58a1a23922cfc0870af600fc2be805b005239b4920859e97a3142c8264bbb8132078c02c805722be0a640ff909e95fb04ec8334ae9895633ba56cc2fd0dad2b56449889b175a225a549c5471cd5265e0ad9050929b184c4a6484188c2470c642475789de217497e822c87b3106419583d88c7318e44204143828605820adcee302b518fe97280a1014a0cca0adcf6f2636134c8d4411f95720a62043c11f248e021c08f815b0c7e265c0d18fbf25ce15a42be84ef0a2e0a7c14c81e516d2149442e84db026e08b443d8c0712ca4c4422b8fbd04c20a0c89680e30ead265e2b4820d115a36949618a928c7f021c0ad857d023e13bc28b8997041a4b0c296852510ba08b409b8ad505ce1b54166829725d6227431f8e67221e2b6422b884912f625e44a3896f123225cc4ab818d0d6e161c171809102523a7a56cc2850ea12b5643d8c0712ca4c4422b8b1d180222740a587578eae25ca4d7ce671a19265e08f8e630afa2e8c56a415b823e491c08f899725ce15f404384ef0ad244d41ab852d25fa149442e8ed109b6141c34c8f13135e08341168ecd053221ec7dc8bff02b6106493749af8346083c6d281b702bd265e08f92470afa047c0438997041a13bc29284db220e3f3c27792fd10ba08b4292850709b60b0443d8c0726220cac20c854f05323ee41ec910f1581265e08f857d1cc6265c43d8ba317e5265e04384ef023e15f442e92fd1cc6153c7d7822d03fa1be62868ac0855b0b7415682988c6f115c7db411f8afa021c08f86371c1238ec1c585690df11fb616a90048df34564173916b034a12ac04b8e8309de1be439384630672110c44f84091ac91c9e6a585788df311842968285052e14f48578d588c6f021c296811f0afa021c0f28a3b109218dc32dc2d50cb6083a31bc9290c6d196e7fc81a10d3a3694118815e8a7b180c988929b08c631fa15ac7ed15d10abe0e88ad8823f15f404384ef023e1b5c1578177017e45ac9618a3b0a4a4bac1ab84db0a0e141493c846308c2110c8e1889f081219740179001132d0abe2be8087023e1b5c27782af2586149442e85070a0a297489d82b50a7a0b4473391f7053114f636b8f2f18010ad65f9820f17564c0415a8da7217d0ab629e82ad04aa0afa1a7c74f27690abe043857d09de4b0c292885d10f6136c28382311f5e20540ff81fd20c605d4809820d1776143461a411f823e) (ReplayFast.packedGroup 6 0x153c2978525041e136c283883f04a7094c560452f889607ba1c8ca231176151c1c8852e8a8f32f41c8c81f11720e44458452f99c2199c66e450f87020e0c02092448897112c16082990366349a225c07b050a058410781f70896288c14c81b31126206c454852f1135112e14c81b310f510d63bf882885d72bb40568b40824333945c983ef19e902765e48d8f07de360a03dc29f0ad215f402e835900f600b41ad8ecf09ee4d6c04e8121119a44d416882298532149442e86d7135d027602e84f700f6408c0f2802d03d2083c09080eb1b4e3694292809d09b64d9410190d88243079407790f1019e027614c8ffb0a4901ee090820d0afa01741ad8359005a038c142935b05d6104c11480eb02ae056489a809d03de01ec15cc3d717fd02766fa8fc31a7600fc69a407b8572297415f93ad2026006403d8181013a10f42874229841a15f47d48d888243017401684f706b60d140908f7d082615f41ac90f11b4e44d41148da303de3f0c36c803f202610f46678cdb19b2109c4b94229a1e2034c0718285045207bc6fa8fc30db200fc809843d0a1e4b8435587f718c908a614282b904da424c15f843d04b617a480988850a1d0486090805d06b60d6401682eb082608a21ebc3e1053108a61eb81e31f523f0c89a86d9007e404c11443d783de0ae45ff8bfb07ae03bc6d291350706404a1ebc01701a2042485784bf05321a640d9918485d7439402e41218afa01741ad835909ee4d6c09041b5836a33e2090c02d01c60a1417581ef1d4e104c7d48df51f8614a40d88da5226a1b6401f843d0242404c28742eb841e00b407182852046104c15c82bf22b60bac0758da7226a10f4809850f060b06d423642eb841e0a14077801702120bac25f82990d3206cc0dd8afc85d7297407181ab20261f5c112850e857f3f7491042b9a6360e144d142ad88da072a114ccdb1922338466e83e719b104869708c9f036d021e25f880d09810176043805d022307a4018405d810e00c42be808703c6017409082e71f9e08a48818111041a0bf48af8546822304842be805d04521c040d2808700b23f3c2ee81e31f32196c27a88bf0a9e395c107869d1f42044412c8435002e4b441c5901110d908a6043812103c615f402e82e71f32196c14b854f04520b0410682fd059a0ab47bb8616855b3f3c68c857f0a9e2bdc44e839d1f6a08ac04586068453021c09081e30afa01747cc865b0a9e398c30b4121824215f402e856909ea021c0f182990e3e3f3c1758b6902e606049148bbb23660e8436b85468243017404381e30afa0484114820d09ea39ac38f81370bb644b415642538a1a07f443d42298afa017404384f503c604840b088bf0c063f3c1ed85dd124a0ae4472412189ea3f0c01d871e80bb08a414b8087060a0174090857d009a0a1412982fd22023bbc1eb4253809a398c72b86b50d3a283c4858a2684530c1402e8253247a15f4225820d010e0c1402c805d0452078c09082dd2452451c1e182850532344c97f82bf200209c45d48ad9192e1acc0368bff23ee2e922cdd32d0531094e043830500ae01741298e7f012a01646cf922903c60a649408ffb0c3a4432129c30508960834043805903c615f487882530531112e043830500b2017411481e30242112c73f8135012a400480b906701a60aec35186a50caa166a225c57d26022fcc11490288643496c4d6430580ba08a418291b117f63ddc49443058452021c0f181cd024215f414c826310f626dc1ed8bf7163a2fd46468a60823b10248fc4111841e15049c9405d810e0474190857d0242078c114829700ba0b5416682c10716153c380886c80bb0b9c05b80b900ae083c182805d0a821a6c34c869d27260aec28a84351f02443400b8b251b4e17b40889387202210c42254321810e047411481210afa0c8435e82990ea202e4948475185d60b0414281571f0203e408783ab0716013464b846117fe492c49c91fb13651af61908087023a02e45e343218a9e08a41c58321058225944bc889d10222462190c57d010e0474114820f0a824e4c190405d80ba083a190d301064225ea02ec6bd002e41ac02e46bd9b5a080c12d4321809a0a641758f81021e259477c8972823b1fd441c939b010e1fd46fa8297071608a42be804d0a9e0a1441e888105820b3444e8af7220e21244bc897b12ae251c3a88919088a1adc600818d02520e7422b8321011e1af40a5811c9103398c7f39066907b08a48d84839810e14a4090802901de3f0c7fc92e700721a7432147f5850a153c114838b198d1fb60ac81571cb51be625d86d68b3714548864229810e078c114820d22be08ac01c8fc302ea05ec045822d0afe3ebc2be815d0b360a5c7a7889d0c0f21244b7897b12ae251c35b818d094646aa2cdc08703c608a4106822d045605d48af817b00723f0c0ae857b0b364434355857d055908a604381e3024215f42a7820f03fe07f411486071e361fb434e8ff90df11fb63c18fc31a211be60f18faf1641181e0f186071f4248a404c8ba91da636b4355850d15e6232461b460783c63ebc37c804d050a0a5c73183d7921628345134229810e15f42a7857b041e07fc0f18faf045205846d28231036e1aac34e86a507ae3fe40758dad07622e8c5604229841e07f40ff81e30fda1a74303805900ae02e46d68e570451181e0f18faf0c0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a4106815f1362060c03780370062079c0f4856a806f15f41d385790a0a0d5c01880b7152e0e848b080b9147601bc0f48037041a057c0bf8c2b229a21047f281ce830734d42e8924082ff4a6c93e403786ae01bc018805903d200dc2f3817da15e11846144037806201bc1d383a122c20d5c2bc850502fa15f442e8f611476079c02b805903d207340548f811422469c32e817f0dae0bbc6108bf117d200dc5ea417d82fa060c69a88c90e8500de2808037043501be1d58ba9012a4a2c8b080810d3e00c40f481e700ae016400c83a714762ea404a92292516457c183836709de15e47928505078a110c1e592f1128a40a403743c5975202549459147034e2b541af81a706a613041e2845e95ab131434c9348894b13c42524a719196376234fc0311582079c02c81e92516020456a81a71cbe4a2c00b84ef041a15047929067098a1a7c5384ad5a5162b2e0408366958301648008ba887b33b341ec474585ae1d12534c3a7105d29862838f52944f0ef49af84c30d464762506c5f5235a476a4fac6b304e24c4a4eed0511f82072a04fc17b013d266617182df133127461cf906c91b309d446c49c59f5e167460949ab874e357a1cac395017d22e634d90fa872b0e9c41488b9072a0e9c51d8f6107420eac0f281cd042e084c4e289d1145626ac4ead1b5053127469ea9088935745ac1d38a3b015228ac0318fa71aae3a0c8368283023a2da427084f31355271604c8e23238a3e840fe91ff00c61a743528eff05b926de1d3852f12d7065c0ca896a917322e44c9c3a7122d24868b59159033e353c84448b99172069405d809522b2388c88f88c09177104c1b248b9917202fa3a8c2d5042d0e9635982750dd10e561d38917042e264c1d380bf1052084c1ca8e091c460b3451d9394872b0e9c05f88290742264c92381e5050a28ec14c8395074a0b4c3a8844507ae366c8364751a48e45ac05f83a1074e28ec1ca83a505a63d841099159117628fc929820b1de2005c9d98e771ff60a0c23085250d361a8c5ff84f31dfe1d4419048bba48e45ac05f838b07420e9c51d8395074a3d8410982c101323e840db86ab0d3a1a9493182831dfe4ebc23188ba874b0b743f5906d20810e5684491c5012a0e52123c9212509086e858821b048d030e0d3809b074a030a4d7c977113a259483089749327264c05f45b18b5e16c2114c2291ae526b627b805c935731045ee918f15b9142e2858e409327264c1d38828932722e414b81a503de456471180bb042e4eb449c82fd0dd122ce22688b2917307bc6d183ab05324834142838b074e0e8483688b8931b16bc6cb498b88622e02334c6670cd233ea2f2ccf30cca33d22a4c5e50a921aca02ac03500a925b61b289699c2a4f4433e48bb902640f21cac3951e390fce45d906e87bb0f741f98d70855f0abc5ec494fa1fe02548da4337a5da0cda49cc095255d2496750863a923f0b0481e491d8afa28fc1b249179632017247dcdcf1ca92396244844291b3456c35948b9a05247ba238c8b91209037602e821280ef037403b8471218d13962728c8709d23222272c4e509c6322a463cc0509c6300a45dc8b910c623d245cc51d13cd22a62748b3c91370d6c1094449889222cc24289dc8cc3168c330485f832a064c42f409f8302038404f4885979e2fd21e0c01707824e2a440c1b31f5d001e003906890eb23649e9483d82ae03ba0b6c62102d920e624e84a1094627d2414c35b00b9204673882dc901b0d6c3fe480b96062d740558ce08ffb15d402e47f59d16072a09dc0170276082a0e9c4e703a51ab635b86ac8f9b122421f477f888e33a2038c20b1d3201c47fa4447960a02ac5af42eb81562c42057c447015e0baa3abc1bb0f41033e0799027019d1a0e2ba807a8c2f089450b45678bf6121e33986770acd120630b84811326121c4c5465b8bc244320e9c02103a5143e341850e879f1a6432d413d827a0f3a3a8c69b17710b2e27882ca857b00fc4e841038d8a040a025c00d0095096612c82bc8e8701644d5454d8d561532391c6791b851c7e1f387cc8d7b13c492a41d389fe074a356c44d1fd90816102919a8cb71a948ce4655850a2e22318c7fd0e86231a30ec5810b061c8a30bc9d51309181e7478c328bcf05e40c08f5c829b151c0a7814d161915fe56f8ae507fa2b5a076c0ed01d6006221ac435177d151e5cc8d0502962d22057c0b1015e2b2a067c0cf088514be799891712da25aa244c69b0d5909f643a827d1a45075659f8e9d03a909f631786311afd09ee13e827b08971a6c94e42b7856e143440542f589120bd21c8c98d12d2253c5d6891c856b00f472542559a86351c3158d4884a72cec5c28cbb1982437465f42299afa18ac6bc407b80f60a7a051c385232e028a03dc07b0582017427b844b06b60d642a782290a4a21742838381158108a60f7802b00b61b64560407b8452017403d8a2302c215f41ad835904a600ac02d86d90721094e2be835b26020ad440f422980ba13dc2b4829916d2112c2be835900f6094c106825505a244b41418d9b119a14bc0f785250452136c0d1918702b914be01585e710f5095614c84f705ba09543ab887a84ab2da40f7802b00b645f42f3803f04aa01b468d42538afa01741ad835900f6153c0b0852f0056016c10786d904a514be03d805d02c215f41ad835909ee) (ReplayFast.packedGroup 6 0x4c8410690048bb715f433989930bb52c16801874f21e9264e2ee8fce8ce713d42a086730062015c01b820d164a0d64810835b204a3dfc85383c3245248146a6899327ae4e7c21f4993a4f6230c06c8b0518c9176e2ed857d1f9d176e10686730062078c4d88a5d0afa176c55d82270dae387a2edc5db0bc2136c10686730062078c4d88a5d09ea15f42a0805700b204ec0e59001250246cc0d883a10dae374a339c67317d6264a339c9930ce619dc05f8177227641924c9c57d132614040fa820d136202fc1c59159248e40143b5cf510ed52c9e04c91fe964b01742b54b218b2a4d0a58cc5771c8612a2588d31b0ad52c3604c81b6961328ac6cf4b05886a43e2581c6c10d8626ca57ecc6909ce30f22ccc2172742084a196c59907020cb49a1913306c216649a18381065a44cc28385130ffa15aa57dd37b03e52be67d785131fb92bde1f1809c95b300dc99d41d980660084275914503b21db48428e511b7a169c0c98ed71f992b562738b6d1ca12abe0e68030947b0e7c0404a3b8da2487a4f6c29903d527762448460936f407c34449919bf21e848cd498b882a118c031897f85b6180a4acc5df13151ba66db88e4891712442454669a0a240322f2cb8d0cd217922cbc5970dd123be82c820a855329747c0412f825e0aa2350c41300c5033e4ac84131d4e134c231819f00523bbc34d86a108be2a6447780ce92b314a485e473993220e9c42843cb89ea0f2c39c4953a4ca13c42ef8ea2929f253c1ff83f919d1253e5c883f1172520f631f8fdc8d0f2b4c6168c1f0d0e2f52068c0d1107924e61ca81f4922348fc21140d381a64d2c7dd490fa462221a480cc1d03ba076c57c48ffa3c248547cb48d99f263f744ee48c3964e10ea0e8c1d1249d23067528b9a8edf00b42098f7c878f02043b78f59005214a41e3489f89d63b0a42ec1e30061147e271851f1e7637fa3f9cd9b1ced1cfe6cd8dc5201d1c9e32382c71db11ba63268f368d9f0a4c4b346b19ea226da32ec65d26b91a7e73c926c8cbb3dfc966445d853e117231ac3a71d4a12ae0308b9a88bb3d44857845d18510b6e16d84ab02c116ee584831089573c5c2558357095616ec3668f170d62181e1ce90c28b770b6c10a456b83da00c2255c2db118615f4255455f982a371229fcb2b18ea313463986ef15b514060e68031167d12ae34090cd06c9126e3698ec087d70e5414f43d9826a00c21e5c6cb09e219cc2af85bb0e7e31ea1e2c4f10d664b1c70940038baa002400183eb09360c421dbce2520063f121d1cfaf26090ce61d18dde855f0abc5fd432399662e0c59c8ca7193a1fbc65c42e78da23b4210ec1ad04390a3e120828f05f10b660ca844d0c220a4c843423b806202fa10dc15f034a00c405d8e23012a025c6cf82d901aa08ec10d42d98062069480080ba843700c40d280bb0136086c25680e3050a0e9c0e783a7120e23fc480838d1e3d08ee710829a84371c0448241cf8d821afc48741838812409a0afc18302be0b9c0149159034a45ac25580bb1c46003c1d38217042646d449c829b05fa28f446c8e8511bd0616204806283070b9c0149159034a388c00683a7052e0e540c18137125e23020c1ce2305ce0e9c7b586cf0cea1ba439181ee82bf00b41d3805c820f01743a840c19bc6105416c40718476468c3f98f0080df084c10b820305b900de018805700b20e9c7b08037020e01c400b806f030a0d2c893836080df00dc018805900e2005c968810700de07a4060815f076e0d820afd229074e1c9c857815e818301c404a80370182067c914803100b20e9c00b92d1020e01bc0f381e908c2466c1b38183238615f44a2914d1855041e1d3808109e6026c4f6407180de242c01b83c3006201641d38057003228ec0378071020e07f40e78217129e0b4c15886d717ae4baa0e7c071074e00c402c80570032041c01b81b100de07a42bc885d041a086c2838a0f136211840afcc65074e25641498c28820f00c40f481e7020e00dc02c81b100de145c02683a70426083c2bc885d04360b342838a0f08c2251406c8afa80e300dc018805903620e9c02b8019147601bc03881cf0416084c2bc885d0a0e283c10d846102bd086e1d385790306227c6a541cf806e0e9c51d803103ce3ebc04c808106a62a5c1b040718062016401b81b1074e015c00c8a3b03ce01c41e581830426082c04c8fa1122242b20c1ca3b09de15e419c897e80e300dc1d38a3b00de118431a80710416084c42e8a0f02bf319406cc3a7277101c601b803103ce07a472f8ed318521f1c4a24037874e3d8451d806f0062079c02b805903d202e41d09161006e084c0c1839900f2430c82b8f8100320c8c6db8db501b21fdc230815f200601c20c1c037074202041b2415f9f421a748b49270806f0e9c2bc850506ae00c405b8a9709de153c1d09161010202e41c58f61147601bc0f3805903d2145c2be803702be4a6c231908b1a6a060c8ea8b8107be073c303821a839f0e9c10689b1064235da0c1c0b9016e00c402b8059142211f423c8699170245a429f415f806e15f41d38357006202dc54b84ef0a9e0e84040838b147601bc0f3805700b207a428b815f0c0e060c0e78445043748d44a98587238e267a0e7cf6107b2179c3934183a77a2abc00c415f8afa0e9c01880b7152e13bc1d09161010202e451d806f00b2)) (q (ReplayFast.packedGroup 6 0x150a5b6ca5d256912a652e84a88e472974391441f94ba107a5afca5d17652d5e52e8dbe969f297468c4b4994ba35a25a2ca5d16e12d0652e93ac857b297415e4b3d94ba2ec235eca5d0d79011e52e8046967729749764b2594ba4dba2c5ca5d0b152a6652e8a9895f3297488d4af794ba4baa560ca5d261529a652e92ee944f29746ce4a1b94ba4502505ca5d2275280e52e8fda940329747f445d194ba17423ebca5d0fad1ace52e86b2830f29740c34931848a0e4c49849ff94ba3162252c4070949234e7e883bd23291f6e52e8e170fb608e2318c6311406282c500849113fd040e7a782cd0206234a4fbc49103223d547228154827b005c7bd8605027a0d4a053c4111e91017e52e805f002e029a47ac8f511ed26b626183b09357003c00b830488a7003c229499385a225460fe82109053297404c90891e36016409a882905323e044518db492370e9c2ce915b1aaa00dc0f641d781323d2c0d981d703fe3e846d68d548dc71b8c16e4453802e114a182c3051f612436248939691b312f4211486d852e29f22b9c573200e1b8e52e85730d96499c2e442b789e60adc7bf81e50f42148472186cb0cfe0b4c339801f0426217c1ed82390a962fe458e8c0117a62b445fe86e317dd217e52e84f3063640e4007859324d90ade52e852126f2178472186cb1d460adc4fa4833839a00c474241d1862a1062019c03303a1202e01b80be8f9b00b487847c7805a0d9a195c32b068e42723d0c1e91dbd1c9e06786a08df3184c09f44ab874e12aa0c7c6c7031d1aa6817866c8d4f2d0c0568cde8ce7102c8474649815602c45ad461789da27da2f4ca691065176e40580ad01622d122d6c36706ca0e7c86143e395ee0f8c20083e91b0d167e987881e8617139c185438d871a45ea2a4c7c516ad024e04982828a8f1afc9a0453b95ce329c6548cb521964512275c0a32025134e86484d3209d132e26f8e430a7619fa025c013009504be324812e800713b4001428f89d638020cac195051d0f0600883c089031b3470a43398da20ce2236c457144d10d60cb885e8083010430b43cf8d520f3a1f9c56f135904ce1d3813287bf22fc48d41038336040a1ebc44507ad0f3616a84ca83ab07340ea43918d4e07d21c7c90d07a90cb62c88f2086570d1c7f5415388ae3532095c4910d8a04ac3228ea90b5a054a065c0cb074e40a2176c3a7042e04cc10742e98e4e1d642a781f704250ade2b982d314350ace2ba85cc855b08cc6f2887a8197032c42441c592ee25bc9dc838f0389096696586cb0cfa17ec519423591be246411a884882ef08bc4bb413b9d0e32d2099c13b0266353209dc1330bb615042bd813b017e45ac1d0835b06ae20340bb8c151f723fcc9c1841907be25c20bbc20d027602fc40689b122b240141ab835b07420e2c0bb857b0afa04cc2ed854f04b20034156893903d614240e581fd05d909664d89159200a0964156c2e9051607f42dc859f12a20e4449b8485196509664d89159200a45ac0bb893903d6142498d915b2796096488c89aa84b3072c15681fd065614342408c38827715ec2be820d0266176c01b803100b2015c09d83a106b620a405c80b7164a448c4d8915b0dae297412c85d10659096610689b1006e00c402c854123c206ec3d09393056e1e3209dc03100ae016401b857b041a04cc2ed8541228e48a409d8b6925023dc46cd8ded04b2017459291e104fa3e4c3a7927b01b10966753900521e2107209dd229006200dc2bd820d0266176c2a082590ad62c94753829900b200dc9688e5722063b4c34d86990d3a0f049c6813a84b321740188f35007a00dc13e80d9013609649229051141d096657c81b7044e11b446c83cd0f99080e64b82988267080c04c91b30afa09641018e3506b6017412c820315ea07f409984450a9e0fcc3e381bf036638cc28082b287e7096410180991c1207f4106813307860ba6286828b18390966101803700620ba41ad805d23c208344d8825885d315f401b820302660ba434e82270b3a15ac10681fd164a03644d68e5706b23a9c86486a107b6143443242e9840600c42be8099046221740d9820d03fa26c417442ed8a1a21b2174c1330a1a251460e42598172080c04c82ed02662ec4196425387e632d2101c203041a09642a78031248e08ec1c589b1088a19ca101c259041a15f4099854104a6080c1058e9914560f0c4d882a90df20cb408788ca84070964129820d136204cc2a082e904060f0c9c98059016e02e41548bb11b6a0cb21e1c1f5057713bc3584253817e00dc12c856b1e6a48a48a3820d026615041299387145643c410582bb0d461a6438792b90a8d094e2be80bf006e09642b580571e6a48a410689b1026615042bd832d03763fcc8868f71240e17a43a78252865b25140a4889c84b315f44d6805d06b608ec79a8359017e015c86490f50266083435092290786153c12c86a30d321a9472b8eef2686152406c9281086a167a12cc9ad00ba15f42a0835b017e08ec02b90c9026608343508f35228e0d6412982bb04b23dc48868299065a3ddc06c84351139094e11d83c3017e082c00b8ac125a2277436b850d0d6601b412946b1a5aa07d2339c9370d61151e82888c8829b368426f81bb04bd05260a68547169e05245cf4133841a19cc04c82ed033e42240ff80311b5a1f5c09946738a82) (ReplayFast.packedGroup 6 0x127c1ce89ca817b28a4251835b06aa02f400e8a430bb2052c55f8aa51c9e2a0a05ec35500ee13e424f84a1093a02f45098a5314964084853812d07b6293c3c586e50f6a0ed424a85d3218902f61aa8077017a40843878a20817b01dc1ed840b0bb2052c5588aa5017a4cc2387c14b0bb3128c24f849d116222dc88788b48683297c7bf807780ee28a219ed0cf067901de532870f068229d42ec80768f37128c24e89d7073a271a2ecc02509d20c443cd877286831f342ec835506822a922ecca7500ee1fec3e68a8d0e1e01dc2ec8a750946128454a866314ce1ed43f1907d14ee217c3038481068e27e41de89f090bf21c41a384a3093a20e41de89ee8ff72a4488a8a948f9b1c3c53a80770946371c3c5879b8f6a299c537478f894612848df4785893e1274993834713c11c3e5378a7507fa0d0603b8a750cc613a452f835509460d04531467380d2128c24f932f0cb901de2ec8a72808f10b41b98333107201dc25e80468cbb127c24e93328bb329d452d85d906b628dc1ac8a9f0cba2874034812d1bd628b232ec4f7093e127475383db025a2ab43c586e50f6a4d1c24b8aab0296103452645d98bb22992326c12d0f0a45222ecca5f1452176453a802509da0d5c188876d0ef204b453145d994ea296c5358a3107b62a5420083e7148e2a4406a8a8f06ae2a34034812d0f1e1bf4516913f14310c7e707831e83f7128c25081fa8b8f2fc42cbcb1f15a602ac60f8c2122ce30ba133c03715ea2d2207bc2670d6e03da2bbd295245e44222b6c19925b1151e36885c8898b017410b42b3a05e0aca253c51d0a8e1a3c31d4443808e3a0a1f1c51710650e9694d8862856f0e540f5422b9b5a129a113c0991f42246c11541c188c62e420c7d31116fd058e1d38037072a14b209dc6cb170503d607a85590fba2de462d85d918f24acc63741318afa04ec36582170cea282c27986731bc2084c97e82d30a56217c16582390b2e16f406582b681eb2d846c28bcd1b1a43746b340a181ea15f40508131139e0ea409dc723042d04c607a80a108224b5c2be83a91bba28fc1b140a182763ff42be80f501423ce475f86cd0ce6058c1ce8355044e130c0b8817302ea04c49a28605062e070414c829f1bda06dc17a818f053b0ccc198801521823fea0c7c299053e0bd49a2860507b6063c33a89f5074a21ec14e43a581962ffa17ac1bb0372390c1d241c18ce60f8c21e82170cea43f49a2860505ea165c8ff8239038233521f1d3451efe19cc1e98c152636410c4a281f101c232bc68f87fa831f3d9c28a84ca8263089c07a8163073a028409d8ffd0afa3ce475f818f0bf619cc7bf82db07c60a7c109869f22b604c21f1ce7b0d5610ec34293bb116630a217ac7fb1ea232c42808e7c831f03d40508163073a1b3409d818e844f03d40b1839d027602843668411031f089c5c9416381ea0284339857d0d9a12fc262841102c605cc3029345014e117c1b1800d08861e6c892413b81ea1b341d484bf014e003c2b88363098a05c405085c70ce603c2090c121173e2e3c1f38b7e813b02741f18bc516fd03d67fe82db01ea0f6c0c78ebf0275063e2be848082df46ec0f640f58afa03d475f86cd0cfa1a0416d86510582385479c894513322074424889d12ea25944a3926b093e495c07f87490ece06b40b78091011e25bc7d7891881eb063c17a839d07523ce428b8ebf0d0a03d217ac6cd01421a342848ebf0cfa1944325864d220a3a5c262817302ea3af45428af9036e005c6ab418f8d9a19f417a8ebf0d020b6c32880a11e721a3432691051d2e38544b883170d0a063c3e68d9b15f2107400b801508ae15b428a83331f5e355a2b6c1bf20ba0bce0658bf0831f1a140c780170e1e4a1c0dd829e831f0b0440e8cab0196212444e897512ae25944bc891924d6063c24f82e10b0e023c3af82f30dce06b407c8ebc8633117c26142f58752454209dc68512e222744ba895712ca1b0c07382f481eb21244b789651e8625e204ec3e3013a2dfc1f38bc2814302842bb84f91d7e13cc2b6910506323ce40658abb0f06016a050c5770d9a13e433e8681150e2db41b1839d1d7e194416d84f30ada0b048828e1506320c5426a8f390142082c00b858b01ea25f2050ca871d7e0c6418a84f31e7204ec11280a11066016c32e43d185b6018a09dc31505b6018c36684d7062a15dc27c8e151d2e44143408b6d06c604ec1e88ebf05b60e74279856d05823ce44bec4f916ce2e7c5cc897c973f04841f4840119cd2e668198c0096db15dc36684f9150e385451f90c302764b8a543c577042525f6426898712ce2a1c4be413b89e615b479c83d31d7e3ce48e6829f1ea204ec55dd1cd108d0f461e88b6d097a4752113c57d042613e47e986cd0cea058c35982271bba3afc81092d71d0a19760f788dd15763774483865d105e0914031890f16cd2c662f7868094bb297458c44cb94ba132a4acca5d12b124e652e893887d729741f543cb94ba0f2a3f6ca5d0fd92e5e52e8d3e9187297446143c594ba0f121caca5d072927d652e89f4866f297419b48f394ba23ca4e2ca5d13890e9652e83a4924329744904b9394ba414a5c6ca5d24912ba652e8ae8952729745494b8994ba3dd21c7ca5d071d2e1652e8cc487a329741e84b8394ba40e25c0ca5d1d190f5652e83d496e329745e5454394ba))) (q (q (ReplayFast.packedGroup 6 0x17848c3867b0cea07341bc817904da09bc154837b00da0b4c26e816d138a402c09e878706c10dee6688ced192633ac66d872520f105e61bc80590cf2484c1db825f1dba0e9c391867b0bc24784036837b0b2a17f427c817f1d2a3df40bc86ce86f70e9c92f4379874e1c8c0fa83a70e462c021aec3b70bc219ec930859506f20dec27c835c876f097c6f682d31b350a86567868684bf178412f84f90822181212fc67b06ca19e412f8eef093e178446584630c463fc42fe83410a864aea12fc67b04ba17841b28367054213542fe848704be0edc00b8dc906a5121e15085fd04ba0d9c1b285e1230e121c785839d06e641cc9504487854217f412e836505a604f62f082611aea04f2150c5e104ba0d948c38605080e03c4150846d002e0b4c86042a18bc2181412e83650cea19e424f8487092a0d9c1a08d0d04e20b4c15083b1097a1272150c261182a0a846d8449f85a6410a24ec4dd00bd09762f082d304c200440538679093e09741ce84be84bb1784169825d093a0d0413c86790cea27d425084a304ba366c6f681f1159e47b416b846a89471784169825d093a0d0413c86790cea27d4250856a893f1784169825d093a0d0413c84f90cf219d4686849f1faa137402f82d70945127624f85e105a6098400b8d750939128e05081aa8943127c27c86790cea2bda24fc5e105a613e433c86751d460d0412e862104f23a8c4fa82610b9214ac29481ea893b13e42ca912906c602841d844958cf219d474582790a8608e20e3ce8b038d04f600b835309aa04f2243c59506923432236c5e11ce644a427c859487c311141f044519b764bca129c38b1ea2094a225c48703d910f60f681f5007a1fd2000c0010cc110ee00087d087ff00046e643f9800219aa1f8c00123050fb6000901887cb000437343cb80021c721e2c0010d2d0dde00087ce868319e433a86b2867b07d482581ee863f15d45d041fb8a1e07ba039c073168207ba039d1cd1282061c039837683b329848ef418b80763f0a0bcc18b23ba4b3a0a8c6c502a211420b3cb590b562d6a0aec40720e1012e278934509bd010e2df85c50a9e37844dc84330d663a0c00993050a0e010c1b284f317b61c1410940438b7e17145308a2f06e63e34009804313724c1402584330d66150c9e890031e3904b62038602817b1cbc4cb407783463b1a023c3a908c500060bc800102ce29942aa804708da1e6a023c15d02f100060b3812d14ca28a405e849f093a29bc0fd80010296125c3d887b50f3e1dcc1a08e6f06ae04b45328a9d008e2ad2000c17914ca12ec222812d000202f403b85ef14920dcc7c68357067a291452b8a1303b229542788507137214942958457086616fc1e241fb945202f4096800114ca01dc18f83cb14aa0d5c52b8e6f03f61db21e5ca29017a009424f849d0dc90cf65328179097604b403b8373007e453c8558e0d168a4d1422b861b0c9e17fa0b3c0bd02ce0f2c1ff83ed156e2ac41f88a9b067a0c7c55e433d817a0f2c1ff83ed15620cf403b43cb82ce000405e8a5314a20f9452783f114920c7c1e58a5483f71b6c0fd878f142644f452243f1942a04b218fc0bd09ce28a4012831f061d0f2e03b8001017a294c1f28a4f067b177c394416780020cf405e412d800202f40968167067b0fe41f88a52825b00045328a29017a01dc24f849d025a2a945258aa302960ffc33984970f6a1dcc7628e6f154e2aa42e183cb094904b60008a65145202f40128077025a1e2c3da843b067a174c21e85c31aa510f605e8a290c9a139c0008abd0cba295221dca29025a1de43b68001017a0f6c21d843d14aa139c4f1443d94ca02f4184843d00ed10ee1ed8a65017a0c2403b83ff08762af421ec6bd07960d9221dc0bd09ce43a20bcc49f093a27840bc84a314ca0e7c992417982f22994251849d074227320bcca65076202f4184834706ca15f403b817907b6059a0bcd08b2256177423b4167800228a42ec8a428003000403b8179087602f418493a306c9000603b81790bbe0004744843d02ce10ec05e830909461274327836509ea19dc2b284a90b2a27320bcc43b087a000405e830900ee426c23b83650bba422a000c43d02ce10ec53280bd061201dc00086930942127420784150b72426c23b8479119a1a8c34c817102f23f4441c88c5141226a41d0839f195a0b1c43c8a070a9e28d43fe89be887b21c40b3ca65073a01dc21e841502ce11b40ae416780ee10f420a9107081e128c24f84a113e626ec6f68167050e26820b3c4a3093e01dc20a9107137610ec53280010d26059c65683ab0752153c439922d13f910f621d80bd061201dc1b2903b14ca0e74251849f13963da4031443b8876018c03b843b12fe1e1221dca6500ee127c24e840f082a1c3c225849506e610ec21e86a302f211ec4f0449594ca01dc20784150e1e4c9c225c4a3093e112c1b989cb08db11b434d8494889710ec225843c8e1f1c3c0aeca65094612840ae470f893e128424e8839068e2812372c14b092e1ed486a45d38ba6295a339c49f093a2a94525933715411766537867314c5174e55f86731551125634c88d286a310cc359434187d24cc20aec39d139104e609c931e817b297c532834100ee128c24f84a1093a13e405e8355092a27844e689df0f3204e41a8859502ba0ca46a24495817a068c0ae81390946) (ReplayFast.packedGroup 6 0xcc44db8350803f102406a801f08c500262ba8013188e004c12f80471bca037c08b846308c20f6c20484250b42310c56b8c49187e4d4c2ea87dd0fca1e7c37d83b9001228b459141178aea037c0238de5205e004c291852106ce0d942e2846316be137c5a8854281bf011c81780130aea14841b383650b8a06d2023c01317e9010e56083f6803f1b441bc401380260e7c2ba81168027004c767825f0a46148402380df0b8a16fc1aa804305d6007c56f8b7b18ba09345978c7118a2426403480c9006a1b8206fc013180237940e28c66808f004c2ba8c828027011c17384010aea17bc5d082cf00260c6c196866301be10144ed40df808e15d400982cf06360cb4331836301be0b9c2d0826f0ab21f743cf879d08ca0992196c6490d4d09be167826f00250c6e16780130a4614842e285bf05d609bc1d491c105ce032402385d500260b3c1aa85a10aea10041dc87a30fc21e2418d935316650c6e0558c0527862fe2175c4050eba0de2173c2cf00263b3c291852105d6101418d82e7002217142df837885d715d402385ef17420b3c0098ecf0a461484173835507360bac5c78b9521a62e2a175c5210a460e6c2ba85ef17423b3c0558b151626434c58742e7961602c41754047859e004c291832d06360034007804706ba0b9a023c25f008e176a196c2cf0026104413842cf84be15d4571825f059e3b3c5728acd0b42097c561814b08024d4c26887e485cf0cb409d42cf88220d32136c3391045045e06f836280270b9c7678575074e0b3c1a683db08222e84009826d05660d5408b8b7f166a203c3798c7718c20324851426d869a10441368663180d09b62ba83a7069a10445d08854822f198c43740138b8a0d3418b841105ce3b3c2ba83630026037e1a580de80271b442e2869d0d321a6c2ba83a71742148c290836d002611a419c8823225a045a009c013002a084c182826c86db15d434c869b0a4614847419305002609b4109434d869a1b44231434d85ce148c18d800d001e0cb42ba80470b990cb62ba85bf0b2244941b19129255a117a173c5230aea1484202835d06362e84007801105ce0d341bc85bf06c60cb422f42cf9d9e148c2ba8521059e101418d801106ba2e84173834d06f21634817920716862e5467d8ca3029610041b6434d8a4615d429085c50da20d8c22c8631069a0f2426f4379871e0f542c593cb085e11ca1aec523080a0c6c008852126b2254c82385df085e1b2c1a084ca859f0b3c2ba8b328673122c43f848511050b3e7678575039a168463a82cf180a0ce45be80c90296021437986f50f3e428c39e824906ba08640b090a908c2109410982d107721d3c2ea8d6a86bb0e9c40f433987ce0fa45bf42e7a152118a167cecf0aea0e9c20882cf172a052c1f486031faa2082167d02f027509c681f8c0684df2ff40558b2a849b2cbc0558c0081ef0e9c2d08217042627ec16681f71036211442a87590e71037e2ba833901be101423140df8aea03dc06f821281ef15d46ef86cb0c49037e2ba8ddf0d961644964814104be148c29083a704de3ebc4408385035a4bf474885ed049a111428b897b01be041407b884284df15d42918521259205041b1826d9d22152c6ab85ec84bf15d412f83a70282148c136846104de15d412f836684df43248aa913284db15d419c8aca84c300a47e187ed01dd097e2df85c5147a148c2ba852104260ea4230839f17020d92084c3a90aea0d94084931b0b8a40bc29181e70a4207341098b81215e09720dac04b0a96084a084c5750b8a148c2908365205e0ea42308b810425034e536899f114e1d645e040498092356c29192fd03ce15d40e680d30b8e4c6c19c929b1851034e29192fd009204242ba821301a62512084ce2d00c5034e2ba82170092148c97e81b304be032c068d26f17fd0126136852325fa079c2ba85210426073410b810900f23a442a580490b8e00b4068881901a606d2024cf9304c201220dacf7f068a0d5445c8ddf24710426137802d06c64dcc1cf81b5185242bc98d810884df085c0e68bf10b2e4c6c7ef8048836b085c06880ef036a38b41738159009230a464b8a2684db148c97e81e70aea1484109868514fe1eec0d683a714fa098442490af159212e4890817114fe38b43dd81b327b64f2c8a6877e84c3097c7169121059a05cc0ba8a2b1f4e48440db88ee80933e4c98d80490b22097c8288d93040207f424486e284bf37b49d78df884bb2ffc5968add188231f462780ab22cd045e7a3811708c107c61cf8366838f4d14748417989e218d209dc13b0c0505a627692a28227090c1c9819b0d82014c22a82951dda3f84764869502d605a4089416d81ae19fa09ec2ed01af127c2f083b7027a17f427880d7068209e4138825f0cf219d416082d305ae098400a833702da49bc2948c2903e23d420b6cedd24de05b209ec0d7068209e413883b704be178433c867b0cea0b0409e825d074e3b7439190af05a60b5c1308015066e05b61d380a90ad607c449f8f511aa2338a06bc67b01ae09741db85e1230e05b42fe8e9501e20b4c130801708da0d920b6c67b01ae097409ec5e10c0a097c16990db1069035e1db86790bc219d409e816d05a61aac130801501ae071c16b8a8482db097c33c8edd0bc20264805845d034a0b3c5b8413d86ba0edc12f86791dba42bc1d3872304c6)) (q (ReplayFast.packedGroup 6 0x2fc448588df109206a411f8964818b03140d488d904bf3d4468740c58b4242bc2e08c2904be3d4453e80c482f300240bc424b80123b7c7348de6802b00242c9827710ea0054981824a84ef00244298b9b001215d42c98ea51cd209dc13c84f10d660cb40fe8d0b04210cb65c28d1515f2366c40985cf24de17044714325888a0e7c98285c3001242bc64b8d4b261a1114004929b215e14ac9d584f326ea16b2164c2c926710c7e5128e3e86370c7c618835520420f6c853831b184d0c7e2f7835506b630bc6188b6b1856308c33184e91baa1f9437d8b1f0296008c824431b96d603246158b1f27761c1c61142eb815600ca173c525001214aa167d2071fe5054649780091ded030636a81a90182130a073c0e7091e0542165c44f14190a3e0128021158509be8b48307076109b68cd81bb132109962ba820684bf0a14716868484b335ec3328d7c849700242554249801215c468e91f104b1081e00485ca83e3039c44e41c7848600c457741b5801207ba0b4c3a1162105060a085030d3a00dc1d3916b02c614b42bc916903d649cc0b486ab22c605de4a28bf082d34d440364141874e499209dc43108b503de004885281eb00240fa40df8d8615b2025c94f170e0fd46644049868239b2021d0af192e41dc579401f80720e22009c009074e2bea004c16900124dcc2ba821301be007c2918521002640bc0218fd50d9628ac6f08365038e25a2021c01f002640bc2ba8213042e037c02580090092148c29080f501aa114c7d7820106ce0d942d684df0b8a1a2402140f5802615d41098217009605da06fc04b003e00242ba8d5b082e00b49b9831f002640bc10b821301be0c140fe80eb05b9037e2ba8213074e007c6ad8417063e148c0049373005a1034025852101be06ac9c48fa721e2174426f8a171172378206fc575042e007c160821300124dcc0098049039a051c168874f06c60e2c51e81eb15ba0a1459683a70b4202ac04286f50e7a092c8bb88508097002400f85230a4215d4369931500960acc1c580df03d203d46ad84170d1a2b7459680ab01ed03d606f81e90da615d47ef801f0a4200240e68ff91f4e097a06fc009003e01241d381eb1c5a3ea2025c009262a004a00fc13b01ea012c2ba85230a4200240a0800916f2012c09d801f0a4614842ba83a722162cb406f821306c631e48618e910296488c40f40df80122de459680230096007c885857518fa0acc36592c90276379481785230a420e9c1b4886725ee316c1a4834b01be137c8969211107a49720bbc2dd02db07f406540f5803e012c15986cb0276148c0049240809704ec00f902f0a46148400485750b8a012c20f81f106c9012e07a8169074e007c004813b009610741d98575147a0e7c1c58de515ba085c59680ab04264ebc53d884e81eb05a42ba8521003e1714291804b0d1a0d5451e838b1bca03d414c8217059a084c16a813183ee05da07ac01f00120e9c07a84471b5634b207ac0090aea14841d385230d1a007c6f280f5198625147168e3f02e24f2c8a640f59b562d346998b9d115234c2025c01f06aa28f409d8317073e17146f2902f0a46148400485750096102c07a90af2412153410382f1263604c40f540f58276102c2e283550a42007c817804b1f3200242ba85a10cbe4b1c0b680f48277007c6f2902f001215d40da824902760c7a12fc33504b9092694d86bd0be60e9c1248a3d15ba2cb463e8c7918fe02ac43b424991f616846208c7d18f231fc56385ba836b06d400f82b30da6379494d8009049239240f38faf019509261d3884d003e0acc36986cb1bca0e9c28b929b086a2164435886f052628320dac01f0aea3794004836725360e9c04092968263012c7cc813106c905069b990af02820c5c0da83bf06c607c67488212836b48249c5834b241210fc0c08804803f007c0b4c00926e6242a08cc3a9253504260a2818681bf442c1368c7881ab085c058c21305a210aa023c7eb05b9007e0048bfe802700244858bfe8013007c12f801300122e6c2ba836703e2042200fc01f0013011c00480130aea04ec2df8366808f00240f280130aea148420381f106ca0b2c109401f84be007c5688b6702322fc200fc98b0013037c2d0857504be004c00480d5022e40bc47d801f19162b8c62983fd00420c443b687770f3e1d04058800907fa15d4290839f008e0cc462f8425085a31d42ea8467076902c60e685a118d60acc05886d304920864065401f8b4215d412f80130012035408b80df036a40bc47d801f004205a43b887e1051e4d4c6308c55008e0d9a0b4c31102d20f6c58d8f5718a9007e0da85a10aea097c009800901aa045c81788fb0a46148400f40df836a16842ba825f0026002406a8117205e23ec291852104ca037c00fcae50afe4d4c3ee87e50f3e1dd41888df3000a2b3400f846115b6109482a42658b4215d412f80130012035408b88fb039a2b8c01a8e5101562cca0dac5a10aea097c00480d51bca045e5688c05180e00849a98dfb02d103566008de50012004c12f8adf0aea320c47d85a101aa314406fc021061e227c3b684cd0db6470419240d58012004c12f8adf004230048178575190614842d080d5073e011c1988c5d085a2c6c83f40d58012097c56f80210aea320c60085a10566319c36980b106d6032c1b49304808f148c29085c5073e) (ReplayFast.packedGroup 6 0x305a0a2cc3b164631143778ad682571db43b9879f0f6a423499e8c1a806709c4019933d17ca0514572918f189100ce0958bdf188600cc56f42718f621ed46de87730626269a097c02d0ff9001e15d8271025e001c01682990ffa1aa2138c029057604bc0f781ad000e00b402e8367049b0e2c25c414584e22b92097c02d000e0aec004805d025e07940a280c9005a001c15d800900ba003c4ea41459f5e0ec41b3412f82be0a62003c2bb039a00a4016800d03d607d428481cb000e02fc7118945025e23c42e3412f84ee0b9a095c24d15bd001e15d802903ea002400681eb0a12072c0168011001e038c01a8331042e084c16081f703fa089409783c307620d9419d8347028a0f1c0038187031204ac17443c7857600a40fa83c303d61424198838b025e003401482bb03ea07ac28481cb0662084c0fe8009006a07dc0d680d2878700a415d81f503d6142419887c6825f0aec01481f5001216f4084412b82564bd481b89e4825704ac4b1812f131d04ae1fd896112be04ac4ae42e9915622644529037025d0aee006829b00522e6c98181aba286237a083d1430b8d03561d090c2806b00a4016810701aa06ac01a40d5805a041c17480d50575041e0838d3c85d30ba41e140d5801e00340768029005a00441e38297098a037402e82d102ae056406a836506ce01cc0d9888104020d4c1d88fc71be20a0c2cd8fcb0d3a130a1e3c02903d606cc69e80ca878700a40d542bb8052211c0d5d1c5019500d64238029005a0f0c01a8217098a0aea01ac02913da0f0c01681ab01aa084c0ac8157044a00d40c343c38052472a0d5c029005a01741e1403583ca3f54168818105ba05640ab81870052211c0fa8945006904260848fd500c504267ea800d005207d40f58509039600b4008800f128a054419880350ce2084c11283bf021238540a2818703560e741b341099faa1b340d58f9102110efe1b383b10d9a25b21dcc84d130a29e44c343b780120182147c28f15ae00745914325931a0c921daca0f01b10eb68cd9382871f473406543898fae36b405d4387826e05421c1c009147507160e2870112ed0e061d389e685d30b5417641c5895a444488182ed059a0b540e2897b113a0ba44ab437b9ec23b321b5cf7703890cb60298905120624220b7c16f00c1020610b808106b20d6c01586d905da016a0a4c6d90362016c9a1927b164248445e840818aea15f41ad84f7005602040a4832d27723ddc6a6837b036200f42b583df00f50cb61ad8c3482930dac1ed835b06b2104c202886505da0dac2098161080a409404085690aea0d641ad84f700564ee48c8832d226601ec0d8803d186625146838d051a02052467e8ca50b5e1c521bdcd4d22650de61ac835b02f202021b6c02b07a637d43fb409f907e0e0c2ef85e1013d0dae0158369a1c6085a1aec1352009007e01f801e86a314cc1ff434989e60d221a7c4f3005a00dc1e3434d83ea002427892e8855f073436e8e69055d0d2e58b88008693141c17343398c860e1a199c83309d61b72198c4ef05cd0cae0318b6b063f07c44b8425d80c6444c5b541c98db244ca022c009002a3c6201ac509008a001c78c8dd7006a00540e4810f1bba118201ac173000e3d7c0c080bb1bae2fc418f8846800f079c6eb8ad31bae0cac00381cd0a1205448c48ecf1862308401a8c1f09da3bec58f4007800e375c12e8c30800f375c0f3832b065207342f780090a120ccc46b88610a4a138460f8ad31bae2c7c055800706610cce6eb81e70012073428485790b8d0cc65698c1f0156185a194c50906510cae6eb8bf0865313cc173425d8a1213c412e41d79faa180a064c4d909aa0b9a041c61903ad01d650582e680cb2c74032801707a600fc015807506b204cc1d6407587a602548d987a10192300c5fd80d906d20d2c5fc90ef1c0501961e983a11c1a3a9c1ad80952366032460083db0062078c3d08c0317a613fc032802316ce105c20693bf06aa0d2c06c8bfa80cb02a403280830de61de4109803f00ea01e41b18bf907420aa429a8333087241ec5fe40c987a61e841948c8b204a408420b90a71a9a0f6c5be8c751906032419580d918d60d5459993c518bd0cae6418c05074e0e8490d832b22e64afa194c3d3007e0ce41988c0501c6134c63a80c907de320c1a485d5007e0ca4199842507721e9c3868def16650ca6194928b08c10d262ea80a9007e1e8419a904d074210948b983b90f4e1e8c37e87e126a90ce63d08b7d190e18ac3938c7c86632b6463e862b190d0cb623c89c108ed0c962d88cf084f323cc5b8427789de07d212ec0090a49092e1d385271d3a2c9a11fcfdd069d05e627992631e2a1492082d3b7070103160678062802b03140048031002a1b4c2e283a715d620b461440f79ea20412062c00900622e6c07b80150d361b4428480c51b5e18fc0fe8d1481ef002400a869b0da200c45cd850902b6031643e90ae802b00240188009002a15d470d8593018a36cc7ff8c0f1cd237e41d490af0b820972062c3a7018a02940208b9a818b15d40048e1b1bb6142406280151bc20ea46058c2920da15740e483251f4d031600a8009049605e407b8b9b0a1203140ba8d03224237e40048f511852108c93740c5801215d470d824b02f203dc2c983a71e4e03148908f510de22fc2062c009074e031468a81251852)))) (q (q (q (ReplayFast.packedGroup 6 0xccc02242e98afa0f6c301833e8097253c0258cca85cf42bc8098c64857700246a942b190261b3a022c04517f506560ca82f682cf2bfc0558166852335e405786910bd109961c5826484e309c42e1821684e309c42c980090da648745a5892c84e3002414f40758cea01d2130c1290c8e10ea12dc52904c109261e98ee6835f08f40d7401f80b6007c1d8422b874e24da07ac5070661030e0618f3908c2187c355869b01e9030e11586a30d3610cc59d904d14d2030c230422b84423a5c7b38411082a07141d387230bfa17ec355865f1e721184212822b0a76032c781820113b908ae01889dd0a622c340658cb7194e009c6fe4221838a1a1210dc3a7231907967d68fe083bf366c53d41d98522147499582f90d1e11fa0d5d00b068106563d68f0c8317088c7c4822082a3054409b85050a060d020c3cc0503be2b8a0c2c39504360a7a0afc5f5091a1ccc34584b4828b34dc32a8c28825f1c8c1bd412b87160ed2089c51d0225047635f8e388163101c05841178d8e0652084cf4111fd03de31b842281eb159452e40018b4e0002058c18112b100e601880b11f8600f40f68fa91f861fb401c803f031600a40c184ef041e150447284610a8200c454b88ac81631ff4056c413244d01561ce8bfa806b3e9c0018b0880234c7446f400f8c1a0dda006c1e3038a457c0654003800600a4016801b0022003c00680f500aa03dc10b8213015a111401a84fb025604246668bf515a230046038e1106221db43b98771163a301452c8c03022e1b6c3da87e10b52198c8bc8ad50b46169c6ea85310a66189c5fc8377078a1ef43c98ecb1d5a4cf484a84651d6e2fda01ac02d000603dc07a80ad00aa384400d8011001a02c40e681e500123d849d980350532166c1318e7707b640b45fa8c99062100d607b801101ea02c40048f612766079402a80c9005a000c0568e110036003c3a891b500c606146668faf11760d4c232803481a30ec408e40b181ea032407b8217015a003c006829f0a5a0a6c9c882fd236a018c70d923b03b222ea056c0f501ee085c0018011001e04bc06480ad039a14b414d8e0527660a7c17e91b51c3648ec4e88bfe815b04bc07a80f7000600440a28009015a3d8403193b30ea202c414c8ab901a1051609780f500060a7c296923b23d22ffa056c12f01ea03dc02a801103ca00247b093b307b6145c001802d1c2200a400d8bff163a2fd4188876d0ee2301452c8ad117a6301c5f787e1231e175c0568c0126a6202435f861d0c520d42097c00300aa301c5ff862b180504260e68e85053e0a6c3ef82cd05fa09cc9d386b30e0a0894084412b81ea03dc0148751210202c208ed01317f502c610b802d016103de09780f480ab03d401687fd1316000c0078bff01ee180c09b8f99081e0154355811d220e46d4857859d2411047602a86a5042e00b407b8603081e003c1fb8e731959015607a8217042600b4001898b17fe03dc0958603081e00449ce801b023a0152095c603081e1a6417e83d707ee1f1c3038cac80ab04dc0a8860307b64d1430086b3056239942328054823b000c07a898b01ee04dc0a88bff023a441c485411d8052041e19e829e81ef085c10980f50052003c7ea85bd05a619d433c8063053e17ec2fe82490d3e2bdc19e834081eb03d4001868517e103d6014810703ea03dc00780f5019246d207ac30701ee085c1668a7d1a7a00a408381eb01ea084c0fb81b31c4606b4001892901a62fc2083c00318162fc207bc02901ee00cc07b802909de03d497440f7805207d4060cb3f11bd0156442803597ea0c3c3b68bef1e462ff2003c1811941000e02a80cb000e00d40018055156500d601a8029036a015414f8006806b01540038029005a003c02e84c5006a030447080f71f5e041c2968723072a0efa083c0070052420207bc055000e030455980028183032c02ac00700060a5c0af80c1063a001c01680c1098a0bec17e805d0006057c02a8011001e03dc4d689c5014a3ebc1398107030d03de003802d018203741008003098a0bf402e82970a5a0044007800d131613ec07b827326a208944ff8109837e195c1e640f78a5a20cc46f40c1800e000c14b8055005200b4008800f13f6018c060821704260b3407b85bf262e46d491d81090746325c08e919311bd042616680f71f960bec3698275044a1acc520810788ea0f3207bc6d30b92126c93640c1825e001a02ac02d000e1ff43e3404591d63d145624007800e00a40d58055060e001c0018029002200342968e0500662e6c9d98a1f008901560148055017e001c060914301ee20ba060c02d0052001c019836680ab015400380031ea203046e58217000600a4016800d020e0424031845f05a23c42083cb9b008a041a084c00307520472060c0071ea20154014802d0a5a450c2e38055000600b460a837306c901560148007035600ce27788c0800f00a40fa800903d614242bc802903ea000c0f581b3001e03248da80ca800700a4008800f001a0aec003800303d60c1c0fa85090012072c1158109066200d44704003805a1ff4003829925ce018c06083db0022398c166825b1eee12b415d8029005a006c10991070812115c1b286070e9e119410c863f039a00cc60c8c8b15c6314c6238b3318ea033400180ab00a900ce47d81cd0066079429f8145061e1db4095879f211a) (ReplayFast.packedGroup 6 0xe2c01b856b035a11846e281f7128a479418082cd01a501961d58133007e00c402c80b701720e2c0678285038a019409d844502d22a64090891f042d05a600c813b00ca04cc0d3413b80ca033c0e283ab057101960188019019e0eac05c80b7140236b45cb813b17fe01940e28202819f00641d5803f006202dc05c8037019e28046d68b9712b604ee202813a819f0064099803f0062016405b80b902d2069c4b88121019e286a0d3c35507b622ec2674169806e15ac0b483ab007e00c402b805917fe42bc94d81d105e242bc64b88c309b208240e5418f8bca288c4554019807e00c402b8059016e02e401b8018826f12bc15e40f196622ccc2d58b1c80330e8409983650032430c329846f160a13ec586403f8062015c02c80b7017200fc0c780f10c0604dc7cc81a7036206e41d0836500f20e6479e88e10f1906e60d881a710ba00fc078818f0062015c02c80b7017245a434c801987420d9403c90c30032280423441b181e2084a0d3c03f031e00dc1d3856b01ba00fc30180f1031e00c402b80590172069c9b58f7301d9069e05b80b9167a00dc2b581c5053200fc7cc80f10062015c02c82ed00de238402380192726280471840f1807e13d41ab80310266063c02b8059016e02e430181371f323f3c2ef83ab0742054c19a8b3d248211842f388e4807f069c07881b1050a2174018813d038a0a6473b82ed0cf219d401f805900ae084c2fd85fd164e0b4c3a78b6505823f541d58c97135d06c607885fd0bf602dc05c8fd5167a00c40db891d04420c6a0d3c0f10bf600c401b800d089503c6078867b05d903c61d08f7b006201647a48057016e02e41b28399123a084c45190c300322804078418f8f2213e48539025031e3e64461418f8062016402b80b91efe4dac853835521ea40946a690af0307453463c408185ba02020b8c937074e08ca0b2c37b0e4614b415d821682a301d40f5413f8d8a161c2db81651dd901d603a812f801a085a03ac12f09e2002414f82fd00ea0e1a057c0030ba102b605682bb02a2085a056c52d02a23de2051cf5102f9027e1698f6280f7184c146813e80bb018c8f18b6a801b15d4006404583e2063a006c07b21be01ec02e840b082202bc022880d001a02b405183d7053237b42088c651efe0aec27a901306b20c5c04f8f9303dd02be02e807b09ea2034051857d0056078c02281b107bd0206286808080f7003403d8045815a0114231846102e2203400683f300ba15f42b48cd7080a0d6418b89dd27362124057914d108243d4197839a82e303040068df5015a118423183f300ba0c5c1e990c90ad21ba2006c80d0019054e02b805907b202dc1ae936d14061d0a082c1c50531003609980ad01460fcc02e83591dca02fc0f19229038a003406c81051fd5003605f800d17f5041614c86ab050636b412b8594815b041405683ab034e3ce40e2813301464ae434d869d00ba13dc0b88059006e078c75392291752451c0a98ae90a2a15a41768e0b05b905c69238104815b0eac0518eef226a1a6491e898b072a0164056818325162ea48a3809526910416082805d0afa20340b88625226905c608280a309ea01742be880d1eee0d647bf84b30c4a130425f8603117e0a640b8817302ea1a6c34e83171c620a0c18281b90032493416e850d055a2fca082c05d06b63ddc34140a3853e15d4051805d06b63dda051c57500ba04143cb81e7039215d4406805d01460dbc15a810507e6335c2be86dd00f607ec63341058aea0724051880d0209079e406803103ce11142ba80a306de474c48381c9050a2414417837f11ee0fcc02e857d015e335c0fdd39b2271079e2ba80a3039204165fd80c1108d00fe01f833681470fcc1c581c90ffa15d41ac901311d6028c082883283930e9c01889168353025492e4179835238fa0a4c1ad07c504169d88104818315d4022c01f0ffa0d6440681c5220e0114018852d0666237a022c01f0ffa0d6440681c5220e01140bc8148808b011400f880d038a441c0608149a026242c63240c1803e1ff41ac880d038a0e1415f81c90721011600f87fd06b220340e2910701a205e40228297039203441c280c103f501160e28031008903061c880448053465c6d78f93040a37b200fc01f0aea00c429680c0803f34f42bd857d0aea09dc883801f03ce07b401e802902920d5c167826f07621a6417f8059016e2d9459e820c859f052413b8029003e34f42bd857d220e0e8412d9241253615820a4c2770052007c0f381ed1a7a15ec2be8575220e0d7c0a483472206096c106d241253618c463c4149835a4c6c9dc8c65192e12e2014c277003e079c0f6803d041a34f42bd857d0aea441c1ac835b1d4e00ac0a4931b2772016c8b491471dca1a6c34c847d0fee00a20f3c57504ee0de400f820d0af615d47b0827703ce205401b82bb0a2e441c12d833f08464a6c1dc8932803f15ec2ba910713620c04181817302ea1a7400f8f61066203d46a5864324060b9a00fc3030d321a6c1808171136234f42be857504ee441c00f835906b60f4c1b6847d1386404c014d14d1ae5007e4d88277220e007c2bd857d0aea15ac01e8fc31cda24a413e401f84ee0c0c34e869b060205d40b989b10af615a42ba910707160d5c00f864300524dec10782e9035a3e4c2898b37087e0b3c9088bb684ef09dc2ba86b0808b)) (q (ReplayFast.packedGroup 6 0xeac2808797017500b600c901b03ee0d541d5838b005a01dc04a8e070b72239a03bc01922b20d547788974805b0b041ad83a7005a16f403b809709e61494284809c80ef006c22283ab071617aa016c02d074e01dc6008095120e16ac2968c80812b025404bc01b075600643cb8938812b0ca404e407788ca006480d801b07560e9c3188315082201dc1ca86b080ef1194495888d090a224200dc077003601d40b1401b8036041403b401b818a025430180c5012e006c016835507420eac054865f027a29ec857913118b637543f286fb21322cb2062c077017700641ca81c5053d025e04a8077038a00647a483ea812b00641ad8077012e0254490928300320d5403b81c50756456423c8285135d025e03b8095038a0eac1eb4095838a006420583ea80ef0e841d58019074e01dc61480c5034a09bc05d869b215e4a6c04a809707822d8a062c35b042601dc614845503ee01dc1d083ab0192032c06240c987560e044d98019013202ec0c49159075642240fb807706aa22dc0fe877d134a3bc4161824713c103161d389b3126a279c4e68fd70a2101de03b801903ea006403b83a709e61ac203bc12507420d6c00c83a70d0a06941378e2322b245ac05d869b012a0a0419481f5223e2e32016c02d0d0a01dc062802d050a0e8400c83a7034a09bc711916b01761a6c04b80c908823054142866903e60492064c01922b20d541d0802d050a0e9c137869908fa479403b80c906b60eac857914d1b1901de0628077005a0a141d083ab00320e9c2308463080a157c8b5894504de1a6c773931b03e6036a064c35506b60eac00c80c9002a406a064c0c5005a0a141ad814500323dfc80d40c5805a006414284f3010f0e9c9744077805a0a141ad8019074e073403b8a39255101de016835b003201dc67b81e115e101de0ee81db160d00b61ad8019074e01dc0e6852d005901de0e288df07560064043834d00ee4a6c20583d6810f0d6c00c8395185d01de1d5879706b631f2037d1c511c1010604a8e0900dd00b60c38c86802b22ec2314005987a033c00a8005082600b41b440058192001403b80410cce35cc3178d2080833dfc02040059efe021c27b90e5068a0f6c1ac80c51a9235f45ae8d711ac6053c23384990f621ee485186fd000a3c1a062c08709ee0d6487283db068a03146a18d7316aa35b46b0814f08ce12643d887b70ef21fe483d84c92415031603b862f1849021e7bf868100ee09f403b8087069e07ac48440779efe003461a80d300ee1a045fd85cb018a35fc4128d80818b31a43158c6480ef3dfc04380c500ee10340068681022200241ca8c6517f60d249e78bd91896318c213886f035e27aa03bcf7f1ab609547bf8d5b005a3194006868104520d0c4ed844f07ba27a403b84c0818b03148f48c6481a70d0c12c40c5898e0a7a043c12f01f1010667f8d430c5e352200acc3d019e00547bf804101e64d6c0208ecf08263dfc01690e318da03145fd85cb03ea02fc14889071a4a059c41883e70c5a35ba020c02d21ce021c2098063217a280c46880bf00ca034c020408798ca111404380f99efe03ce194827c810f4d6c87381ad0652237c5fd8445010e131c1c74087888a42bc6f684b8802b033c61e8087002a18ac0644015802a31a2071d17317f5021e61e808701933dfc6364087987a033c043935b001a17bc00a802d01923194209806301e6051c5018c11130231a45ec8c6318d6139463384ff07ce198c38f8c5701c6119407c882717d903e606990c281c7445c84640d386fa0b4411f40c98ede3192043cc3d019e309400a862d18d1005676780d31dbe00544058aeb1055005606480d326b6202c00a8ecf010e1cc48f44087863a2fea00acecf005a0054043845318120bc48f640d39016096c0f580c99d9e31940698bfb26b60d2403a87a1072a002476784f30192230c8578087098e21ea069ce05005a13cc76780750f420614069800d1d460c9a069c07517f60a7c16682d705aa131c18e884b03ee381a067cc3d155e0aba05cc0671f0e1e9205bc0031b3d027601b8151056d00fe342817c803f023c11e8ed4803302dc018803f0032007c04e844506b646cc1ab929b0832108c0a98894813b0064109401f875625dc1d5801f01720274342817d160600c41d0838b009a3cfc37680f90552469c7749361168d02e61d5801f0d0a2c0c018805700b202e41c5813526d60aa407180f922de25da00fc3a1013a0eac1c580b906020b34067803f006e007c4ad846126c212e40d6856a819f0e9c4bc401f875625dc05c809d06020b341d083ab00320134389894726c2118400f8212813b0064032c00d0425006600c8031017202dc5008dad03fe01940e280ca8033019400c8355075604cc01f803100ae016405b80b9006e0e9c87a80cf01a604848f28d3d167a027420e89d9253618c46c54121819e00fc0698019016e02e40908fd5167a027420e86cf06350486069801900620eac05b80b9026e020c0ff838902420c6a09bc0cb00c904861d386d7251d034e0698065038a00c41d388290195034e42e81c5007e019409980b701a6441411880ca81a707141d583d70062033c00c835500b2015c87a83ab0305033e018805907420eac05b80b9026e033c0e291f90531033e00c813306aa45c445d831b0062015c02c936d017202dc1d081370756) (ReplayFast.packedGroup 6 0x3fc4b7884912f2255c048838d0b0a1b1430987c10f7a1d341bb83e5054a09a201fcf9d128d00d601f91b11dc607dc7d781ad1f1e22040208977128e255c44e8ebf1a7225ec01a874a80834b9c4bb403fa3623ebc0d68881095a24a425c40358eaa3d3200dc9e724a221aa002c015017e005400d8005187a00ac01a800d09ee438c1ac8b7507b62ca46338c57184a4f1c63190c90236319201ac01518d60054633801500360014067803701c6005459480a916ea203c37e87e70dea1b7c01b803509c637442ab4035802a31a200dc019155e006400a8bfb0062016401b8309007e006c00681c503c60d84958863d0195006e01b803f061215ac00d8513006a084c32d80bc806b005401a403f802a0c2457e8bfb01522ca46348c4b21e613f45f68709026645ca01ac13306cd006e00a8c6d18d218b46124019817e005601a803f0d561a6c02e81c5075600645ab83eb0082005422284610c4607ac4a2915904ce067c82040158032071401a86ab00ba1a6c01f8b5707d60eac00a817d006a1a6c01f808500320714355805d16ae0fac02080150a2e0eac1c583a7128a4f748ae808300da1baa00ac019038a00d4355805d0d3600fc5ab83eb003600541d58623128a10640bf40419a5e00fe01a81c500320cf402e81c50082006401a803f020e140444583a7120e0eac30183db0bde22bc00d860b002a0e2c0548f51039e01bc22291ed03860a82037cdc12122200c444854911f101060428019238a0bb410982d10e9e027201fc1c50756021400a84fb00ba00641c583a7053e07543b5401b80ba0714042801900de00d40e283ab0032006c02083eb007e3d44038842f021a032c8704071807e0eac0e2801b00320fac051403f803600640e283eb008200d41d581f300e2188c01f4071835a0eac1264041810a071401a851707560e2c1d38041128a4f74375915d0c4601b61768213058207dc0388a89019604fa020c01b003207141f58d2f039a00d404280150032171c21b8096803700d42f1805d1d9a00640e28035020e006c0fa8f50803700640e2805d0c06103c00a80a916d6032c6538b3915ce32d4659814b003500d6042801506ca01b40428019006a42248e281a8806b00d4020805d038a021400a83ab074e13ec176821302820b7495580d4808300d4036805d038a02141d58019074e13c4176821311c2010416e91a501aa01dc0f786d7012a38a203bc1c5053e021402e81c511c23d441158bf0806b017404384db0c0201dc06a8079010e136c036801900ba07141d583a7006a2c341ca820b24864aaa01ac07700f2021c00c81c507d600d404281c500ba2384145817117e100d6036801922d601740e280851fe60a0401a81bf04160aac0b8818e810f01b4042801922b201740e284df010e177c38c80d510220852043c06d010a137c00c915900ba071400a80871c6e035410a82dd0cb2481c01a8420810f006402e81c5010a018c176804711c20fac043409586ea2e22043c01922d6071400a827f010e25145b94087838a00541d3832112ce252c143832280ef0214109406d810a005495e821280bb0214043806d00ee071402e8019010e01d4083406d875601b4231805d010e071414f8299017606ec00a83a70472151406e406d8186071402e829900da021c09e83ab012a17f45ff859520d902560e2805d053e0a6435580bb03760254036808707560e9c7bd92a700862ffa061c1c500ba0a640368087075617ec2ef83e108c62ffa05dc05d038a0a7c0438075003207ba04ac05d038a0a7c14c8087027a006404a406d810e017409e81c500320a6414f806d012b46dc0d9916b1f4901b604381c500ba0a7c03a8085003201b419e80778682085a02ec0871faa01dc0e28f51017601742fe80950d561a8c34d8085002a0eac1b280a30c46187c5a98c95019502ee04a8077038a3d441d58fd5115e021c2f7808507160e9c05d8f670e46030c614893b043647a406284711969031636481d8812b025403b81c51ea23f5404380c5017606ac8058ca51e523ba2062c09500ee07147a88fd5010e021400c83a700ba17f40d5900b04963ca40628ee91201031648388fd1a1101760e283a700c6017412e8b6b0482243a04ac087012a0d0417640bb838a0eac1c58977074a097204bc3ab02f9025603b8087012a02ec2fe8096817707141154097874e01dc90b8077038a3d440428015075600641d380a3084a0d94285853a812b0e9c1d0892680ef021c1d3816500ed021e00c8087038a3d4414280bb22d6025c7ea8085002a1a0404a8e9708420b4c91b40bb810e07144a2409785da021c7ea8063050a0714042801500320b4c4a286cf22d63a5c91b8402810f0e8404381c5075600641c583a7012e02ec16083eb0a5a30b447a91770a0247a205dc0850d01025e04b809d810a00541b2409780320e541d580972186193c0be915908f60ef40bf4097810a441478180850d020b4c1608019072a3f5404381c507560e2c0be9361201e025c12e929b22ed025e00c83951faa071400a809501960c8a04ac01922d6021474b801506ca0e841d58fa7000603bc48888c91f1a3a0c0f94087875625da042c00d003202142778086810b021446f800d0a0102160068077803207d2016c6851851006e4da8084802b0eac00d835b06aa0054176889b074e00b40e6852d0036))) (q (q (ReplayFast.packedGroup 6 0x85c2618ed102e60a6494080d7008d00de812803706ca00f401b898b204a00546fa8e730272001c8fa889c807b00dc8128365002a00dc02187831f86084c3038465042e14a484b803d204a12b4715804d16462dbc6218c3f181a052c99a908c809b409471580150a52425c0568d91095a16ec3b687730f3e1ed402684970619013600391f4808700f401b82130eb6181a020c015009a18e4356883a807b005429484071b2a00dc25d80ad00c200f40f6812d0c9e19fc06b8ebf0b3500f600a8529080e365425e80b102ba10bc01b84bb10ba41d418381390c060054030864f0cfe035c9408945065500de00a80ad001a0c1c2b584bb00c20e7486f85750ace00dc107915b169d00de2ba800d152647844a2802f800e2fc2012c00912f1001601f83a9000a00860048c0a800b008401289fb1366001c00288590326002447b8053005d00d60038ae6804b25dc0048025000a207c0cd80070b3e00ba012c025032200240038005002200be8bd87c31b720792012c00510910086012802112ed0096003802f10c611144038025001215d401a8fd5006e164c882914b01ae454c9bf4037888a1b2c01f8e190d66193c2248ded073e077a01ac007005e218c2568e1c805f0bbc0048f50804b0014364897b095a0bbc0048007007e3d44403886309061114857929b073e3e544e58869065a34a2009c5751bbd00262ba802500821ad400982ef0d0a0e9c003884903320be43b1874d0012022c0b580911bb63cb40d6826b005e266a004c0130aea009402086b505de1a14003819905f21d9c38180090b960e2c05a804d23990096132803f0752004c7bc82c122da004c17783a70d0a3de41608b770ebe391c3b387030aea001c4358935011e1ebc109804d03ee08740da4021875200fa009c03712ca00240fc83a90a7a0f6c4fd80090da615d4336858f0b22401c965849b039a1684003803d002600d402b81e326361fd493b80431f4e0194013802508c246bc8a6802080cb3b9c5ff405793f60e9c0048575200e001c0da8529270e015c1b6913317fe00ec1244057801215d433681f9036a4b6c0e685a11806009c5fa830b0e42323a009c009002500f6004803d00270a5c009403d93f600240fc838b12ee25ec25c889d092204c400481cd0aea16840038cf319e2326c27f851e806f00242ba80071faa07e496590071a3a163c1d4803d0232018c18f81c08027004c0fa4019802a006200dc57525c60ce200ac083001a00541b3801b0106003400a83628037020c032854b00f2021401b8083002a48f4018806500f2152c0f182ed038a48a402b81fd0036020c006803100ca152c03c80570fd6078c0e280151e6a1aac944405780ee00c4041806503c600340e2820b00ae020201bc0770062020c03281e3001a0bb40e28015006e0e5c1054057a20a3e8201bc08305da00c402b800d1516001401b8325002a0b4c16890030d421ecc8a6408580ee00c40418007006e003446381e3039a00146018bd3180e301427f905b0109021e601862d180d02162d493531801020e0038bf100ee001c6038007006e18b46014077800a020c06c807725f21a14003807717e1020e03b800717e2005404d90ff0d0901de0028015001a00c40f18213228e48a479a80771efe029c85387b301b20d8c1dd8faf0a96355c0708dac80ef003400a836680df0a244a1403d8aea1f6a012ccd119921c84675401380260e9c030800903da00f42ba9007259607e4037849b22421aa4369866d02e6378421e92db15e62ffc6f48e271465004e1d38061001207e401283af002500961d38061001205bc00481cd0b421a14003802480df0ea403740358aea010401a4071a3d211aa037c3a7076e07e2036c063008b180c022405d8c8e3ac202cc5830e6d01060048ec0805f15d41cf8206804b2ce46538025005d00866788ccb15da00846698721199500fe0038bfa805f32a465a8721194d006e006801500361d3c1b1401b800a00541558299050639dc049869b14e204aa005c0fb01fa002a003c007002a006c0e6823a8037001c00d802f0266085a017c007038a00ba00dc007002a006c0658041007e217405f402f8196026477191b3005d010604c80151f5e2ea4017403f800e006c06582c111be259404189470e9206b4113402f81b2001200dc1c5000f001c00d803f0469001e00d803f0082018436989fb1e9e48ec02c800d0936386c13882d705f6237c109829b005e02941129305192e48ac5d784610e7e001a017c5931f66376c52080af1d4a0ca413a87d9005e28447324059803600fc0308c0b10922b4c0558b1e8083006c01f86f08037417c00d88df12f2090c424403f8aea006c0658593135600242b985cb0706401c2e4838b007e3e6c79681b3037a3d94142822d016e07dc0fe8781045e1df201fc01b0196164c00485730706401c96585cb07162514065829902fa010401f897680833c9c0fe817b0302056c2c4403f975645b44b2403580124b2c21e401b80361b4c004902f0d5200348908173006a00342b1856f1fe61d5c61940358036002435486d305660e2c006830723fa12e200dc01b007e010401a401b807e3e7414b8307003501065408f4f003500d601f8977007e00d44b7884912f2255c020894701223afc0c985850d7e22744bd81290c8e0fc201fc03523623d3c0cb803f05c6) (ReplayFast.packedGroup 6 0x91436382df07160034040829312f64a7c89a910f0ec61d7c3b089750ffe1f5432280170b4a16a41bb86110c4e25cc782845712e1005e222800d01124bec988845712e500561ed80630cbe0112006c00d0afa38f404e80a1002a181c1b24015a64600362be82db001a005403180a1000e012c4b8401581423afc006845f002a005c04e86cd003619d406b8f7b0532047c13a839d0115006e366867d0ca20b6c00a800d00c6005c039809d097a001c27d801a802f0054006809d0d9a3afc1ce829f0532005c25e845f0b36035c33e91050ca20f3c88e873f00be0184221920c802f005475f8299002e027c033401785b600341e8800724de0c7c5c84015801a0b6c0318ebf002e251401380a1002a0034366919b08be028c06b827a804f3afc00b800d0d9d005600a8017801a0b6c1954015802a1b340bc8944802b0034366801502e6043c18c4015802a09fc06b800d090241cc04e82db01423afc1ce855f08be00aa00ac623002a003422f910704bd005600a86850d9a05e200ac6cd02f206cc179400d9d7e00bc04e80171ffa0e740508ebf0bde0a6400680871fe2005420d83b3004d005600b800d0afa1b3475f80a1013a005414f8ffd000e01d42fe84bd03de006e14f82990cbe06cc13980710d5e006a043d31b010e115c0334087a25e021a00bc09d0d9a02841ce809b002e15f44b6409b81420294019809a814b02741ce80a10d9a0b6c2be8a2b12d9028e33e88d5080502760508ef281371b34240910508422b0407b40998b0e08f42488ef48043220401040978a2e47f202bc293089a040416c8ff721723baa018c03100ad016e46e805b0592221a002c00512f10206002808080bf001402f4065800a0192045c005171101e60028e8680b7001402d4077800a08da039c0052585015e0028994801b00fc0318417001a0d9c20b805721ce0a3c0398da900ea103c1ed80071802300c58e8bfd17ea2fbc73a80cd0eda428c3cf8bf92056109475d405780ea105c1ed803f00ae001441981ef120e0034078807700f22b8c6238c8703a62f8a03cc5ab188a2f841758ae080ef07bc6018ad117a62fd485a834a80e700fc02b800d082e0f6c1478007180a2fd4189876d0db62fdc4c58bff00ea103c5688c03117a2ff201fc00d042e05640ab8213005a075c075841700ea0a649c8836706ca01e45928072806b00142964009800a0022018c2450081008600280768027001402d808a8013248c9498040800b00240188021000a008401f80350da6004c1b5406b800e1792033c7f31bd900d6004829e804300840048011006900e60188aec8053161c04782e50336473c014894914f200e43de87c9009e01447238e61044614dc033800b00d602549bb400b87f20f947e6800b0e5902560478129024e062a049c6f7239e1a3c492408d892239643df87d50e2e1ef43a987c907261aec1708e4d054e04a40aa86470eb201f433785d7049e02141f2808d01710176163805c805b00b43a84087a6360a72038c1b305e900161c5800480730e4c22880b2806700cc016c02d003100ce006802e805b0034183402ba4de018c1588c2880530e4c74d92f2803300a427a800d003229f430185750c0234f4003807724323f8a014c0070aea01945fd857b005200e41ad802d001a006469e8c0109261084712802a805b15d42bd800d003234f40148a1f005a2fec1ab835b0072301c0198bf1180218b42498c030842274c1d640338aea003401940398aea003401c80338d6200cc80e402d8aea019200cc575000e00640328bfa803315d4003857d0dae01dc006802d0032167407a8b4f010e2fc2016c575000e15ec2b48077005a00a400680710d5648542ca92a703da024c50f810b04ae053478884608127003401685750af601c490a86a50afa1b5c21e40718aea001c1c5857d0dae15ec0168029088a01c42ba854f12d625142974071801a09b4230402d800e00a42ba852d088a003412985750a5a00345fd805b052a14e44bc4029800e0304014800d02ed00a62bd802d000e15a45b480c1012600344ad802902120252014c029106601c204ac00d03da06ec4d185df221900b6060800d0059024e00680f5018200b664b802c8033167405280188117236c476888713ee23a2042c2e5011e0f2a041c5810ab5009e4b987a912c900964478048800b168400280250535006e0138c0517ea2f9c6fe40198032006a040c01925bd004600c80108073006401c407780320342039c01900e5017e00c805e80cb00644944061803214a202dc01911d5015e00c8fa8809b0064822404980322112023c0191091010e00c884280830064437403d803220ba01dc019106d00de00c881a80572fbc58e8b6717ea1fbc6034015802a00ac02d803b00c201040f18037220e00f427c80a107bd00ae020802b0079010601b9107005f1a14017403d802a003401e825b042d00f600a806103d2003401b9107007a151c021804d09861a6c02081810f02085c0068299008e4a02020c01500c2078c14285ef046204bc024829909ae09e49408e77225a2074020404d801a005403081e9007a151c0f18285220e17bc0c48175034608c40978299008e39dc020c04117fe2d9c6008b1d029622ca021c01500c200dc01e86cd098605d400a806103c608c40068df506ca084c2a58598807b003488386ab0d3a)) (q (ReplayFast.packedGroup 6 0x161c0478009000212447aa80990dfe007c3de87c900fe01f472380950016088a004c0150025000600280130b0e000400389770d8a005c44380090e761fc411181490b6d0056002801712ee006416a821103ee398439d87c522f5004e00c8003000e004c4498d3d05aa4e6c01f85e4802700044bb84910006233c003805300710026002801712ee1f147aa889c8003000c4bb819b000a005c0008d3d22f61ef43df87530e2e002411e88930922004c48a82c70029004e00c80208013001400b897722f61ef4723800108aa34f4009849100620022010c2cd042d0026001891880030a5c4bb84550032000400982d5273600fc0354001800a25dc22a8491000208f40028977002e00a2000c0030012001400b89770002244a009c003000a005c4bb8893047a00a2001c0130042000c011897709222272011c02100460b5c4bd40238026008400c8003004a3d3c002801712ee08440fb802314fa215c0d6811323a2381c7ce89550922229a012c00912ee228424284911306205c4c440238032008410881f700063d3c002801712ee008c8a5822e804700640108211040207dc011802b0d021d1414d81bf0471008e01080031e9e25dc0028017045d000e7fc8d3d05aa000c34e8fb31b260582010c005002e2594122801d9c5e25da009c01912ee001400989651e620b0472c87c90ed20074010895112ca001408b82c48027008c7a78021003a009c01288ed11b625dc0028e590f7e1c5c0cd8013110e01fc75782c701ca0232013c97702260012011c01d12ee0014004811311c5008600e8977000a39643e48769004229f44b28f51252900864bb80051cb21f243b48285252a3b6c4b2401d803a00147ce8965048a008200ec0090032008c4a5801d12aa009c53e829b00570b5c72e81750c2a1a0432585fd036d009e0118977000a39643e48769003a25547ea8897003225941228f311e120b044a88942803b25dc0028e5900461f243b487bf0faa1c5c3de821903361b1400b929f12ca3d3c4a186470aa6009c44b801d02aa39343ac860f0c1a1cda013c0091296009669e8ff90d3a18247d980ed2735008e4bb80050432002400b80018002474200ec7530d8a055432382a71c9a0fb416387590aa61ae42eb80588003184c1718e590f7e1f543e087ff0e9a1c443de86c508aa0a341348ba70e3601ec8e485d7018e014428d90ed0e5a1cac38587d30e8e03a42fc82510002393200ac2a71d5e031c0aa80230119002600e8015000a005c4bb802712ca067425b87c90ed2002401d86eb252900260048019132600247ea802712ca25dc0158025008100ae004802b1faa00744bb8005002e009c4b2819d096e1f243b48245252a0a240108955111e01ba015c977004e259400e8005002e01dc7a88806804f00b4004c0091139000e0d082d502c2000c0a14015802a00764bb848d001225ec7ea889c802b001410c8009002e25dc00a8965019606744038efd008e12dc3de8e470f92161c2da86ff003e398400e8735054604540424015800a005c4bb844f09621f0c3f4811d0f7a391c0048019002a00dc443823d1cc207dc0188211050a0b0416b837111550056002801712ee113c25887c30fd204743de8e4700320b5401380151cc1009e0d0803d1a7a34ac0cb8285052e01048c58042802b07dc108400992ee06440028017091e12dc3e48769001200544b28f01058200ac0178027050a1f0c3f487bd1c8e006410881f70dd6161c8d18097043d00560158009005e009c1428977089e06440028017091e12dc3de8e47028e29f40198031002a248a018c587003e29e47c18222805700bc0138285005625dc0c88005002e123c25b87bf0faa01144b28a7d006101160158005005e009c0048021008625dc227801912623a4c03782c112a100260138285028e0024026803394fa00540204009805e009c142802b12ee06440028017091e12dc3df87d5028e09144b28a7d0062005400440319f3a3d3c4aa805d128500be0038027005e0a5401e402f92ee001400b848f0066113c018802f0a3617dc31940338a32160c85d403192ee06440028017091e12dc01382950f7e1f540a3805d00b6040c46d402f92ee001400b8027089e00bc03c8632805f123c2f8862d0b66020c85d4027805625dc2278191000a005c24784b70f861fa43e087ff004e00bc0188033008621b4253803c806700ac4a3800512ee113c0c88017005e024c013803110da01e2018c97b028e0052017c977089e0644002802f0062010416585ab02bd00c64bb8005002e00c2017c027000a005c4bb8a7d005e00c636291e701cd00be0158977000a1b1402182970022048a013c977089e06440028017091e12dc3e48769003225940178df724ae0dfc013402f800a005c4bb8df7121a00c2015c03300560a14017402b805625dc0c8918b12f500ae002802b12ee113c0c88017091e12dc3e087ff00320b5c53e828516321be2019c00512ee064400b848f096e1f043ff844f028e0f6c309826300c6049414d863b16d61474487402f800a005c2148976805725dc2278191000a005c24784b70f921da43e087ff003225941448df71d664d9c1bf885b004f009c1618048804f0b4c0b68210803706341304017808e019496e838b221e25d400b8f7712c9005e006897b0066001c1c58017113a065419d8362802f) (q (ReplayFast.packedGroup 3 0x1c35b804712de251c4ce889d12ae02442c282e3003500260048001001a0f6c03640098002000c97389648007011c001896f012200142c280070d8e091400b819905be0bbc34292951a521d942bb89bd01be1d8c3b3875f00a2013c28d85190aa21eac3ca8f0f00d2015c818877b0c82003c3e54007800200344bd4003808e0014122801700aa000602380030002032c4b28005002e0072000c00705ae00044bd4007800e00144bb8019042207dc730873b0f8a242c97940078002000c002801712ee006449182d7022645ec22a88cf0f8221b43ff8913163201ea000c00712ee066c0028017003230142a8801305ca) (ReplayFast.packedGroup 1 0x2800912e2011c0008079006a00440e388de8003000400189651cc6441c22b893d060e0a5c16692e7129a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30205 : (runProg 6 (evenMask 217) (s30205,get4 s30205 0) p30205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u86 := (R (R (R (R (R Z5330 u22 22) u26 26) u36 36) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s30205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1053 86),Z5846,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2155,(R (R (R (R Z7211 u18 18) u82 82) u88 88) u110 110),Z2155,Z2155⟩,(R (R Z3013 u90 90) u124 124)⟩,⟨⟨(R Z269 u38 38),Z4898,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1392,(R Z6383 u88 88),Z1392,Z1392⟩,⟨Z2349,(R (R (R Z7287 u18 18) u82 82) u110 110),Z2349,Z2349⟩,(R Z3228 u110 110)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5271 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1653 u88 88),Z6867,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z7637,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3395⟩,⟨⟨(R u79 Z751 79),(R (R Z5566 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2024,(R Z7054 u88 88),Z2024,Z2024⟩,⟨(R u63 Z2808 63),Z7832,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,(R Z6015 u110 110),Z1153,Z1153⟩,⟨(R Z2187 u110 110),(R (R Z7229 u18 18) u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5108 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,Z6607,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7496 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u12 Z590 12),(R (R Z5428 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R Z6906 u18 18) u70 70) u82 82),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2680,(R Z7669 u110 110),Z2680,Z2680⟩,Z3465⟩,⟨⟨(R u79 Z787 79),Z5627,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z2060 102),Z7117,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2859,Z3699⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4812,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R Z6095 u70 70),Z1200,Z1200⟩,⟨Z2240,(R (R Z7252 u18 18) u82 82),Z2240,Z2240⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5174,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1500,Z6703,Z1500,Z1500⟩,⟨(R Z2502 u110 110),(R (R Z7518 u88 88) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u79 Z659 79),Z5507,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z6955 u70 70) u88 88) u110 110),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2733 113),Z7712,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3551⟩,⟨⟨Z962,Z5740,Z962,Z962⟩,⟨Z2113,Z7157,Z2113,Z2113⟩,Z2896,Z3760⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4856,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6199 u18 18) u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7271 u18 18) u82 82),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3182⟩,⟨⟨Z455,(R (R Z5227 u26 26) u90 90),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6761 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z7551 u88 88),Z2541,Z2541⟩,Z3321⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5529 u26 26) u90 90),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z7029 u70 70),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2782 102),Z7798,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3615⟩,⟨⟨Z990,(R (R Z5779 u36 36) u100 100),Z990,Z990⟩,⟨Z2139,(R (R Z7185 u18 18) u82 82),Z2139,Z2139⟩,(R u113 Z2947 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,Z5859,Z1065,Z1065⟩,⟨Z2166,(R (R Z7215 u18 18) u82 82),Z2166,Z2166⟩,(R (R Z3017 u90 90) u124 124)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5062,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u60 Z1401 60),Z6461,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2355,(R (R Z7291 u18 18) u82 82),Z2355,Z2355⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5276 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R (R (R Z6884 u18 18) u70 70) u82 82),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z7641,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩,⟨⟨Z758,(R (R Z5571 u26 26) u90 90),Z758,Z758⟩,⟨Z2029,(R Z7086 u88 88),Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R Z7839 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,(R (R (R Z6035 u18 18) u70 70) u82 82),Z1171,Z1171⟩,⟨Z2212,(R (R Z7233 u18 18) u82 82),Z2212,Z2212⟩,(R u60 Z3074 60)⟩,⟨⟨Z353,(R (R Z5112 u26 26) u90 90),Z353,Z353⟩,⟨Z1471,Z6623,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7503 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z621 15),Z5458,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R (R (R Z6910 u18 18) u70 70) u82 82),Z1808,Z1808⟩,⟨(R Z2696 u100 100),Z7673,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3501⟩,⟨⟨(R u79 Z794 79),Z5694,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z2070 102),Z7127,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2871,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1205 u22 22),Z6135,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u60 Z2248 60),(R (R Z7256 u18 18) u82 82),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z415 1),Z5184,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R Z6726 u70 70),Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z7526 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z688,(R (R Z5513 u26 26) u90 90),Z688,Z688⟩,⟨(R u102 Z1900 102),(R Z6971 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z7717,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨(R Z967 u81 81),(R (R Z5762 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2121,(R Z7163 u110 110),Z2121,Z2121⟩,(R Z2907 u88 88),Z3764⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4863 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1364,(R (R Z6214 u18 18) u82 82),Z1364,Z1364⟩,⟨Z2302,(R (R Z7275 u18 18) u82 82),Z2302,Z2302⟩,Z3197⟩,⟨⟨(R Z484 u26 26),(R (R Z5231 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6795 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z7557 u88 88) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3326⟩,⟨⟨(R u15 Z731 15),(R (R Z5537 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R Z7040 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7814 u110 110),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3619⟩,⟨⟨Z1016,(R (R Z5785 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2143,(R (R Z7190 u18 18) u82 82),Z2143,Z2143⟩,(R u113 Z2956 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5955 u70 70),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2176,(R (R Z7220 u18 18) u82 82),Z2176,Z2176⟩,(R u63 (R u60 Z3024 60) 63)⟩,⟨⟨(R u15 Z309 15),Z5072,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u60 Z1412 60),Z6547,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨Z2364,(R Z7313 u88 88),Z2364,Z2364⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z562 u76 76),Z5309,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6894 u70 70),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2635 113),(R Z7648 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3434⟩,⟨⟨(R u15 Z762 15),(R (R Z5581 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,(R Z7090 u88 88),Z2040,Z2040⟩,⟨(R u127 Z2840 127),Z7846,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z4777,Z88,Z88⟩,⟨(R Z1180 u88 88),(R Z6063 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2219,(R (R Z7237 u18 18) u82 82),Z2219,Z2219⟩,(R u60 Z3091 60)⟩,⟨⟨Z372,(R (R Z5149 u36 36) u100 100),Z372,Z372⟩,⟨Z1482,(R Z6659 u110 110),Z1482,Z1482⟩,⟨Z2475,(R Z7507 u88 88),Z2475,Z2475⟩,(R u127 Z3261 127)⟩,⟨⟨Z643,(R (R Z5465 u36 36) u100 100),Z643,Z643⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R (R Z6914 u18 18) u70 70) u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2700,Z7680,Z2700,Z2700⟩,Z3517⟩,⟨⟨(R Z941 u17 17),(R (R Z5712 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2081 u100 100),Z7136,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2880,Z3742⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4822 u26 26) u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6151,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u12 Z2255 12),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z437 65),Z5211,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1534 86),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7534 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z693,(R (R Z5517 u26 26) u90 90),Z693,Z693⟩,⟨Z1911,(R Z6985 u70 70),Z1911,Z1911⟩,⟨Z2755,Z7749,Z2755,Z2755⟩,Z3579⟩,⟨⟨Z976,(R (R Z5767 u36 36) u100 100),Z976,Z976⟩,⟨(R Z2130 u97 97),(R Z7169 u110 110),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z2911 u88 88),Z3771⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R (R Z6223 u18 18) u82 82),Z1371,Z1371⟩,⟨Z2339,(R (R (R Z7279 u18 18) u82 82) u110 110),Z2339,Z2339⟩,Z3201⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5243,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1617,(R Z6804 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2569 113),(R (R Z7561 u88 88) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3359⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,(R (R Z7044 u18 18) u82 82),Z2002,Z2002⟩,⟨(R u102 Z2793 102),Z7822,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3635⟩,⟨⟨(R Z1020 u82 82),Z5822,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2147,(R (R (R Z7203 u18 18) u82 82) u88 88),Z2147,Z2147⟩,(R u60 Z2968 60),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3885,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1129,Z5991,Z1129,Z1129⟩,⟨(R Z2183 u110 110),(R (R Z7225 u18 18) u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5103 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6571,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2373 u38 38),(R Z7399 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u102 Z1757 102),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u60 Z2652 60),Z7662,(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),(R (R Z5598 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7107,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z7852,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4806,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R Z6079 u70 70),Z1190,Z1190⟩,⟨Z2230,(R (R (R Z7244 u18 18) u82 82) u110 110),Z2230,Z2230⟩,(R u60 Z3095 60)⟩,⟨⟨Z397,(R (R Z5154 u36 36) u100 100),Z397,Z397⟩,⟨Z1495,Z6679,Z1495,Z1495⟩,⟨Z2479,(R Z7511 u88 88),Z2479,Z2479⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5472 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1817 u97 97),(R (R Z6947 u70 70) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2719 49),Z7687,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3536⟩,⟨⟨Z951,Z5726,Z951,Z951⟩,⟨(R Z2107 u33 33),Z7143,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2885,Z3749⟩⟩,⟨⟨⟨Z179,(R (R Z4849 u36 36) u100 100),Z179,Z179⟩,⟨Z1280,(R (R (R Z6177 u18 18) u82 82) u88 88),Z1280,Z1280⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7266 u18 18) u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5222 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1542,(R (R Z6757 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z7546 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3317⟩,⟨⟨Z709,(R (R Z5524 u26 26) u90 90),Z709,Z709⟩,⟨(R u102 Z1956 102),(R Z7019 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7759 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3596⟩,⟨⟨Z980,(R (R Z5771 u36 36) u100 100),Z980,Z980⟩,⟨(R Z2135 u97 97),(R (R Z7181 u18 18) u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u49 Z2932 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4890,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z6363 u88 88),Z1382,Z1382⟩,⟨(R Z2343 u110 110),(R (R (R Z7283 u18 18) u82 82) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3216⟩,⟨⟨Z512,Z5264,Z512,Z512⟩,⟨Z1631,Z6836,Z1631,Z1631⟩,⟨(R u113 Z2575 113),(R Z7565 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3376⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2009,(R (R Z7048 u18 18) u82 82),Z2009,Z2009⟩,⟨(R u86 Z2797 86),(R Z7827 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3642⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z5827,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2151,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2151,Z2151⟩,(R Z2990 u26 26),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1057 86),Z5849,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2156,(R (R (R Z7212 u18 18) u82 82) u88 88),Z2156,Z2156⟩,(R (R Z3014 u90 90) u124 124)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4900,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R (R Z6387 u88 88) u110 110),Z1393,Z1393⟩,⟨Z2351,(R (R (R Z7288 u18 18) u82 82) u110 110),Z2351,Z2351⟩,(R Z3229 u110 110)⟩,⟨⟨(R u15 Z524 15),(R (R Z5272 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1654 u88 88),Z6868,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2621 113),Z7638,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3397⟩,⟨⟨(R u79 Z752 79),(R (R Z5567 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2025,(R Z7083 u88 88),Z2025,Z2025⟩,⟨(R u63 Z2811 63),(R Z7833 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,Z6019,Z1154,Z1154⟩,⟨(R Z2188 u110 110),(R (R Z7230 u18 18) u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5109 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1455,Z6611,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7499 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u12 Z591 12),(R (R Z5430 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R Z6907 u18 18) u70 70) u82 82),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2686,Z7670,Z2686,Z2686⟩,Z3467⟩,⟨⟨(R u79 Z788 79),(R (R Z5653 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2064,Z7118,Z2064,Z2064⟩,Z2860,Z3701⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4813 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R (R Z6103 u18 18) u82 82),Z1201,Z1201⟩,⟨Z2241,(R (R (R Z7253 u18 18) u82 82) u110 110),Z2241,Z2241⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z404 u88 88),Z5177,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,(R (R (R Z6714 u18 18) u70 70) u82 82),Z1503,Z1503⟩,⟨(R Z2503 u110 110),(R Z7520 u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5509 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6957 u70 70) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),Z7713,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3553⟩,⟨⟨(R Z964 u81 81),Z5747,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2115,Z7158,Z2115,Z2115⟩,Z2897,Z3761⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4858,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1341,(R (R Z6203 u18 18) u82 82),Z1341,Z1341⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7272 u18 18) u82 82),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3194⟩,⟨⟨Z459,(R (R Z5228 u26 26) u90 90),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6762 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7552 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3323⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5531 u26 26) u90 90),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R Z7037 u18 18) u82 82),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u86 Z2783 86),Z7802,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3616⟩,⟨⟨Z1004,(R (R Z5780 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2140,(R (R Z7186 u18 18) u82 82),Z2140,Z2140⟩,(R u113 Z2952 113),Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3873,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1075 u81 81),Z5865,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2170,(R (R Z7216 u18 18) u82 82),Z2170,Z2170⟩,Z3018⟩,⟨⟨Z300,(R (R Z5063 u36 36) u100 100),Z300,Z300⟩,⟨(R u12 Z1402 12),Z6535,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2358,(R (R Z7292 u18 18) u82 82),Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z555 79),Z5288,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6887 u70 70) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z7642,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3418⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5577 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2030,(R Z7087 u88 88),Z2030,Z2030⟩,⟨(R u63 Z2826 63),(R Z7843 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4770 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1176 u88 88),(R Z6043 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,(R (R (R Z7234 u18 18) u82 82) u110 110),Z2214,Z2214⟩,(R u60 Z3085 60)⟩,⟨⟨Z365,(R (R Z5114 u26 26) u90 90),Z365,Z365⟩,⟨Z1478,Z6631,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7504 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),Z5460,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R (R (R Z6911 u18 18) u70 70) u82 82),Z1809,Z1809⟩,⟨(R (R Z2697 u100 100) u124 124),Z7677,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3503⟩,⟨⟨(R Z810 u76 76),(R (R Z5709 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z2071 102),Z7131,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2872,Z3719⟩⟩,⟨⟨⟨Z139,(R (R Z4818 u26 26) u90 90),Z139,Z139⟩,⟨(R Z1208 u22 22),Z6139,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u12 Z2249 12),(R (R Z7258 u18 18) u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z423 1),Z5186,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z6727 u70 70) u110 110),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z7527 u88 88) u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z689,(R (R Z5514 u26 26) u90 90),Z689,Z689⟩,⟨(R u102 Z1901 102),(R Z6975 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z7724,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3574⟩,⟨⟨(R Z969 u81 81),(R (R Z5763 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,Z7164,Z2122,Z2122⟩,(R Z2908 u88 88),Z3765⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4864 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1366,(R (R Z6215 u18 18) u82 82),Z1366,Z1366⟩,⟨Z2318,(R (R Z7276 u18 18) u82 82),Z2318,Z2318⟩,Z3198⟩,⟨⟨Z492,(R (R Z5232 u26 26) u90 90),Z492,Z492⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6801 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z7558 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3328⟩,⟨⟨(R u15 Z735 15),(R (R Z5538 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1978,(R (R Z7041 u18 18) u82 82),Z1978,Z1978⟩,⟨Z2790,Z7817,Z2790,Z2790⟩,Z3620⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5787 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2144,(R (R Z7194 u18 18) u82 82),Z2144,Z2144⟩,(R u113 Z2958 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),Z5959,(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨Z2177,(R (R Z7221 u18 18) u82 82),Z2177,Z2177⟩,(R u63 (R u60 Z3025 60) 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5088 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z6551,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨Z2367,(R Z7315 u88 88),Z2367,Z2367⟩,(R u63 Z3244 63)⟩,⟨⟨(R u12 Z569 12),(R (R Z5418 u26 26) u90 90),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6895 u70 70),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2636 113),Z7651,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3437⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5583 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2050,(R (R Z7091 u88 88) u110 110),Z2050,Z2050⟩,⟨(R u127 Z2841 127),Z7847,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4781,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R Z6067 u70 70),Z1187,Z1187⟩,⟨Z2223,(R (R Z7238 u18 18) u82 82),Z2223,Z2223⟩,(R u60 Z3092 60)⟩,⟨⟨Z377,(R (R Z5151 u36 36) u100 100),Z377,Z377⟩,⟨Z1490,Z6663,Z1490,Z1490⟩,⟨Z2476,(R (R Z7508 u88 88) u110 110),Z2476,Z2476⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5466 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R (R Z6915 u18 18) u70 70) u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2705 49),Z7681,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3521⟩,⟨⟨Z948,(R (R Z5713 u36 36) u100 100),Z948,Z948⟩,⟨Z2083,Z7139,Z2083,Z2083⟩,Z2882,Z3745⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4823 u26 26) u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1273,(R Z6155 u110 110),Z1273,Z1273⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z7263 u18 18) u82 82),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5212 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1535 86),(R (R Z6752 u18 18) u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),(R (R Z7535 u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z694,(R (R Z5518 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1923 u97 97),(R Z7008 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2764,Z7754,Z2764,Z2764⟩,Z3589⟩,⟨⟨Z977,(R (R Z5768 u36 36) u100 100),Z977,Z977⟩,⟨(R Z2131 u97 97),(R (R (R Z7174 u18 18) u82 82) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2912,Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R (R Z6227 u18 18) u82 82),Z1375,Z1375⟩,⟨Z2340,(R (R Z7280 u18 18) u82 82),Z2340,Z2340⟩,Z3208⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5247,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1627,Z6822,Z1627,Z1627⟩,⟨(R u113 Z2570 113),(R (R Z7562 u88 88) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3372⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2004,(R (R Z7045 u18 18) u82 82),Z2004,Z2004⟩,⟨(R u86 Z2794 86),(R Z7823 u110 110),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3637⟩,⟨⟨(R Z1021 u88 88),Z5823,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2148,(R (R (R Z7204 u18 18) u82 82) u88 88),Z2148,Z2148⟩,(R u60 Z2976 60),Z3832⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4754 u26 26) u90 90),Z35,Z35⟩,⟨Z1130,Z5999,Z1130,Z1130⟩,⟨(R Z2184 u110 110),(R (R Z7226 u18 18) u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5104 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6587 u110 110),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2401,(R (R Z7407 u88 88) u110 110),Z2401,Z2401⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z581 12),(R (R Z5424 u26 26) u90 90),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R (R Z6902 u18 18) u70 70) u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u60 Z2658 60),(R Z7663 u110 110),(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3458⟩,⟨⟨(R u15 Z767 15),(R (R Z5609 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7108,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z2850 127),Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4807,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z6083 u70 70),Z1191,Z1191⟩,⟨Z2236,(R (R Z7248 u18 18) u82 82),Z2236,Z2236⟩,(R u60 Z3096 60)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5156 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1496,Z6683,Z1496,Z1496⟩,⟨Z2497,(R Z7514 u88 88),Z2497,Z2497⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z656 79),Z5491,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R (R Z6948 u70 70) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z7692,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3542⟩,⟨⟨Z952,Z5727,Z952,Z952⟩,⟨(R Z2108 u33 33),Z7144,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2886,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4852,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z6179 u18 18) u82 82) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z7267 u18 18) u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5223 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1546 86),(R (R Z6758 u18 18) u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z7547 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3318⟩,⟨⟨(R Z718 u70 70),(R (R Z5526 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1962 102),(R Z7020 u70 70),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7760,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3603⟩,⟨⟨Z987,(R (R Z5773 u36 36) u100 100),Z987,Z987⟩,⟨Z2136,(R (R Z7182 u18 18) u82 82),Z2136,Z2136⟩,(R u113 Z2940 113),Z3799⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4891,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1388,(R Z6367 u88 88),Z1388,Z1388⟩,⟨(R Z2344 u110 110),(R (R Z7284 u18 18) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3221⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5265,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1644,Z6864,Z1644,Z1644⟩,⟨(R Z2593 u82 82),(R Z7566 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R (R (R Z7049 u18 18) u82 82) u110 110),Z2015,Z2015⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7828 u110 110),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3644⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5828,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2152,(R (R (R Z7208 u18 18) u82 82) u88 88),Z2152,Z2152⟩,Z2997,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1058 86),Z5853,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2164,(R (R (R Z7213 u18 18) u82 82) u88 88),Z2164,Z2164⟩,(R (R Z3015 u90 90) u124 124)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4902,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1394,(R Z6391 u88 88),Z1394,Z1394⟩,⟨Z2352,(R (R (R Z7289 u18 18) u82 82) u110 110),Z2352,Z2352⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5273 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1656 u88 88),(R Z6874 u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),(R Z7639 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3399⟩,⟨⟨(R u79 Z754 79),(R (R Z5568 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2027,(R Z7084 u88 88),Z2027,Z2027⟩,⟨(R u63 Z2814 63),Z7835,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z6023,Z1167,Z1167⟩,⟨Z2189,(R (R Z7231 u18 18) u82 82),Z2189,Z2189⟩,(R Z3068 u124 124)⟩,⟨⟨(R u79 Z346 79),(R (R Z5110 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1466,(R Z6615 u110 110),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7501 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R (R Z5454 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R (R Z6908 u18 18) u70 70) u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7671,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3498⟩,⟨⟨(R u79 Z792 79),(R (R Z5668 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2065,Z7121,Z2065,Z2065⟩,Z2865,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4814 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,Z6107,Z1202,Z1202⟩,⟨Z2242,(R (R Z7254 u18 18) u82 82),Z2242,Z2242⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5179,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1504,(R Z6719 u70 70),Z1504,Z1504⟩,⟨(R Z2504 u110 110),(R Z7521 u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨Z669,(R (R Z5510 u26 26) u90 90),Z669,Z669⟩,⟨(R Z1897 u33 33),(R (R Z6958 u70 70) u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2739 113),(R Z7714 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3555⟩,⟨⟨(R Z965 u81 81),Z5751,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2116,(R Z7159 u110 110),Z2116,Z2116⟩,Z2902,Z3762⟩⟩,⟨⟨⟨Z194,(R (R Z4860 u36 36) u100 100),Z194,Z194⟩,⟨Z1343,(R (R Z6207 u18 18) u82 82),Z1343,Z1343⟩,⟨Z2295,(R (R Z7273 u18 18) u82 82),Z2295,Z2295⟩,Z3195⟩,⟨⟨(R u12 Z460 12),(R (R Z5229 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6763 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7553 u88 88) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z7038 u18 18) u82 82),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u102 Z2787 102),(R Z7808 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3617⟩,⟨⟨Z1005,(R (R Z5782 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2141,(R (R Z7187 u18 18) u82 82),Z2141,Z2141⟩,(R u113 Z2953 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1111 86),Z5870,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2171,(R (R Z7217 u18 18) u82 82),Z2171,Z2171⟩,(R u63 (R u60 Z3019 60) 63)⟩,⟨⟨(R u15 Z305 15),Z5068,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6539,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨Z2360,(R Z7308 u88 88),Z2360,Z2360⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z556 79),Z5299,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6889 u70 70),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z7646,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3420⟩,⟨⟨(R u15 Z760 15),(R (R Z5578 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R Z7088 u88 88),Z2038,Z2038⟩,⟨(R u127 Z2834 127),(R Z7844 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),(R (R Z6047 u70 70) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R (R Z7235 u18 18) u82 82),Z2217,Z2217⟩,(R u60 Z3086 60)⟩,⟨⟨Z366,(R (R Z5138 u36 36) u100 100),Z366,Z366⟩,⟨Z1479,(R Z6639 u110 110),Z1479,Z1479⟩,⟨Z2454,(R Z7505 u88 88),Z2454,Z2454⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z630 15),Z5461,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1810,(R (R (R Z6912 u18 18) u70 70) u82 82),Z1810,Z1810⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7678 u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3505⟩,⟨⟨Z917,(R (R Z5710 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z2072 102),Z7132,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2875,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4819 u26 26) u90 90),Z141,Z141⟩,⟨Z1235,Z6143,Z1235,Z1235⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z7259 u18 18) u82 82),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z426 1),Z5189,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1528 86),(R (R Z6731 u18 18) u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2514 49),(R Z7530 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z690,(R (R Z5515 u26 26) u90 90),Z690,Z690⟩,⟨(R u102 Z1905 102),(R Z6977 u70 70),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z7726,Z2750,Z2750⟩,Z3575⟩,⟨⟨Z970,(R (R Z5764 u36 36) u100 100),Z970,Z970⟩,⟨Z2125,Z7165,Z2125,Z2125⟩,(R Z2909 u88 88),Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4865 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1369,(R (R Z6216 u18 18) u82 82),Z1369,Z1369⟩,⟨Z2319,(R (R Z7277 u18 18) u82 82),Z2319,Z2319⟩,Z3199⟩,⟨⟨Z503,(R (R Z5234 u26 26) u90 90),Z503,Z503⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6802 u88 88) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7559 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3352⟩,⟨⟨(R u15 Z737 15),(R (R Z5539 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1984,(R (R Z7042 u18 18) u82 82),Z1984,Z1984⟩,⟨(R u102 Z2791 102),Z7818,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3632⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5818,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2145,(R (R Z7195 u18 18) u82 82),Z2145,Z2145⟩,Z2961,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R Z5963 u18 18) u82 82),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2178,(R (R Z7222 u18 18) u82 82),Z2178,Z2178⟩,(R u63 Z3031 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5092 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u60 (R u12 Z1414 12) 60),(R Z6555 u110 110),(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,⟨(R Z2369 u38 38),(R Z7319 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u12 Z573 12),(R (R Z5419 u26 26) u90 90),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u102 Z1755 102),(R Z6899 u70 70),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2645,Z7652,Z2645,Z2645⟩,Z3449⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5585 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7093 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z7848,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4802,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1188,(R Z6071 u70 70),Z1188,Z1188⟩,⟨Z2224,(R (R Z7241 u18 18) u82 82),Z2224,Z2224⟩,(R u60 Z3093 60)⟩,⟨⟨Z378,(R (R Z5152 u36 36) u100 100),Z378,Z378⟩,⟨Z1491,Z6667,Z1491,Z1491⟩,⟨Z2477,(R Z7509 u88 88),Z2477,Z2477⟩,Z3264⟩,⟨⟨(R u79 Z646 79),(R (R Z5469 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z6916 u18 18) u70 70) u82 82),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),(R Z7684 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨Z949,(R (R Z5714 u36 36) u100 100),Z949,Z949⟩,⟨(R Z2104 u33 33),Z7140,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2883,Z3746⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4825 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1274,Z6159,Z1274,Z1274⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7264 u18 18) u82 82),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z441 65),Z5218,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1540 86),(R (R Z6753 u18 18) u82 82),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2526 113),(R Z7538 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z695,(R (R Z5520 u26 26) u90 90),Z695,Z695⟩,⟨(R u102 Z1951 102),(R Z7017 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2774 u38 38),(R Z7755 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3591⟩,⟨⟨Z978,(R (R Z5769 u36 36) u100 100),Z978,Z978⟩,⟨(R Z2133 u97 97),(R (R Z7176 u18 18) u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2920 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,(R (R Z6231 u18 18) u82 82),Z1376,Z1376⟩,⟨Z2341,(R (R Z7281 u18 18) u82 82),Z2341,Z2341⟩,Z3210⟩,⟨⟨(R Z510 u90 90),(R (R Z5248 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1629,Z6824,Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R (R Z7563 u88 88) u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3373⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2006,(R (R Z7046 u18 18) u82 82),Z2006,Z2006⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7824,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3639⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5824,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2149,(R (R (R Z7205 u18 18) u82 82) u88 88),Z2149,Z2149⟩,(R u60 Z2977 60),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1150,Z6003,Z1150,Z1150⟩,⟨(R Z2185 u110 110),(R (R Z7227 u18 18) u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z6595,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7489 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z587 12),(R (R Z5426 u26 26) u90 90),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1765,(R (R (R (R Z6903 u18 18) u70 70) u82 82) u88 88),Z1765,Z1765⟩,⟨(R u60 Z2665 60),Z7666,(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3460⟩,⟨⟨(R u15 Z768 15),(R (R Z5611 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z2058 102),Z7113,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z2852 127),Z3692⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4809,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R (R Z6087 u70 70) u110 110),Z1192,Z1192⟩,⟨Z2237,(R (R Z7250 u18 18) u82 82),Z2237,Z2237⟩,(R u60 Z3097 60)⟩,⟨⟨(R Z401 u70 70),Z5167,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1497,(R Z6691 u110 110),Z1497,Z1497⟩,⟨Z2498,(R Z7515 u88 88),Z2498,Z2498⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z657 79),Z5496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6949 u70 70) u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2731 113),Z7696,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3546⟩,⟨⟨Z960,Z5735,Z960,Z960⟩,⟨Z2110,Z7153,Z2110,Z2110⟩,Z2888,Z3758⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4853,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6186 u18 18) u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z7268 u18 18) u82 82) u110 110),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3175⟩,⟨⟨(R u65 Z450 65),(R (R Z5224 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1549 u90 90),(R (R Z6759 u18 18) u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z7548 u88 88) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3319⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5527 u26 26) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z7021 u70 70),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7762,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3613⟩,⟨⟨Z988,(R (R Z5774 u36 36) u100 100),Z988,Z988⟩,⟨Z2137,(R (R Z7183 u18 18) u82 82),Z2137,Z2137⟩,(R u113 Z2943 113),Z3810⟩⟩,⟨⟨⟨Z249,Z4894,Z249,Z249⟩,⟨Z1389,(R Z6371 u88 88),Z1389,Z1389⟩,⟨(R Z2345 u110 110),(R (R Z7285 u18 18) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5267,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1645,(R Z6865 u110 110),Z1645,Z1645⟩,⟨(R u49 Z2597 49),Z7635,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3380⟩,⟨⟨(R u79 Z749 79),(R (R Z5559 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R (R Z7051 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7829 u110 110),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3645⟩,⟨⟨(R u86 Z1051 86),Z5829,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2153,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2153,Z2153⟩,Z3008,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1059 86),Z5857,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2165,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2165,Z2165⟩,(R Z3016 u90 90)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5059 u26 26) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u12 Z1400 12),(R Z6395 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2354,(R (R Z7290 u18 18) u82 82),Z2354,Z2354⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5274 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),Z6881,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),Z7640,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3412⟩,⟨⟨(R u79 Z757 79),(R (R Z5569 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2028,(R Z7085 u88 88),Z2028,Z2028⟩,⟨(R u63 Z2815 63),Z7836,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,(R Z6031 u70 70),Z1168,Z1168⟩,⟨Z2191,(R (R Z7232 u18 18) u82 82),Z2191,Z2191⟩,(R u60 Z3073 60)⟩,⟨⟨Z349,(R (R Z5111 u26 26) u90 90),Z349,Z349⟩,⟨Z1470,Z6619,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7502 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z619 15),Z5457,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1791 u33 33),(R (R (R Z6909 u18 18) u70 70) u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2695 u124 124),Z7672,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3500⟩,⟨⟨(R u79 Z793 79),(R (R Z5669 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2066,Z7123,Z2066,Z2066⟩,Z2870,Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4815 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1203 u22 22),Z6131,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u60 Z2245 60),(R (R Z7255 u18 18) u82 82),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,(R Z6720 u70 70),Z1510,Z1510⟩,⟨Z2505,(R Z7525 u88 88),Z2505,Z2505⟩,(R u63 Z3273 63)⟩,⟨⟨Z671,(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),Z671,Z671⟩,⟨(R u102 Z1899 102),(R Z6970 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z7715,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3559⟩,⟨⟨(R Z966 u81 81),(R (R Z5761 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2119,Z7162,Z2119,Z2119⟩,Z2906,Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4861 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1363,(R (R Z6211 u18 18) u82 82),Z1363,Z1363⟩,⟨Z2300,(R (R (R Z7274 u18 18) u82 82) u110 110),Z2300,Z2300⟩,Z3196⟩,⟨⟨(R u12 Z472 12),(R (R Z5230 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6794 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7556 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩,⟨⟨(R u15 Z730 15),(R (R Z5535 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R (R Z7039 u18 18) u82 82) u88 88),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u86 Z2788 86),Z7810,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3618⟩,⟨⟨Z1006,(R (R Z5783 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2142,(R (R (R Z7188 u18 18) u82 82) u88 88),Z2142,Z2142⟩,(R u113 Z2955 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R Z5899 u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨Z2172,(R (R Z7219 u18 18) u82 82),Z2172,Z2172⟩,(R u63 (R u60 Z3023 60) 63)⟩,⟨⟨(R u15 Z308 15),Z5069,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u12 Z1411 12),Z6543,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2361,(R Z7311 u88 88),Z2361,Z2361⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z557 79),Z5307,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6893 u70 70),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z7647,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3432⟩,⟨⟨(R u15 Z761 15),(R (R Z5580 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,(R Z7089 u88 88),Z2039,Z2039⟩,⟨(R u127 Z2837 127),(R Z7845 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4774 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1179 u88 88),(R Z6059 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2218,(R (R Z7236 u18 18) u82 82),Z2218,Z2218⟩,(R u60 Z3087 60)⟩,⟨⟨Z369,Z5144,Z369,Z369⟩,⟨Z1480,Z6655,Z1480,Z1480⟩,⟨Z2465,(R Z7506 u88 88),Z2465,Z2465⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z634 15),Z5463,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1811,(R (R (R (R Z6913 u18 18) u70 70) u82 82) u110 110),Z1811,Z1811⟩,⟨(R (R Z2699 u100 100) u124 124),Z7679,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3506⟩,⟨⟨(R Z940 u17 17),(R (R Z5711 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2076,(R Z7133 u110 110),Z2076,Z2076⟩,Z2878,Z3739⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4820 u26 26) u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6147,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u60 Z2254 60),(R (R Z7260 u18 18) u82 82),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5208 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1530,(R (R Z6748 u18 18) u82 82),Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R Z7532 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z691,(R (R Z5516 u26 26) u90 90),Z691,Z691⟩,⟨(R u102 Z1906 102),(R (R Z6978 u70 70) u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,Z7731,Z2753,Z2753⟩,Z3578⟩,⟨⟨Z975,(R (R Z5765 u36 36) u100 100),Z975,Z975⟩,⟨Z2128,Z7166,Z2128,Z2128⟩,(R Z2910 u88 88),Z3769⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4867 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R (R (R Z6219 u18 18) u82 82) u110 110),Z1370,Z1370⟩,⟨Z2338,(R (R Z7278 u18 18) u82 82),Z2338,Z2338⟩,Z3200⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5237 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1606,(R Z6803 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R Z7560 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3357⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2001,(R (R Z7043 u18 18) u82 82),Z2001,Z2001⟩,⟨(R u86 Z2792 86),Z7820,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3633⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5819,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2146,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2146,Z2146⟩,Z2965,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R Z5975 u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨Z2182,(R (R (R Z7223 u18 18) u82 82) u110 110),Z2182,Z2182⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5102 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1425,Z6559,Z1425,Z1425⟩,⟨(R Z2370 u38 38),Z7335,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u12 Z578 12),(R (R Z5420 u26 26) u90 90),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u102 Z1756 102),(R Z6900 u70 70),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,Z7661,Z2647,Z2647⟩,Z3452⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5588 u36 36) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7094 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z7849 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4803 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1189,(R Z6075 u70 70),Z1189,Z1189⟩,⟨Z2229,(R (R Z7243 u18 18) u82 82),Z2229,Z2229⟩,(R u60 Z3094 60)⟩,⟨⟨Z386,(R (R Z5153 u36 36) u100 100),Z386,Z386⟩,⟨Z1494,(R Z6675 u110 110),Z1494,Z1494⟩,⟨Z2478,(R Z7510 u88 88),Z2478,Z2478⟩,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5470 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6931 u70 70),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),Z7685,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3525⟩,⟨⟨Z950,(R (R Z5716 u36 36) u100 100),Z950,Z950⟩,⟨(R Z2105 u33 33),(R Z7141 u110 110),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z2884,Z3747⟩⟩,⟨⟨⟨Z173,Z4827,Z173,Z173⟩,⟨Z1277,Z6163,Z1277,Z1277⟩,⟨Z2269,(R (R Z7265 u18 18) u82 82),Z2269,Z2269⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z446 65),Z5219,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1541 86),(R (R Z6754 u18 18) u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2527 113),(R Z7541 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R Z3316 u124 124)⟩,⟨⟨Z703,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),Z703,Z703⟩,⟨(R u102 Z1953 102),(R (R Z7018 u70 70) u110 110),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7758,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3595⟩,⟨⟨Z979,(R (R Z5770 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2134 u97 97),(R (R Z7178 u18 18) u82 82),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u49 Z2921 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4888,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z6311,Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R Z7282 u18 18) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3214⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5258 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1630,Z6832,Z1630,Z1630⟩,⟨(R u113 Z2573 113),(R Z7564 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3375⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2007,(R (R Z7047 u18 18) u82 82),Z2007,Z2007⟩,⟨(R u102 Z2796 102),Z7826,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3641⟩,⟨⟨Z1023,Z5825,Z1023,Z1023⟩,⟨Z2150,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2150,Z2150⟩,(R u60 Z2979 60),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4758 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1151,Z6011,Z1151,Z1151⟩,⟨Z2186,(R (R Z7228 u18 18) u82 82),Z2186,Z2186⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5107 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6603,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7494 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u12 Z588 12),(R (R Z5427 u26 26) u90 90),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z6905 u18 18) u70 70) u82 82),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2670 u36 36),Z7668,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3463⟩,⟨⟨(R u79 Z786 79),(R (R Z5613 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2059 102),(R Z7114 u110 110),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z2855,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R Z6091 u70 70),Z1199,Z1199⟩,⟨Z2238,(R (R Z7251 u18 18) u82 82),Z2238,Z2238⟩,Z3124⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5173,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1499,(R Z6695 u110 110),Z1499,Z1499⟩,⟨(R Z2501 u110 110),(R Z7516 u88 88),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u79 Z658 79),Z5503,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6954 u70 70) u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2732 113),Z7705,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3547⟩,⟨⟨Z961,Z5739,Z961,Z961⟩,⟨Z2112,(R Z7154 u110 110),Z2112,Z2112⟩,Z2891,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4855,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6195 u18 18) u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z7270 u18 18) u82 82),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3177⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7550 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3320⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5528 u26 26) u90 90),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R Z7027 u70 70) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2781,(R Z7765 u110 110),Z2781,Z2781⟩,Z3614⟩,⟨⟨Z989,(R (R Z5775 u36 36) u100 100),Z989,Z989⟩,⟨Z2138,(R (R (R Z7184 u18 18) u82 82) u110 110),Z2138,Z2138⟩,(R u113 Z2946 113),Z3811⟩⟩,⟨⟨⟨Z258,Z4897,Z258,Z258⟩,⟨Z1390,(R Z6379 u88 88),Z1390,Z1390⟩,⟨Z2347,(R (R Z7286 u18 18) u82 82),Z2347,Z2347⟩,(R Z3227 u110 110)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5269 u36 36) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1648,Z6866,Z1648,Z1648⟩,⟨(R u49 Z2598 49),Z7636,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3392⟩,⟨⟨(R u79 Z750 79),(R (R Z5562 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2022,(R (R Z7052 u18 18) u82 82),Z2022,Z2022⟩,⟨Z2806,Z7831,Z2806,Z2806⟩,Z3647⟩,⟨⟨(R u86 Z1052 86),Z5843,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2154,(R (R (R Z7210 u18 18) u82 82) u88 88),Z2154,Z2154⟩,(R Z3012 u124 124),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30205 ok30205)
