import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s9618 : Store4 := (node (node (node (node (node (lf 155655) (lf 51133398278219) (lf 103359462211620) (lf 155655)) (node (lf 14429905047) (lf 16443662515) (lf 14429905047) (lf 14429905047)) (node (lf 11142328850567594852366) (lf 3457393) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166964745) (lf 85766739329052) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 10000375941) (lf 1990887) (lf 127555966140476) (lf 10000375941)) (node (lf 1319063) (lf 2007229) (lf 1319063) (lf 1319063)) (node (lf 31339638464533) (lf 10939269136) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 116553870278708) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 13624500363) (lf 16443547845) (lf 15570108504) (lf 13624500363)) (node (lf 96218610196615) (lf 3277077) (lf 96218610196615) (lf 96218610196615)) (node (lf 67623924949035) (lf 102265520652346) (lf 67623924949035) (lf 67623924949035)) (node (lf 46734814781461) (lf 983112) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 14161191059) (lf 7315742763) (lf 14161191059) (lf 14161191059)) (node (lf 1400875) (lf 3195205) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 117660831383638) (lf 614467) (lf 614467)) (node (lf 1098999269653364932) (lf 655368) (lf 1098999269653364932) (lf 1098999269653364932)))) (node (node (node (lf 1138823) (lf 120410617757850) (lf 11140792358) (lf 1138823)) (node (lf 12349259924) (lf 66528305913909) (lf 12349259924) (lf 12349259924)) (node (lf 11745443982) (lf 3277173) (lf 11745443982) (lf 11745443982)) (node (lf 44535120437257) (lf 954855485616848936) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 2617319431) (lf 7852597349) (lf 13288210502) (lf 2617319431)) (node (lf 6509830161) (lf 16443482301) (lf 6509830161) (lf 6509830161)) (node (lf 64324987297813) (lf 819749701120606252) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 786484) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 95118293049477) (lf 15638257863) (lf 1098981670956695612) (lf 95118293049477)) (node (lf 8486285992611741450374) (lf 3195173) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738222026797) (lf 102265521045562) (lf 35738222026797) (lf 35738222026797)) (node (lf 64327403610181) (lf 117654187327560) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 1220629) (lf 1639371844329750572) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3342661) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 92363808899088) (lf 1728707) (lf 1728707)) (node (lf 14430126278) (lf 108857557303304) (lf 14430126278) (lf 14430126278)))) (node (node (node (lf 7158066364012550996100) (lf 12986944728738332016672) (lf 103366038880306) (lf 7158066364012550996100)) (node (lf 14698373275) (lf 16443662549) (lf 14698373275) (lf 14698373275)) (node (lf 1089971177395601554) (lf 3187075) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 57729796874249) (lf 95662343880750) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 11208417415) (lf 7315693605) (lf 14093533264) (lf 11208417415)) (node (lf 1368227) (lf 3285391) (lf 1368227) (lf 1368227)) (node (lf 100617260679318) (lf 11678277678) (lf 100617260679318) (lf 100617260679318)) (node (lf 8929188018558074372242) (lf 102259413745722) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 11745222795) (lf 108807751456828358694338600) (lf 11745222795) (lf 11745222795)) (node (lf 31338833174565) (lf 3359023) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738221977645) (lf 10939662400) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510330785989) (lf 917600) (lf 121510330785989) (lf 121510330785989))) (node (node (lf 14295408787) (lf 15906676909) (lf 14295408787) (lf 14295408787)) (node (lf 59926403915789) (lf 3318163) (lf 59926403915789) (lf 59926403915789)) (node (lf 125357547602052) (lf 524304) (lf 125357547602052) (lf 125357547602052)) (node (lf 53332287348821) (lf 9932767252) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 2483134469) (lf 1925349) (lf 12348751928) (lf 2483134469)) (node (lf 88521223348365) (lf 66528306077785) (lf 88521223348365) (lf 88521223348365)) (node (lf 64325524299827) (lf 3506559) (lf 64325524299827) (lf 64325524299827)) (node (lf 1053962173196812426) (lf 4832362548) (lf 1053962173196812426) (lf 1053962173196812426))) (node (node (lf 5033271307) (lf 15906709733) (lf 15838576720) (lf 5033271307)) (node (lf 88255274378863047984037892) (lf 3326217) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416639145) (lf 10939531316) (lf 12416639145) (lf 12416639145)) (node (lf 48933972369477) (lf 14227767368) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 3422724115) (lf 15638233256) (lf 3422724115) (lf 3422724115)) (node (lf 31338833158153) (lf 3506497) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702560) (lf 13087014984) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 134704470319253) (lf 294920) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 1237015) (lf 1657386792662138960) (lf 1237015) (lf 1237015)) (node (lf 129754989961386) (lf 3211625) (lf 129754989961386) (lf 129754989961386)) (node (lf 1035945575395639430) (lf 85768349843484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66526426882121) (lf 655396) (lf 66526426882121) (lf 66526426882121))))) (node (node (node (node (lf 1106053) (lf 121510733439179) (lf 134148203872292) (lf 1106053)) (node (lf 12416376981) (lf 16309182643) (lf 12416376981) (lf 12416376981)) (node (lf 11142328850567594819598) (lf 3482023) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259986953) (lf 85768349941788) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 13221601413) (lf 1990891) (lf 13153992772) (lf 13221601413)) (node (lf 1269911) (lf 1941725) (lf 1269911) (lf 1269911)) (node (lf 64325255864357) (lf 1335312) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 117653516124212) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1155085) (lf 7047274567) (lf 16375513176) (lf 1155085)) (node (lf 127005338443943) (lf 3326229) (lf 127005338443943) (lf 127005338443943)) (node (lf 103916399648939) (lf 107214866546746) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133264076869) (lf 963886874261880904) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 14161207443) (lf 15906726091) (lf 14161207443) (lf 14161207443)) (node (lf 32438747504683) (lf 3227973) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 10939662432) (lf 1614019) (lf 1614019)) (node (lf 1098999269653250196) (lf 720904) (lf 1098999269653250196) (lf 1098999269653250196)))) (node (node (node (lf 1204359) (lf 1810525) (lf 127554489745446) (lf 1204359)) (node (lf 12349341844) (lf 13724918087124272316500) (lf 12349341844) (lf 12349341844)) (node (lf 11745411214) (lf 3342709) (lf 11745411214) (lf 11745411214)) (node (lf 48933166948361) (lf 92363809095720) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 4764803079) (lf 7047258149) (lf 13288276038) (lf 4764803079)) (node (lf 6510092321) (lf 14093861976347205419070) (lf 6510092321) (lf 6510092321)) (node (lf 30239992635415) (lf 837764099630121004) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361361107) (lf 917556) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 774704907278172292) (lf 15638257831) (lf 891820484265033796) (lf 774704907278172292)) (node (lf 8486322021408760414342) (lf 3260709) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222026781) (lf 102265521111098) (lf 35738222026781) (lf 35738222026781)) (node (lf 48933972254741) (lf 117655797940296) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 10182836931262867980292) (lf 1639370194860933164) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 59926403964965) (lf 3162439) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940559313576148996) (lf 4832264208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 14430126230) (lf 5906235400) (lf 14430126230) (lf 14430126230)))) (node (node (node (lf 1409359877) (lf 876645) (lf 11946033202) (lf 1409359877)) (node (lf 1286173) (lf 134706416615636) (lf 1286173) (lf 1286173)) (node (lf 1089973376418857106) (lf 3219847) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 57730333745161) (lf 11677532206) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 13356032135) (lf 7852564549) (lf 720976) (lf 13356032135)) (node (lf 1400995) (lf 3178761) (lf 1400995) (lf 1400995)) (node (lf 1515577) (lf 102265520603188) (lf 1515577) (lf 1515577)) (node (lf 8929206032956583854226) (lf 102261024358458) (lf 8929206032956583854226) (lf 8929206032956583854226))) (node (node (lf 11745222791) (lf 15638249700) (lf 11745222791) (lf 11745222791)) (node (lf 22542605918217) (lf 3350935) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738221977629) (lf 116561319460936) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510330785941) (lf 12617244732) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 10537312389) (lf 130307833233580) (lf 10537312389) (lf 10537312389)) (node (lf 130304812884139) (lf 3490145) (lf 130304812884139) (lf 130304812884139)) (node (lf 1026937276495052932) (lf 589840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66526426882133) (lf 9932832788) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 2483200005) (lf 1990885) (lf 107764756545596) (lf 2483200005)) (node (lf 103914386137229) (lf 66528305946681) (lf 103914386137229) (lf 103914386137229)) (node (lf 64324987412517) (lf 94568939094032) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893189774) (lf 6442975284) (lf 13893189774) (lf 13893189774))) (node (node (lf 9597722763) (lf 16443580645) (lf 16375513168) (lf 9597722763)) (node (lf 88255274414891845003001860) (lf 3293453) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12416630952) (lf 10939662388) (lf 12416630952) (lf 12416630952)) (node (lf 64327403610195) (lf 14362001480) (lf 64327403610195) (lf 64327403610195))) (node (node (lf 5570207763) (lf 7449976939) (lf 5570207763) (lf 5570207763)) (node (lf 57727112224777) (lf 3522881) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047669792) (lf 13087211592) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 121510330671253) (lf 11140382728) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1237139) (lf 7852679251) (lf 1237139) (lf 1237139)) (node (lf 1062952877763674252) (lf 3244397) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535120453701) (lf 85769423585308) (lf 44535120453701) (lf 44535120453701)) (node (lf 66526963769429) (lf 720932) (lf 66526963769429) (lf 66526963769429))))) (node (node (node (node (lf 1138821) (lf 120960977617050) (lf 103365233573926) (lf 1138821)) (node (lf 12416458901) (lf 134156727763122) (lf 12416458901) (lf 12416458901)) (node (lf 96218744414351) (lf 3539313) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933703852101) (lf 85769423683612) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 13221666949) (lf 1990851) (lf 13154058308) (lf 13221666949)) (node (lf 87971266216078) (lf 1941693) (lf 87971266216078) (lf 87971266216078)) (node (lf 33538661720085) (lf 107213658587176) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843385361) (lf 6443040820) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 9887652997285959254020) (lf 7047274535) (lf 846774591849726002) (lf 9887652997285959254020)) (node (lf 127005875364007) (lf 3359007) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366643826858) (lf 12483584058) (lf 103366643826858) (lf 103366643826858)) (node (lf 64327672078421) (lf 116554675683400) (lf 64327672078421) (lf 64327672078421))) (node (node (lf 14161436819) (lf 15772246187) (lf 14161436819) (lf 14161436819)) (node (lf 96218878664843) (lf 3260741) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630403) (lf 13087211616) (lf 1630403) (lf 1630403)) (node (lf 1761367) (lf 15570108424) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1204363) (lf 14832853205) (lf 103365502009386) (lf 1204363)) (node (lf 10537361547) (lf 112434528969722038816768052) (lf 10537361547) (lf 10537361547)) (node (lf 32439284441139) (lf 3252619) (lf 32439284441139) (lf 32439284441139)) (node (lf 57729259970569) (lf 11274879016) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 4765048839) (lf 7852630117) (lf 13556645962) (lf 4765048839)) (node (lf 1319069) (lf 3187075) (lf 1319069) (lf 1319069)) (node (lf 65424633258023) (lf 94568939257900) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 983092) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 85771370446980) (lf 15503777959) (lf 107758045757508) (lf 85771370446980)) (node (lf 8486322024707295297670) (lf 3309861) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33539064504365) (lf 1597504) (lf 33539064504365) (lf 33539064504365)) (node (lf 64327403610133) (lf 8053850184) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 10182981059645083369476) (lf 1639371844329701420) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538124849165) (lf 3342663) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 426000) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14430027926) (lf 9395896332) (lf 14430027926) (lf 14430027926)))) (node (node (node (lf 2483101701) (lf 942183) (lf 11946098738) (lf 2483101701)) (node (lf 33537050976269) (lf 8121147479) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339638579237) (lf 3359103) (lf 31339638579237) (lf 31339638579237)) (node (lf 12175328519691862294538) (lf 102261024309300) (lf 12175328519691862294538) (lf 12175328519691862294538))) (node (node (lf 9740205152082650513412) (lf 7852564517) (lf 14764703824) (lf 9740205152082650513412)) (node (lf 1466531) (lf 3211529) (lf 1466531) (lf 1466531)) (node (lf 35737953558581) (lf 10939269172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 102262098100282) (lf 1744981) (lf 1744981))) (node (node (lf 13892968591) (lf 128108541542568) (lf 13892968591) (lf 13892968591)) (node (lf 57727112241189) (lf 3375425) (lf 57727112241189) (lf 57727112241189)) (node (lf 532543) (lf 117660831105096) (lf 532543) (lf 532543)) (node (lf 134704470319301) (lf 655423) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 14295408773) (lf 7584210991) (lf 14295408773) (lf 14295408773)) (node (lf 130304812884109) (lf 3514795) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821732469624815622) (lf 786448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287348809) (lf 11140382756) (lf 53332287348809) (lf 53332287348809)))) (node (node (node (lf 4630683653) (lf 1876163) (lf 12617121852) (lf 4630683653)) (node (lf 121506572181645) (lf 13872496543863466033208) (lf 121506572181645) (lf 121506572181645)) (node (lf 64324987412501) (lf 10939170832) (lf 64324987412501) (lf 64324987412501)) (node (lf 13893157006) (lf 7516717108) (lf 13893157006) (lf 13893157006))) (node (node (lf 10403029131) (lf 15638241477) (lf 14093582418) (lf 10403029131)) (node (lf 88255274414894044026257412) (lf 3490065) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1531963) (lf 107214598111286) (lf 1531963) (lf 1531963)) (node (lf 64327672045651) (lf 786504) (lf 64327672045651) (lf 64327672045651))) (node (node (lf 10134659219) (lf 8255283307) (lf 10134659219) (lf 10134659219)) (node (lf 128105521160359) (lf 3547567) (lf 128105521160359) (lf 128105521160359)) (node (lf 565315) (lf 1335392) (lf 565315) (lf 565315)) (node (lf 134705007206549) (lf 12616957960) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 1237127) (lf 7852679219) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 3285391) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 837755299040804892) (lf 40136939708425) (lf 40136939708425)) (node (lf 66526963769417) (lf 15570108452) (lf 66526963769417) (lf 66526963769417))))) (node (node (node (node (lf 1204357) (lf 120960977551514) (lf 11140726822) (lf 1204357)) (node (lf 10738647188) (lf 2007157) (lf 10738647188) (lf 10738647188)) (node (lf 11745444006) (lf 3195253) (lf 11745444006) (lf 11745444006)) (node (lf 57729796874309) (lf 783718698971414568) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 1105927) (lf 8929278100447367282850) (lf 127556503011396) (lf 1105927)) (node (lf 4362346513) (lf 16443613405) (lf 4362346513) (lf 4362346513)) (node (lf 64325524299813) (lf 94568939159596) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192721) (lf 7516782644) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 95118293049483) (lf 6912794663) (lf 1098976173398556722) (lf 95118293049483)) (node (lf 6715398561535624495238) (lf 3490079) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738222026805) (lf 102265520914490) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133264076821) (lf 116556286296136) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 7748434236364146507923) (lf 1941613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204361732267) (lf 3293509) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 837755296490422288) (lf 1663171) (lf 1663171)) (node (lf 48934106587207) (lf 107758045659144) (lf 48934106587207) (lf 48934106587207)))) (node (node (node (lf 1597587) (lf 794719) (lf 11409162282) (lf 1597587)) (node (lf 14698111123) (lf 13724904574675183108148) (lf 14698111123) (lf 14698111123)) (node (lf 837769598262853778) (lf 3539321) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933703852041) (lf 92366493515816) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 11208351879) (lf 7315693637) (lf 13556711498) (lf 11208351879)) (node (lf 303139) (lf 3219847) (lf 303139) (lf 303139)) (node (lf 101717107957927) (lf 94568939651116) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056162730178) (lf 117654187327540) (lf 8929206034056162730178) (lf 8929206034056162730178))) (node (node (lf 3154255887) (lf 1908841) (lf 108857557385286) (lf 3154255887)) (node (lf 1384489) (lf 3326245) (lf 1384489) (lf 1384489)) (node (lf 33539064504349) (lf 10939531328) (lf 33539064504349) (lf 33539064504349)) (node (lf 64327135043605) (lf 13825212494) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 10537312403) (lf 15906726061) (lf 10537312403) (lf 10537312403)) (node (lf 59927477723173) (lf 3162443) (lf 59927477723173) (lf 59927477723173)) (node (lf 11953940565910645915652) (lf 4832362512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 118211594469526) (lf 103364025614356) (lf 118211594469526) (lf 118211594469526)))) (node (node (node (lf 4630585349) (lf 1892581) (lf 12348686392) (lf 4630585349)) (node (lf 86322065875085) (lf 66528440393817) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661834789) (lf 3383707) (lf 33538661834789) (lf 33538661834789)) (node (lf 1053955576127045770) (lf 102262098051124) (lf 1053955576127045770) (lf 1053955576127045770))) (node (node (lf 1138699) (lf 6778560549) (lf 15570108496) (lf 1138699)) (node (lf 88253503491431971867082756) (lf 3293449) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66524816023605) (lf 13086818356) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133264076883) (lf 589888) (lf 51133264076883) (lf 51133264076883))) (node (node (lf 10035389081661512728588) (lf 15638249640) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 57727112241161) (lf 3473729) (lf 57727112241161) (lf 57727112241161)) (node (lf 516143) (lf 119859854393416) (lf 516143) (lf 516143)) (node (lf 117112149942421) (lf 778320) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 954848892909928580) (lf 1657386792662171728) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103365704237196) (lf 3539297) (lf 103365704237196) (lf 103365704237196)) (node (lf 1035941177349128326) (lf 917520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66526963769431) (lf 12616957988) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 4630814725) (lf 1925351) (lf 12617187388) (lf 4630814725)) (node (lf 86441664369572614215221262) (lf 2007277) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33538930286629) (lf 102265520603152) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 589876) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 11476770955) (lf 15906676933) (lf 14764703832) (lf 11476770955)) (node (lf 1368103) (lf 3522833) (lf 1368103) (lf 1368103)) (node (lf 32439015923739) (lf 100066497790006) (lf 32439015923739) (lf 32439015923739)) (node (lf 64327135158341) (lf 917576) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 12013707411) (lf 7315742795) (lf 12013707411) (lf 12013707411)) (node (lf 15570641062) (lf 3178821) (lf 15570641062) (lf 15570641062)) (node (lf 581699) (lf 117660831187030) (lf 581699) (lf 581699)) (node (lf 134704470204565) (lf 13153894408) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1761431) (lf 16443662547) (lf 1761431) (lf 1761431)) (node (lf 61026049810471) (lf 3375473) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 837755300114546716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1794139) (lf 97861903990820) (lf 1794139) (lf 1794139))))))
set_option maxRecDepth 524288 in
private def p9618 : Prog := (q (q (ReplayFast.packedGroup 6 0xc520c1c22b01b606941648182813302641798154837b083c0d083bc812302441044179846a06f409381ce82ef00940b9410b843e09ca020c04104c900ce019824d02ed0406053825702a9029611c8252801309bc00440998152069c080408d87c611040c6842480e705e4085405180e601bc02880a5011a0bba035c01b0176026403541fb84fe06ba0d1c017034507c600a82b0819309340644189857e06241e681f10795062615f81fb03110afe1e283c703ee0f0a147c3f9017a108a0e0c2bf02a902f605e8237003e0bd200ec05b0382007213ec27d051d0aae15583e506b20f62155c35b05560fd21adc0db01a6102a1acc0db01aa0f6a18cc0d307f506160c2817a831f0c640c2c359031e06141ef435987c2062c2114319863210ca0c8c43901d6103a0c4c1f30791061e0c383e1086e063421141878312061c0c883de83130f940c4842686330f8c0c4842481e30fe407883ec845f08dc117430f816603da168c153028e0d9a12bc2d104ad0b2e0558100801309c4113400380060022161c14f076107d62238117080505f620084450236112201ec03d073a0ed40a7838482f705ec0be83ea829707d40a582c303ee0d520fac1f506c90b0e0fe814a83eb0d840fa835a82970d7c0fc8358807b00f41bd814b072d00f60a9814706fd00ee01e803b01490a1603c8130840b06b414240a3814608120f4c16902ca07a20b7c01f02dd05f6227817d08990a2e00f80ba845f007c161411d83a60b2a064c0330191014e08e8052805f02c4017415d845e0572116c22d0515040e13a810285ff048418c41a38392068a158c22b061d015e053805682d708dc0b541a5802a0ac20bac1d902e905ae00f816a834708cc0c5816c82ff080c0cc417b82f606240bf844a82f70fa40bd83e6834306940d181a106ed06961ba81a507a10bde0a3814b06f10b3e17b82cf05fd01de02f8076862b026c0104211825e0842187c0db01750c3600f831485db026c22842b985720bb212cc02904b10ac611582b0850304bc14040bd846e02f20cac23f0329084e0b6821305c9098e09480ba82f300cc0bc410f828604bc087419784c6065a17dc0e906190996132819884870b2405c40cb825e032a0c1c2430306094217cc12f022102f600f80bc85a30b3c187404d800e003402641cf84f60a3a05bc2fb016d040e17c82d10205014e0e780528633006c06c8258862f00ac12c431585ea02ea161c0b9059a0b0c0b5431181720bec01a4309849a00cc0664305847a05c2004c00900990aee11e8194808b00e416682bb00890c0e13f830184760a4a165c09d08a1025e00d809701750a3614682c105950bf613e828c82eb09fc0ba42f984ea09da14ec2db01710a5605980b1020d02de00d80b684b300d417d80ba83df08dc0b64081810207ba12bc2950539015602a819c80eb02ac0ac4031814e00c418a82d502a901c612b821704b100460388075002107b604081ec8097015408540218042012a084c05502110bd616d816c85e310e407783f880ff01fc0f640e381c61032164c2af0591091e0278275048d015e027805685df01cc037801085bb01a4099808885b70b1c17442d38042013215fc2bf04ed05e61268178857f0b3c18242ab81ae0ff2136c09f0555091e02b8277057e0c1210ac0650506044a017c021005d05760ae826c82b708a410a410382ae040a057c0af048d02de05780b682ab05540ad40bb815e02ea05ec0af017905ae0ae816a82df05740b742cf85ba0b6a15fc2dd057d027e17a809e857b0bd415e42c785a60b3a15cc2d305710aee17882ba858b0c0c180424b862e092a160c2fd06110aae18c82aa813f0b1c04f424b858a027a0edc0af045a0b020cac02503b605ca0b0c1610329008e0b1802282eb05a4177415f82be05d20b8c16302e105ce0b18172842302d422941af82d206ba065c0b10195033605880cc821f02d40874111816a0442063c0b1018d05e60b28178822702d4089417782ca05da0cbc167032d06660b38198836705a40d941df804a077a02cc06100ed014e02c801c80a3014c028801082db05740b641b182d206c2080c20f042101b61258254803b057400e806d020205b20d8c28300ca06c2177c06103650b9e0b481b0856f0bc415b42d185de0b42081c04f02050b0e17882e682030ba416982c281430934188403184ea055c0278100805f011c018802f0021022e116801505f1022604480a101150ad615a82e085ff055417f4315862e0b42189c3f9080e034c1f040c981620322188c0b108a9066e02a819a861b08e4131827285e70b6417a82f285ff02ac0ad4171804a05c2123c22b017505d6123802d02e90bee16482b586260ad217cc0af0583049c07780bc8563036c05c426d82d609ac1718269861a0bea109c2b106120a3a04cc2cb05fa0b0204bc2cb05620b04036405d84da084c1344031812e026402380a500ba02c40268011012e02640184281816a0a0213cc2ab04f20c54177c31705fd0bae18882ee855b0ab417541df82c6077a157c2af05f1085612882150515077e12081df02e501f6122825080f701f403d801088ab00cc065415982aa0562229c05f02210a0602f8281022102e605780b8833f114c0cf83cf877a069c1b9419f8342067c1e7445387a20ddc0d183be806300c40524023804605ca228c02100ed) (ReplayFast.packedGroup 6 0x1e60eb817680eb0714071406780ce081c0fd4073802a034c0c980d4806704a4019407184620402037c283042101ae0c9800e801b035c03e4007812a0fb2001c25500060312002c00d03a205cc0028007024100ce00d812b012e00cc1664059862601d202ac02503ae0162026c06102390006000806a8097062c12b4045846a005409180d90175008604d80850106008200cc019008a012a005c21b042e002c17c404b803202e2024c0150621011e0858300808709040bb4041842e03fa01ec4230866072c1f8403b87f2107409283f080670adc0008034802300441fc403187e210ec1fc812908760f841fc8407046a0402001c003030a00c412480a48063061c001402f81ba01b2008c43b084602c4218400380060044038400980121072008c0cf01d2052403a40098876049c1fc4003800603840998009005e00c400882aa80630e2c1c7836900620e1a017c00901be004605f826706e60efc0a48103072500260048111002206d40048271000603cc074802f033e0a3c09d829f025e032a017c0b30336012c02080a900f100460a5800904e2000c07280b3020a04ec14f8079025e00440cb8041033a08140394011813e07b405040098006039405980df0182030c004802f0022078a017c0df020a00bc0cb8041033a01cc0d682a3014607aa017c0df0266066c019807f03120232001c0f70006052c07a80430092011c056807b00de00ba001c14b01ee00ec04880f504ce04cc001804d007a04e4066822105f2051402a83f9014e045c209403d8266032403f80c7053e04bc0a28055007902460848107012100f60a28119022600f2048c133033e01fc048403b81ee00ec07a841f01ea03a41fb842107ba106c1f780db039605b201dc2d3010a020c01d4107821200cc083407587f208bc211403d807a0dbc168836a807b04dc01e807507020b0c1cc414b8556037c1c6413587f210dc06d83e0812304d404840f7854a03da0a4c1a1079e0efa02ac055026e00f40d382d106e1023604683b7077e0ef403a8372814f0e441d3836b014e0e62065c11902f9029e05381488017002c065414984ea070208cc11903e902861db83b906e60f041dd80a1073d008601d8020822b0f841fc8437022a108a04ec09d05a5051e11e8176828708fc0b8414187f20f8406c8416827f08f4036412182fe088c10f41198232049c1ff40d581aa08ac121410d82420fc2073c3f1025210ea02ac3ab06da069c1d4404b8096015203cc0e700f1042e110810c818b085c0854079818a01e2050c1f301410146056805081d708c407540a9841a02a209ec01f03dd003610181d104320664006821b036504de09b813d0736053c1d9413d85ee054c1ca413787060bdc1be413587760f040fb83bc81a30fe420380d1082d04c6091825681230edc04883bc825b04bc184412182420fe2078c0f1087103b61fc83ed01da1072095c2350036098a089c3ad022607f40fc83ae8237050c10a406580ca0a0c17c4115831a036c12b407d845201f2089c3a503ee0e8a058c27b0161043610d825482030054069825880a708cc02940ff84420a4a07cc2b901f103f600a81ef056a03ee00a802901a600d2075c0eb039d03e60f3815e81c708d408d827c805700ac11b82db02dd02c611b801f037e084a055c4130876046c1fc408782460eb203dc07b010d02a614881ab03c1027e064819b006502660ec8302802709fc0ea82e6801f004c01a4009801e0022028c00f00a100460078010805f003c017407b801e01ea03cc00f044d01d6055809880af06f41eb404f83220fe2021c0b3009e03e413380f70646010c05480a7069d010e0588057080a02cc206812d07a6010c08a80fd01f603fc09f805702ae044c03c8351067e01d41b14079822a04041ae404f80ae04b404f80fb022a055c05a80b101660c6c197832d009e09d40538159081a10141e982d5027e092c089807902620ca204fc0fb00ae045405980e280af043408a809f021a02d40598145022a0c7c1a48333068e029c13a8151034e0cac02b8155026e0d2a04fc0b30292051c19c831d064e027c19d410d816a02cc0a2811506820c8419a8351029a0cb418780f90086099c086834e813f02ac18780f9008604aa03ac20f022a055c05a80b100ea0b64142809e81f702d405981450689015e16b82c505b20af408a80b304ee03ec02b412d816a1042095c267020103ee133804301f5045614a833082270504095812d04d90356122822b01aa0942088c2ab0719005e00b815c821b02a4080c1a7048d028614481370201024616782ca801f003c0f4814a8103036412b402b846e0a2a007c3fb07c6058c0b2817b0142033c2128017085600ac0b4843d046e043420c82ff07e604440408355001e110c09181bf04ad003e0b3842f02d210f4112800f066e045420a8113027a024410081a9087e07741a94111867a0d3409a8316821b0f8c0b1816502f602840b3842f02d210f419b821d0222105408b841f02720cf4086809104020aa421f4111844a003c088421d866e0894007844302361054088c1390221028610e832507f60c6406d840900da1102048c16702d20d0c048835680970284025416d846e05b20f1c29f0546078a0b6c01f053a05b212bc2370619093621d84330392108a10fc203036508261018174839f0984135403f807e)) (q (ReplayFast.packedGroup 5 0xc0058011016a10cc21b843b053200240128135045601dc01083e10326060c03980490852101c013805102590046219843708760a6404384168017077c004c003026a00141fc8423030e05b4074800905e2013c078803f08390026211800507f2000c0c3813d05c20abc17282c1026a10dc219829f08760a640ad400580060fe42198005084609340c381c3037210d42188037000a0934219842303860a9c21a400587c2000c21b83f90866036c004843b038a06ec21a8431000a10b40ca83f9000610dc115804d00aa0fb40788093003100260da8042800710cc0048431000606e40db80170845000e004843107f210cc0058417000610ec13d801480070fe400184350016105c0088433003e108c1f080398316020200fc003086a077411d81768023048c08f843b05521072005c003086a002c11d81dd0082094a005c01f031e108c00883e107f202ac07e840701ba002c036401f8006005e15d843480230f84001843507f210cc00880cf00960aec2114011800610d415d8003086a002400b818f0021005e0ee804680070fe41828423002e08ec00f818f0072095c05e82a1019e107400182f08073005c00f83f9060a108c1f0818f0542107408b84130502016200fc01707f20c14211841707c2063c040811f0105005600a83e0802f0c1421d842307f210cc1f081a305ca0b0400b80e30825005e1fc843b001210c4219830508460f840d182e5058205e420e82e304d2063c13d820b03c2093c1ea805f05da0a9421c80f1045a005c02e829704ba096c02b4015846a048c14d828d00890026004801f07f2026421d806107c2005421a843908660714211818f027a0ba417282e3058e0b0413481db00ea03ac20e84130236103a004c01f086a0fe421982390072026421d81c500f200bc1f084230626012c1528008807300e4030c1d7028d00e611c80390866007c21a84230386105c1fc829f0876063c0984039819e01b4068401f83a600e400f819500c2063c219843b082e0a6c12683c680c3065411c824d08460fe401783e1031e016607e8406803f00e421d81d300c20fe4219843900fe0aec211824d003e0f840c781a305d20b1c0ed841d05da0e8407880ab00de016203fc1d300fe051c211407f807210ec015c3f9082e048c21981c9028200aa01cc3f9054e077c211818f006f0824216843904be05d40ff816b05be0bac0b08037007202741f6406987f201a403f80e681070a8420e407f80d201f6150803a806b0924129402d803602dc01a400f805a060407c800e80f7017c08740338452036c019402188720fe407480ef01e2008420e40518106014202bc05704f1) (q (ReplayFast.packedGroup 4 0x34067800b086e001421d80090482000c1f8843307f2006c11583e1001e107401d80af059a0adc03580010046001a007c005054210ea006c0cf001610dc002843b0012000c1f881b503aa10c402d83f9045601f404b400b80060fc400582dd082d002e004800d027e0f84002843b0016000c1f883f900d2101c038829f08710036005843300060fc400483e1000a10ec1fc80690482033c06e8407005200b407d8071056610e415682fb006a10a40af800f03ca10c413f81d500260a9c0d881af011e018c033400b80120f84002843b0482002c2194009800600f4002843b001201f408a40098866000c1f0818f007a108c002843b07f203f42038009082e043401c4009847600ba002c00307e20fe40948235000a108c004800d031e0c4c029801d08260194218400d800a108c00183f107f204a421981cd00960f82004c0050056108a002c003011210cc00183f107f20f840028437047a0a1c00480310017060401a8428801310cc00183f107f2001421b80dd027d00160e681930065000e0048143000600141fc8437045610cc005843b0532003420980ab05fa0c2c16381f107c100361f08433000610dc005843b0532001421c8009002a075c218827b045a0c1c157830b058e0fe4008819301160694006841d009e01ec203401587f2) (ReplayFast.packedGroup 2 0x292001421d800300fa000c1f880050876002400081d50862016c0da800b086e0fe41158097001604d2000c0070016001421d800307e210cc09a8001086a071c03e8388800310cc005843707c2064c00183f1026a0fe411580050876002412082a90046107401d80ed07da00b404a8000800f))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9618 : (runProg 5 (evenMask 217) (s9618,get4 s9618 0) p9618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h24 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h126 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u104 := (R (R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112) u120 120)
  have good : Claims4 f s9618 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2300,(R (R Z7241 u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z557 79),(R u113 Z2947 113),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1153 u24 24),Z3829,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1827,(R (R Z5138 u96 96) u100 100),Z1827,Z1827⟩⟩,⟨⟨(R u65 Z66 65),(R u113 Z2531 113),(R (R Z7519 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z743 79),(R u128 (R u126 Z3216 126) 128),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1302,(R (R Z4006 u72 72) u96 96),Z1302,Z1302⟩,⟨Z2047,(R (R Z5544 u90 90) u100 100),Z2047,Z2047⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2575 113),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z949,Z3417,Z949,Z949⟩,⟨Z1465,(R Z4470 u96 96),Z1465,Z1465⟩,⟨Z2145,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z2145,Z2145⟩⟩,⟨⟨(R u65 Z441 65),(R u49 Z2707 49),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1023,Z3633,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4688 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2183 u108 108),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2347 u111 111) u125 125),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z2981,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z3847,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z1831,(R Z5228 u90 90),Z1831,Z1831⟩⟩,⟨⟨(R u1 Z91 1),(R u49 Z2543 49),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R u126 Z3222 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1308,Z4262,Z1308,Z1308⟩,⟨Z2084,(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),Z2084,Z2084⟩⟩,⟨⟨Z290,(R u113 Z2623 113),(R Z7717 u104 104),Z290⟩,⟨Z966,Z3489,Z966,Z966⟩,⟨Z1502,(R Z4502 u120 120),Z1502,Z1502⟩,⟨Z2150,(R (R Z5775 u100 100) u112 112),Z2150,Z2150⟩⟩,⟨⟨Z459,(R (R Z2777 u38 38) u62 62),Z459,Z459⟩,⟨Z1076,Z3641,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4774 u72 72) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z6851 u68 68) u108 108),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2479 u64 64),(R (R Z7490 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z660 79),(R u126 Z2997 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1285 u90 90),Z3866,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z1837,(R (R Z5421 u90 90) u100 100),Z1837,Z1837⟩⟩,⟨⟨(R u65 Z128 65),(R u49 Z2548 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z3324,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z4334 u38 38) u102 102),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2133,(R (R Z5653 u96 96) u100 100),Z2133,Z2133⟩⟩,⟨⟨(R u79 Z340 79),Z2671,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z972,Z3536,Z972,Z972⟩,⟨Z1511,(R (R Z4542 u96 96) u120 120),Z1511,Z1511⟩,⟨Z2167,(R (R (R (R Z5811 u38 38) u102 102) u112 112) u120 120),Z2167,Z2167⟩⟩,⟨⟨(R u76 Z489 76),(R u126 Z2797 126),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1095,Z3756,Z1095,Z1095⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2243,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2526 113),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z708,Z3085,Z708,Z708⟩,⟨Z1295,Z3885,Z1295,Z1295⟩,⟨(R Z1922 u102 102),(R (R (R Z5532 u90 90) u96 96) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),(R u113 Z2568 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z887,Z3359,Z887,Z887⟩,⟨(R u76 Z1428 76),(R (R Z4406 u90 90) u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2138,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2138,Z2138⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z2699 u100 100) u120 120) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z984,Z3618,Z984,Z984⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z4576 u100 100) u112 112),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2172,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z2172,Z2172⟩⟩,⟨⟨Z512,(R (R Z2884 u24 24) u64 64),Z512,Z512⟩,⟨(R (R Z1124 u82 82) u88 88),Z3794,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z1815 u100 100),(R (R Z5111 u90 90) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2250,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2250,Z2250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2326,(R (R Z7277 u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R u76 Z594 76),(R u113 Z2958 113),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1154 u24 24),Z3830,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1828,(R (R Z5144 u96 96) u112 112),Z1828,Z1828⟩⟩,⟨⟨(R u65 Z68 65),(R u113 Z2534 113),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R u79 Z747 79),(R u128 (R u126 Z3217 126) 128),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1303,(R (R (R Z4014 u38 38) u72 72) u102 102),Z1303,Z1303⟩,⟨Z2048,(R (R Z5545 u90 90) u100 100),Z2048,Z2048⟩⟩,⟨⟨Z247,(R u49 Z2597 49),(R (R (R Z7560 u24 24) u88 88) u108 108),Z247⟩,⟨Z950,Z3420,Z950,Z950⟩,⟨Z1478,(R Z4476 u100 100),Z1478,Z1478⟩,⟨Z2147,(R Z5768 u100 100),Z2147,Z2147⟩⟩,⟨⟨(R u65 Z447 65),(R u113 Z2732 113),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1025,Z3635,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4710 u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2188 u108 108),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2348,(R (R Z7317 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z2986 u62 62),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z3849,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1833,(R (R Z5258 u96 96) u100 100),Z1833,Z1833⟩⟩,⟨⟨(R u1 Z92 1),(R u49 Z2545 49),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),(R (R u63 Z3247 63) u64 64),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1355,Z4266,Z1355,Z1355⟩,⟨Z2115,(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),Z2115,Z2115⟩⟩,⟨⟨(R Z294 u72 72),(R u113 Z2624 113),(R Z7736 u108 108),(R Z294 u72 72)⟩,⟨Z967,Z3493,Z967,Z967⟩,⟨Z1503,(R Z4506 u124 124),Z1503,Z1503⟩,⟨Z2151,(R (R Z5777 u100 100) u124 124),Z2151,Z2151⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z2778 u38 38) u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1083,Z3642,Z1083,Z1083⟩,⟨(R Z1735 u38 38),(R (R (R Z4816 u72 72) u90 90) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z6864 u68 68) u104 104) u108 108),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2510 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z671,(R (R Z3015 u90 90) u124 124),Z671,Z671⟩,⟨(R Z1286 u90 90),Z3868,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z1838,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1838,Z1838⟩⟩,⟨⟨(R u65 Z130 65),(R u49 Z2549 49),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3351,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1394,(R Z4374 u90 90),Z1394,Z1394⟩,⟨Z2134,(R (R Z5659 u96 96) u112 112),Z2134,Z2134⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z2694 u100 100) u120 120) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z973,Z3613,Z973,Z973⟩,⟨Z1512,(R Z4564 u100 100),Z1512,Z1512⟩,⟨Z2169,(R (R Z6359 u24 24) u88 88),Z2169,Z2169⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z2802 u102 102) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1111,Z3762,Z1111,Z1111⟩,⟨(R Z1763 u102 102),(R (R (R (R Z4859 u38 38) u72 72) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2245,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2245,Z2245⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2527 113),(R (R Z7512 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z714,Z3087,Z714,Z714⟩,⟨Z1297,(R Z3986 u72 72),Z1297,Z1297⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z5538 u90 90) u96 96) u112 112),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2569 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z888,Z3378,Z888,Z888⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z4410 u90 90) u120 120),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2139,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2139,Z2139⟩⟩,⟨⟨(R u1 Z415 1),(R u49 Z2701 49),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z986,Z3619,Z986,Z986⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z4584 u100 100) u124 124),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2180,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2180,Z2180⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R u49 Z2920 49),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1127 u82 82),Z3813,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z1819,(R (R Z5112 u90 90) u120 120),Z1819,Z1819⟩,⟨Z2254,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z2254,Z2254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2344 u111 111) u125 125),(R (R Z7309 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u76 Z603 76),(R (R Z2961 u123 123) u125 125),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1167,Z3832,Z1167,Z1167⟩,⟨Z1829,(R (R Z5145 u96 96) u120 120),Z1829,Z1829⟩⟩,⟨⟨(R u65 Z70 65),(R u113 Z2537 113),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R u128 (R u126 Z3218 126) 128),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1305,(R Z4216 u100 100),Z1305,Z1305⟩,⟨Z2049,(R (R (R Z5547 u90 90) u100 100) u112 112),Z2049,Z2049⟩⟩,⟨⟨(R Z272 u38 38),(R u49 Z2598 49),(R Z7581 u104 104),(R Z272 u38 38)⟩,⟨Z961,Z3460,Z961,Z961⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z4478 u38 38) u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2148,(R (R Z5770 u100 100) u112 112),Z2148,Z2148⟩⟩,⟨⟨(R u65 Z452 65),(R u113 Z2745 113),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1052,Z3637,Z1052,Z1052⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4716 u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2189,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z2380 126),(R (R Z7400 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z646 79),Z2989,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1236,Z3854,Z1236,Z1236⟩,⟨Z1834,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1834,Z1834⟩⟩,⟨⟨(R u1 Z104 1),(R u49 Z2546 49),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z3318,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1356,(R Z4270 u96 96),Z1356,Z1356⟩,⟨Z2121,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2121,Z2121⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u113 Z2636 113),(R (R Z7749 u104 104) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z969,Z3495,Z969,Z969⟩,⟨Z1505,(R (R (R Z4520 u38 38) u96 96) u102 102),Z1505,Z1505⟩,⟨Z2152,(R (R (R Z5784 u100 100) u112 112) u124 124),Z2152,Z2152⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z2779 u38 38) u62 62),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1093,Z3651,Z1093,Z1093⟩,⟨Z1736,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),Z1736,Z1736⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u49 Z2515 49),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z688,(R u63 Z3024 63),Z688,Z688⟩,⟨Z1290,Z3880,Z1290,Z1290⟩,⟨(R Z1896 u38 38),(R (R Z5528 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩⟩,⟨⟨(R Z165 u12 12),(R u49 Z2550 49),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z165 u12 12)⟩,⟨(R u113 (R u65 Z857 65) 113),Z3352,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1395,(R (R Z4378 u90 90) u96 96),Z1395,Z1395⟩,⟨Z2136,(R (R Z5660 u96 96) u120 120),Z2136,Z2136⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2695 u120 120) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z974,Z3614,Z974,Z974⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4568 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2170,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2170,Z2170⟩⟩,⟨⟨(R u76 Z500 76),(R u63 Z2815 63),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1122,Z3763,Z1122,Z1122⟩,⟨Z1789,(R (R (R (R Z4872 u38 38) u72 72) u102 102) u112 112),Z1789,Z1789⟩,⟨Z2247,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2247,Z2247⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2528 113),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z715,(R Z3094 u64 64),Z715,Z715⟩,⟨Z1298,(R (R Z3994 u72 72) u90 90),Z1298,Z1298⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z5539 u90 90) u96 96) u120 120),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u113 Z2570 113),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z889,Z3397,Z889,Z889⟩,⟨Z1447,(R Z4432 u100 100),Z1447,Z1447⟩,⟨Z2142,(R (R (R (R Z5757 u38 38) u100 100) u102 102) u112 112),Z2142,Z2142⟩⟩,⟨⟨(R u65 Z434 65),(R u49 Z2705 49),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1005,Z3620,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2181,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2181,Z2181⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u49 Z2921 49),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1141,Z3823,Z1141,Z1141⟩,⟨Z1822,(R Z5134 u112 112),Z1822,Z1822⟩,⟨Z2259,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2259,Z2259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2345 u111 111) u125 125),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z2965,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z3843,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1830,(R Z5212 u100 100),Z1830,Z1830⟩⟩,⟨⟨Z88,(R u113 Z2540 113),(R (R Z7528 u24 24) u88 88),Z88⟩,⟨(R u15 Z766 15),(R u126 Z3220 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1306,(R Z4258 u90 90),Z1306,Z1306⟩,⟨Z2050,(R (R (R Z5548 u90 90) u100 100) u120 120),Z2050,Z2050⟩⟩,⟨⟨Z281,(R u49 Z2610 49),(R Z7617 u104 104),Z281⟩,⟨Z964,Z3465,Z964,Z964⟩,⟨Z1501,(R Z4498 u112 112),Z1501,Z1501⟩,⟨Z2149,(R (R Z5772 u100 100) u124 124),Z2149,Z2149⟩⟩,⟨⟨Z455,Z2753,Z455,Z455⟩,⟨Z1053,Z3639,Z1053,Z1053⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2191,(R (R Z6843 u68 68) u108 108),Z2191,Z2191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R u15 Z2411 15) 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z657 79),(R Z2990 u62 62),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1282 u90 90),Z3864,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z1836,(R (R Z5274 u100 100) u120 120),Z1836,Z1836⟩⟩,⟨⟨(R u65 Z126 65),(R u49 Z2547 49),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z3320,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1369,(R Z4302 u120 120),Z1369,Z1369⟩,⟨Z2130,(R (R Z5573 u90 90) u112 112),Z2130,Z2130⟩⟩,⟨⟨(R u15 Z308 15),Z2647,(R (R Z7777 u104 104) u108 108),(R u15 Z308 15)⟩,⟨Z970,Z3496,Z970,Z970⟩,⟨Z1506,(R (R Z4538 u96 96) u112 112),Z1506,Z1506⟩,⟨Z2156,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2156,Z2156⟩⟩,⟨⟨(R u76 Z486 76),(R u126 Z2788 126),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1094,Z3661,Z1094,Z1094⟩,⟨(R Z1737 u38 38),(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7084 u24 24) u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2525 113),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z702,Z3074,Z702,Z702⟩,⟨Z1293,Z3881,Z1293,Z1293⟩,⟨(R Z1920 u102 102),(R (R Z5529 u90 90) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩⟩,⟨⟨Z194,(R u49 Z2551 49),(R (R (R Z7549 u24 24) u88 88) u104 104),Z194⟩,⟨Z885,Z3357,Z885,Z885⟩,⟨Z1407,(R (R Z4384 u90 90) u100 100),Z1407,Z1407⟩,⟨Z2137,(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),Z2137,Z2137⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z980,Z3617,Z980,Z980⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4572 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2171,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2171,Z2171⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z2883 u24 24) u64 64),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1123 u82 82) u88 88),Z3764,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2248,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2248,Z2248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2530 113),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z741 15),(R u128 (R u126 Z3214 126) 128),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1299,(R Z4002 u72 72),Z1299,Z1299⟩,⟨Z2036,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z2036,Z2036⟩⟩,⟨⟨(R u65 Z226 65),(R u113 Z2573 113),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z917,Z3399,Z917,Z917⟩,⟨Z1464,(R Z4458 u120 120),Z1464,Z1464⟩,⟨Z2144,(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),Z2144,Z2144⟩⟩,⟨⟨(R u65 Z440 65),(R u49 Z2706 49),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z3632,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4680 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2182,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2182,Z2182⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u113 Z2946 113),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1142,Z3826,Z1142,Z1142⟩,⟨Z1825,(R Z5135 u120 120),Z1825,Z1825⟩,⟨Z2295,(R (R Z7220 u82 82) u104 104),Z2295,Z2295⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9618 ok9618)
