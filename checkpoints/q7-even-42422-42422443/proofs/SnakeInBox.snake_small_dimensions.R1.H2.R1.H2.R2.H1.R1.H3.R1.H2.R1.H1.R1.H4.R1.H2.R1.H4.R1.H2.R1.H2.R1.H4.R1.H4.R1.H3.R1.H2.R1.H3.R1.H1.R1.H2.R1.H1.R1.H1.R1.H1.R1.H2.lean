import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 7748461254658811691028) (lf 57349)) (node (lf 221207) (lf 1597512) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1135043453861691432) (lf 680003) (lf 680003)) (node (lf 942187) (lf 14966489108) (lf 942187) (lf 942187))) (node (node (lf 9740205152082650513412) (lf 3227955) (lf 1044942872669356068) (lf 9740205152082650513412)) (node (lf 31338833174565) (lf 136350381572168) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 1004421476508172344) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956877) (lf 3293529) (lf 6936804531906789441586) (lf 9731956877)) (node (lf 1482805) (lf 79170474868752) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 918834384642572342) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 6567707497755597504520) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139157) (lf 117660831105059) (lf 990895279363031100) (lf 14564139157)) (node (lf 1531963) (lf 12482723880) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 9298276019115222040654) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 882782497342259212) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 3178765) (lf 118757188632596) (lf 1335431)) (node (lf 1564815) (lf 16644595832) (lf 1564815) (lf 1564815)) (node (lf 1026932878448541828) (lf 12080283700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 122608700391460) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3178813) (lf 1044956066809085988) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 1135020368882270286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 136354072559706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15772246187) (lf 13154902084) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3490145) (lf 8117414170323392626744) (lf 10403094675)) (node (lf 4094074901) (lf 1116978477548240924) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 131948912115776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172049109044) (lf 1044909887320260616) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 8117513256112264724548) (lf 10537361547)) (node (lf 138001260044443) (lf 98960878764072) (lf 138001260044443) (lf 138001260044443)) (node (lf 51132995575837) (lf 860268901815189512) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615725) (lf 7453331359479384997900) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 972868784883023908) (lf 2483200005)) (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 12482838586) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 14966636582) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479126669) (lf 3293509) (lf 107763280150566) (lf 112710479126669)) (node (lf 11745452199) (lf 1008926174237950042) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 7527109350565335220276) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584210991) (lf 13556768842) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645553156100) (lf 3260781) (lf 127555697705016) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 1135043453861691456) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 100066497314856) (lf 990900776921169990) (lf 51131384569869)) (node (lf 68723570810909) (lf 4832362536) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 1004418174752014344) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007727) (lf 909804097791148044) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 891813885987192868) (lf 10134560903)) (node (lf 56628540153895) (lf 119857706909760) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918146) (lf 16912449600) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500755017) (lf 11946156082) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745222795) (lf 3408207) (lf 828755797172748330) (lf 11745222795)) (node (lf 32439284424723) (lf 79170474672144) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 918833285667848244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 1826924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 3424633) (lf 8560181066288524214332) (lf 12282159251)) (node (lf 31339772813353) (lf 1134992876326420508) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 1080987063388209224) (lf 138003542139091) (lf 138003542139091)) (node (lf 66527500640313) (lf 120955406614536) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638221) (lf 136350381572136) (lf 127558113624156) (lf 103914654638221)) (node (lf 532543) (lf 112155823800360) (lf 532543) (lf 532543)) (node (lf 12986944728738600517664) (lf 1004418175020449804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958079) (lf 945837291111481364) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 103364025614356) (lf 90119)) (node (lf 1319067) (lf 13691805772) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 11677466670) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1004421474092253204) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3359031) (lf 972886377069330468) (lf 1138699)) (node (lf 57728185999399) (lf 927853686511222860) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 138552290541646) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549880550) (lf 12616982588) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10805715085) (lf 3490139) (lf 8560118010396182773810) (lf 10805715085)) (node (lf 33538661834789) (lf 1116971880478834704) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 8855401025763917086774) (lf 48934106587207) (lf 48934106587207)) (node (lf 1126035163082014898) (lf 7453151213295266594824) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14564139145) (lf 107212047974416) (lf 891820485607211076) (lf 14564139145)) (node (lf 67623924949035) (lf 13825065000) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 1135024762163740756) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 76973061996556) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597579) (lf 3326221) (lf 7969939277134040809492) (lf 1597579)) (node (lf 2214830097) (lf 918841538044854318) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 136351522422836) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 778276) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3350935) (lf 93469628776486) (lf 42333143932939)) (node (lf 129205167022219) (lf 119859854393428) (lf 129205167022219) (lf 129205167022219)) (node (lf 120960037978252) (lf 138553498501216) (lf 120960037978252) (lf 120960037978252)) (node (lf 68726792478797) (lf 1004418178778546244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3195235) (lf 107764488110136) (lf 14161207443)) (node (lf 101716973740181) (lf 100066027552796) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1117004865827602496) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 107212853379100) (lf 972885278900027460) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 1080962874132037672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726917660) (lf 1004400582565707784) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389500989) (lf 8560136003903971360780) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 891806189405683748) (lf 10000343173)) (node (lf 1368227) (lf 102265520717882) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 123157785346106) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1004403883382341674) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 3260743) (lf 115459861659686) (lf 918813498284261508)) (node (lf 16040452263) (lf 1135026963804553306) (lf 16040452263) (lf 16040452263)) (node (lf 47834460741651) (lf 918833285130879028) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449731119) (lf 14966997074) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3375473) (lf 8560262128882793775160) (lf 10537312389)) (node (lf 135802102669491) (lf 810733699129049116) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 1117004865827602504) (lf 16711885015) (lf 16711885015)) (node (lf 9150697582724241866934) (lf 7969840191345168711688) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 10939334696) (lf 120959835799626) (lf 85837127663781805736280076)) (node (lf 11658900736126696718364) (lf 136347495432232) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1135028616763637916) (lf 860268902083624972) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105591) (lf 127552744914956) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 990893079265738788) (lf 13355835527)) (node (lf 88859811120685952419553314) (lf 112163272884296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 14362001480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 122607492759602) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892968591) (lf 3539279) (lf 107763548586026) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 9664266256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 9298077846437966217268) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194345) (lf 115461539594322) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429905047) (lf 3187075) (lf 909830486070214716) (lf 14429905047)) (node (lf 66524279136297) (lf 9298077833243826683932) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 1135043453861691464) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775325369) (lf 972852293551194120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572181645) (lf 12080930868) (lf 1044953868054364248) (lf 121506572181645)) (node (lf 1564859) (lf 1135019264605519912) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 122605478903828) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067569) (lf 91269397528596) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 14362632278) (lf 1826977) (lf 1826977)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 105014769303588) (lf 1990887) (lf 1990887))) (node (node (lf 5033517067) (lf 3522871) (lf 14093533220) (lf 5033517067)) (node (lf 57727112224777) (lf 981896882039767116) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 16107044948) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255283307) (lf 945860937725395004) (lf 8255283307) (lf 8255283307))) (node (node (lf 1543675923) (lf 3277149) (lf 111062620389426) (lf 1543675923)) (node (lf 3557187605) (lf 810733698323644444) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 918836583665827898) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599333) (lf 666607518889443336) (lf 8389599333) (lf 8389599333))) (node (node (lf 972878684649324680) (lf 963877532305375248) (lf 8117477227315245695044) (lf 972878684649324680)) (node (lf 103916399648923) (lf 15033172008) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1135030259721961556) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 97865930522636) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3457297) (lf 8560262109091584475156) (lf 1089541)) (node (lf 6509830161) (lf 1008913530592428078) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 12214403126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797112474236461066) (lf 3473729) (lf 101166210285606) (lf 9887797112474236461066)) (node (lf 1053944578863022218) (lf 136350381572180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322848423038629232654) (lf 810743594733699118) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429734148749317144652) (lf 107764958199876) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 882806689282687032) (lf 7748434236364146507923)) (node (lf 101167217918100) (lf 112160655638556) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332287348809) (lf 119852807913536) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 747672312182259720) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 1008913529384468508) (lf 111063962566726) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 918834384642424872) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 1004406080123928584) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 7969876222341210996748) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 882803388063301668) (lf 13221666949)) (node (lf 10773348927599102173218) (lf 107214866645050) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57729259970569) (lf 13690830912) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 11409285162) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3424585) (lf 11140956198) (lf 1171471)) (node (lf 1425552) (lf 1135030264486920288) (lf 1425552) (lf 1425552)) (node (lf 102158438020455122562727954) (lf 918833285130944564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 14764728412) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733704834072708) (lf 3506545) (lf 7453367414664683094076) (lf 810733704834072708)) (node (lf 135801968418983) (lf 837755296893321244) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 119852807913544) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147449) (lf 107761266884616) (lf 8121147449) (lf 8121147449))) (node (node (lf 103914386186389) (lf 113260637044776) (lf 990902975944425546) (lf 103914386186389)) (node (lf 139100905971869) (lf 5637734440) (lf 139100905971869) (lf 139100905971869)) (node (lf 778327) (lf 1004400582834143244) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 990868891083964428) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 12616957988) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 13086916680) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 16643981384) (lf 120410282221707) (lf 120410282221707)) (node (lf 108807751488355205487820872) (lf 1004410481391730744) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 18143082815497) (lf 3293523) (lf 111062083518506) (lf 18143082815497)) (node (lf 102816619585683) (lf 123154966773776) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 1135006070466052148) (lf 46734814781461) (lf 46734814781461)) (node (lf 974963) (lf 630578717038575624) (lf 974963) (lf 974963))) (node (node (lf 12416376969) (lf 3506557) (lf 127555966140476) (lf 12416376969)) (node (lf 66524816023593) (lf 1134992876326518812) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407790235) (lf 1008918473160163404) (lf 138003407790235) (lf 138003407790235)) (node (lf 136904835801273) (lf 666609713080860684) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 131948912214056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005191840) (lf 1004403881905946644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034785) (lf 6936777493816350752788) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 108861583835156) (lf 1335429)) (node (lf 1826971) (lf 15033983072) (lf 1826971) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 102266661453876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 122607894986788) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3359035) (lf 884772) (lf 13624254603)) (node (lf 32438747488267) (lf 113262784577614) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422740499) (lf 3375457) (lf 127555295051826) (lf 3422740499)) (node (lf 3825639461) (lf 918820090991149084) (lf 3825639461) (lf 3825639461)) (node (lf 119311441649815) (lf 112155286896704) (lf 119311441649815) (lf 119311441649815)) (node (lf 8120868917) (lf 846751500763168776) (lf 8120868917) (lf 8120868917))) (node (node (lf 3959660571) (lf 10940022812) (lf 120959433146436) (lf 3959660571)) (node (lf 138001394393243) (lf 95662343831592) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057741) (lf 9298276029010826690656) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 101164465455116) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 846767993437601828) (lf 4630585349)) (node (lf 15100813469) (lf 918841538581725238) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 123157516910646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241477) (lf 1004410480183771174) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3178821) (lf 103365233573926) (lf 112709673787531)) (node (lf 61026049810471) (lf 1008923977362178134) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 819754092523339828) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 14966898758) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 909828287046959160) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769429) (lf 1080987063388209216) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 6936804508817045258248) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521677) (lf 1335336) (lf 120959567364166) (lf 51129505521677)) (node (lf 68723570860061) (lf 102259413696552) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 909832137216704520) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606779068) (lf 7969885229540465754124) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 990889780730806308) (lf 4764803079)) (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123517960) (lf 14630469696) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15503777959) (lf 882810542271004722) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3260747) (lf 6936804527508742930474) (lf 9731956875)) (node (lf 16107552912) (lf 85771570872336) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970954113218) (lf 1008905279020531764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911023) (lf 15570108511) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 3309941) (lf 8560172059089269456956) (lf 1237139)) (node (lf 9076653869361651826838) (lf 918820090991411228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 138546787287112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034745) (lf 891787500258377736) (lf 8658034745) (lf 8658034745))) (node (node (lf 121508719730843) (lf 117660831105064) (lf 14093746258) (lf 121508719730843)) (node (lf 138551150198940) (lf 131948912115752) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 1004410478438940684) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 846758097832935444) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40134926016521) (lf 3506479) (lf 103361341259812) (lf 40134926016521)) (node (lf 1035927981531652258) (lf 119859854393416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 117661435084876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205487591464) (lf 12348809272) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1224996691971784716) (lf 3424599) (lf 120957688315946) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 7527082309176361648144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973385285) (lf 9298167918430513791028) (lf 5973385285) (lf 5973385285)) (node (lf 7986896947) (lf 7969624018563054534664) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416458901) (lf 3473791) (lf 8117540273311982485564) (lf 12416458901)) (node (lf 136901614297269) (lf 9150666010240467468316) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 8265123241897275113548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531562716496056) (lf 765688905285795852) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8117414157133615890572) (lf 1335360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1117010363385823272) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 891817739512496148) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 7969795161945964691476) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 8560117993903508357140) (lf 90117)) (node (lf 221199) (lf 13690830883) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 945860935041040404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907719) (lf 3309875) (lf 107759387836452) (lf 9731907719)) (node (lf 22542605918217) (lf 136352529055816) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 138552156323916) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621465828) (lf 1044940129259290680) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956873) (lf 3359067) (lf 7231952437086679138354) (lf 9731956873)) (node (lf 31339638579237) (lf 79170474934288) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820693) (lf 100061195862070) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 6789068426640514777096) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458889) (lf 10939924496) (lf 1044938474891575356) (lf 12416458889)) (node (lf 33539064487979) (lf 524328) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 981902372551442516) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 891789696731217932) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 3244301) (lf 120956211920916) (lf 1597575)) (node (lf 1826959) (lf 16912769148) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 117659824472116) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 122608834625572) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3244349) (lf 120953527566372) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 117658683621460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713499443340) (lf 138553095848026) (lf 112713499443340) (lf 112713499443340)) (node (lf 1126030764498567338) (lf 13154115652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013707411) (lf 3514795) (lf 8560136028093227171896) (lf 12013707411)) (node (lf 3557072917) (lf 1134992876326158364) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 136347495497792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724918085474065219636) (lf 74774038741000) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 12550643867) (lf 89620667170844) (lf 8560235113882099269700) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 918833285130780712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 105012487553032) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019261) (lf 103363488743436) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 990883183660941348) (lf 4630683653)) (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 112162668904506) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3342661) (lf 7748515307749944885286) (lf 112710479093893)) (node (lf 11745452175) (lf 1008926176385433690) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 837768492375031860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 14966931530) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312403) (lf 3309933) (lf 12348915768) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 783712101901647900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495457864) (lf 112155823800392) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781975) (lf 828737105475076104) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 107214597963816) (lf 1044943972449714246) (lf 85835946946058649289785356)) (node (lf 11658630518499585720348) (lf 112155286831144) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1008927827197264028) (lf 1004421473286946824) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974959) (lf 115458116829196) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 909828284765110308) (lf 11208302727)) (node (lf 30239724199943) (lf 123156241842240) (lf 30239724199943) (lf 30239724199943)) (node (lf 99739700883462732043010058) (lf 13690830920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 14966734898) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892706443) (lf 3440975) (lf 7453331375972059414570) (lf 13892706443)) (node (lf 63225878470707) (lf 98965710602256) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133264076883) (lf 7896125296833490157620) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084186217) (lf 972892981051457618) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 3449251) (lf 111063291478076) (lf 14429642899)) (node (lf 66524279136309) (lf 918820091528314908) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 1117015860944044104) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 127552476479496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682637) (lf 138549404860456) (lf 14764834908) (lf 121506840682637)) (node (lf 516155) (lf 963882476215304232) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 1004421473555382284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 972858889278357524) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7748479269057321205780) (lf 155655)) (node (lf 1319063) (lf 13825761358) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 11677532206) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 990896931314827284) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3424567) (lf 108858899480612) (lf 2885787659)) (node (lf 57727112241161) (lf 112155823800355) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 14362001492) (lf 51132458688525) (lf 51132458688525)) (node (lf 136355549880548) (lf 12819333180) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10805715081) (lf 3539291) (lf 103366038880306) (lf 10805715081)) (node (lf 4094074931) (lf 1134986279256752144) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151174) (lf 102259413745722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599347) (lf 81372987424776) (lf 8389599347) (lf 8389599347))) (node (node (lf 828750302433935496) (lf 918841536031588368) (lf 111063828348996) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 688168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1008926169741606996) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 91268860657676) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3375377) (lf 8117513229723985657876) (lf 1335443)) (node (lf 4362346525) (lf 107214061338670) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 138550545711156) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 1826852) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3375425) (lf 6936777503711955402790) (lf 42333143965709)) (node (lf 837765199679471754) (lf 123156241842260) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 972885284470063172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013756563) (lf 3228003) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 103915996995733) (lf 102265050841116) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348821) (lf 981897974504865856) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147507) (lf 7969741112153366380552) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627467) (lf 963877533110681628) (lf 8560280149878373056580) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1135006070465789992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121517887267174711324) (lf 860288693024784392) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389369917) (lf 846753703007846412) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 909820588183601188) (lf 13221568645)) (node (lf 1400995) (lf 107214866546746) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 136351925076026) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095555379338) (lf 3293511) (lf 118758396592166) (lf 918820095555379338)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026200147) (lf 98961684168756) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194347) (lf 14497079384) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 3441009) (lf 972878681830260792) (lf 12147990677)) (node (lf 101717107859607) (lf 810733699665920028) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 113255335444552) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 8117414143935113560072) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 13086818344) (lf 127556905664586) (lf 85837127663780156267462668)) (node (lf 103916399665309) (lf 138546787123240) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135030266232406172) (lf 122604942032908) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105583) (lf 9396125708) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 101162317971492) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 113262784528456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 14630469704) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 860290895269298232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3162451) (lf 108863060230186) (lf 7600842263877932630150)) (node (lf 102816619602099) (lf 112159850332176) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820755) (lf 927840484922605620) (lf 6241820755) (lf 6241820755)) (node (lf 17248952553) (lf 122609640243282) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659209) (lf 3219847) (lf 115461338054716) (lf 10134659209)) (node (lf 35737953542185) (lf 963856087936303132) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 927853679062138956) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185305) (lf 8560280116893024223240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121508719730837) (lf 12080144436) (lf 1044956067077619804) (lf 121508719730837)) (node (lf 1564855) (lf 117653516222504) (lf 1564855) (lf 1564855)) (node (lf 123709890961569) (lf 860280997248581652) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067553) (lf 7748380189865518874644) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7969876226739257507860) (lf 1106053)) (node (lf 1269911) (lf 14631067738) (lf 1269911) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 136351119769646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 122606955348004) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3178809) (lf 14496235556) (lf 9597722763)) (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 16643981396) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 972882535489667132) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812111379) (lf 3293533) (lf 115460666966066) (lf 1812111379)) (node (lf 33538930286629) (lf 837755296490520604) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415315) (lf 1080966172667084858) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389599317) (lf 747672307484622856) (lf 8389599317) (lf 8389599317))) (node (node (lf 972878685320429704) (lf 981891930814890000) (lf 909834884116725828) (lf 972878685320429704)) (node (lf 138001394393267) (lf 16107044904) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767885) (lf 1117024657037197396) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 3490065) (lf 8560280123490093989908) (lf 872488965)) (node (lf 6510092321) (lf 98966985769012) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 112162400469046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827461) (lf 12818677796) (lf 827461) (lf 827461))) (node (node (lf 9887797112474035109892) (lf 3506497) (lf 7969822193439333613606) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 136352529055828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 810743596075876398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408012) (lf 122608700719172) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1220629) (lf 3211625) (lf 108863999754296) (lf 1220629)) (node (lf 103366241173652) (lf 113260167282716) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526963769431) (lf 136347495596096) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 93467615510536) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 1080953531236483100) (lf 7748542346939895201862) (lf 1286173)) (node (lf 68723839311931) (lf 100061195714600) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766861) (lf 882810539452432392) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224522429) (lf 8117450174931155845132) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 882786900221427845) (lf 3178789) (lf 891810587452260388) (lf 882786900221427845)) (node (lf 10773348921001831055364) (lf 981891933633462330) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745161) (lf 13825065024) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 14966669354) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3457353) (lf 8560262118987189125158) (lf 3154255887)) (node (lf 1966254) (lf 1117024662070427760) (lf 1966254) (lf 1966254)) (node (lf 133605361377491) (lf 98961684234292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 14967079004) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 3539313) (lf 107764756545596) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 123151745450056) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440295513) (lf 7748515291257270468616) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121506572230805) (lf 10939433000) (lf 118761349382226) (lf 121506572230805)) (node (lf 103916332548252) (lf 117653516124200) (lf 103916332548252) (lf 103916332548252)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 1044912086612508684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3408175) (lf 972880879511109668) (lf 1122313)) (node (lf 127005875364007) (lf 117658683621448) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 16912449608) (lf 129206375243915) (lf 129206375243915)) (node (lf 108807751488355205487820840) (lf 1004411580903374904) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10035172900632860393480) (lf 3342675) (lf 7748542331546732412970) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 136349106503696) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 8265105214304626065460) (lf 5704933397) (lf 5704933397)) (node (lf 1007731) (lf 6789032397843495747592) (lf 1007731) (lf 1007731))) (node (node (lf 14563860617) (lf 3359103) (lf 12617351228) (lf 14563860617)) (node (lf 11511308765289750364200) (lf 8265123215508996046876) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675210) (lf 1080976068271833164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186392) (lf 7231790286609372577804) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8117414157133615939732) (lf 13087719478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 136347495596072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 860290892853379092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 7231925398996240449556) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 111060607123476) (lf 1597573)) (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 125907840311429) (lf 12080119860) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 105015977410596) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3391803) (lf 972892974139195428) (lf 11476787339)) (node (lf 58827831894059) (lf 963883583041880142) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 136353804124246) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570256915) (lf 3408225) (lf 11946262578) (lf 5570256915)) (node (lf 3825639445) (lf 85767544438812) (lf 3825639445) (lf 3825639445)) (node (lf 118211661586583) (lf 5637734464) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389304373) (lf 9127100424) (lf 8389304373) (lf 8389304373))) (node (node (lf 6107144219) (lf 10469531676) (lf 127556503011396) (lf 6107144219)) (node (lf 102816351084699) (lf 819754091852234792) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 105013293342740) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 891803990382395428) (lf 1409392645)) (node (lf 1319057) (lf 927848737836482614) (lf 1319057) (lf 1319057)) (node (lf 1035941177349128326) (lf 136351656640566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15571132612) (lf 1004411579695415334) (lf 15571132612) (lf 15571132612))) (node (node (lf 112710479093899) (lf 3195205) (lf 7969840207837843128358) (lf 112710479093899)) (node (lf 11142328850567594852390) (lf 1080981571400237142) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 7527091336166825705524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211051) (lf 1004418178912763974) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981059645553156114) (lf 3178861) (lf 115461069619256) (lf 10182981059645553156114)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 1117015860944044096) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 101164197019656) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 548904) (lf 127556637229126) (lf 33537050976269)) (node (lf 35738221977629) (lf 918836583665713192) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890863261) (lf 9127583752) (lf 123709890863261) (lf 123709890863261)) (node (lf 139104999932092) (lf 111060070252556) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 97863783039012) (lf 2617368583)) (node (lf 30239724216359) (lf 112161125400640) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 15033172032) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1004410480989077554) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3293515) (lf 7231952432688632627242) (lf 9731956871)) (node (lf 1966224) (lf 702640712344371216) (lf 1966224) (lf 1966224)) (node (lf 981902380672499858) (lf 1080962874132201524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 15571083368) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237127) (lf 3342709) (lf 882808888305942588) (lf 1237127)) (node (lf 9076653868811560468630) (lf 85767544700956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1008923970718318664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032793) (lf 111059801817096) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223348365) (lf 119857706909736) (lf 120960775323736) (lf 88521223348365)) (node (lf 1135011022429913244) (lf 136347495497768) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827023) (lf 9396019212) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 882786895388770324) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061023700435124228) (lf 3522863) (lf 13153894436) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 123156241842248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 119860458373196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 14966784056) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1224996691971784712) (lf 3473751) (lf 127554758180906) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 810727103401459728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 100060390490166) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332403) (lf 666607514057605128) (lf 8255332403) (lf 8255332403))) (node (node (lf 14563942549) (lf 3506559) (lf 8560262131081817030716) (lf 14563942549)) (node (lf 16711622839) (lf 11677319208) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 9298140910026889052236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 801717702841630732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270363) (lf 548928) (lf 270363) (lf 270363)) (node (lf 565315) (lf 1117015860944044072) (lf 565315) (lf 565315)) (node (lf 942181) (lf 909832138022010900) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 6936804515414115024916) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 828743702544842772) (lf 155653)) (node (lf 188431) (lf 13691543628) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3326259) (lf 909835981346619428) (lf 9731907717)) (node (lf 57727112241189) (lf 138551552344136) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 13825114190) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582820) (lf 122607895412792) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 88520417976457) (lf 3391835) (lf 101167015591986) (lf 88520417976457)) (node (lf 31339638579221) (lf 918813494458548240) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704818709) (lf 1116992771199664182) (lf 5704818709) (lf 5704818709)) (node (lf 16846315699) (lf 6936642379230459625480) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563942537) (lf 878297594512916496) (lf 7453376426261984362564) (lf 14563942537)) (node (lf 67624059232299) (lf 589864) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 1008923970718318676) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332443) (lf 9395535884) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1204363) (lf 3260685) (lf 127553281785876) (lf 1204363)) (node (lf 8191210140627507527822) (lf 16913031292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026932878448541828) (lf 119858847760436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 516132) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 127550597431332) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 117660831105108) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027404) (lf 131956428636256) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727060930667) (lf 14966882372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3539297) (lf 846777892263657528) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 138546787188800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936099872574701620) (lf 6789149491433807593480) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 14698127515) (lf 107212853280796) (lf 8117540277710028996676) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 98961684070440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 122604673597448) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067565) (lf 7969840193544191967244) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 91266713174052) (lf 4630814725)) (node (lf 352291) (lf 1135014320695902262) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 12482936890) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1004421475300212774) (lf 7986798631) (lf 7986798631))) (node (node (lf 702640716170477700) (lf 3162439) (lf 108862791794726) (lf 702640716170477700)) (node (lf 16040452267) (lf 1080983768276009050) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 9297996781644673400884) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 14094426194) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147925139) (lf 3342701) (lf 7969939296925250109496) (lf 12147925139)) (node (lf 101717107957927) (lf 6715425576528734748700) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 981896874993221704) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 7231970428395444469768) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 102265520603176) (lf 115462277578826) (lf 85837127537679366701088780)) (node (lf 11658900736126696767540) (lf 5637668904) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1135030266232520860) (lf 105012488142856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 118756651761676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 12348489764) (lf 13355786375)) (node (lf 56628540203047) (lf 131952334995520) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 13825065032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273269289) (lf 1004418177570586674) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11745222791) (lf 3457359) (lf 103365502009386) (lf 11745222791)) (node (lf 92484965266054652776169490) (lf 100065222246416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48933972369477) (lf 8043699249423435006004) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723052) (lf 1004421478253002834) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12282159239) (lf 3506553) (lf 7748542341442337062972) (lf 12282159239)) (node (lf 35737953558569) (lf 8043699236229295472668) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 1135030259721961544) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456473) (lf 9127690248) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121508719763613) (lf 11678277678) (lf 15570141288) (lf 121508719763613)) (node (lf 516151) (lf 1008918473160097832) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 122604942622732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7969840197942238478356) (lf 155659)) (node (lf 1319055) (lf 1335380) (lf 1319055) (lf 1319055)) (node (lf 46734412161093) (lf 112161863598126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 105013293449236) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3473719) (lf 13556596772) (lf 5033271307)) (node (lf 31338833158153) (lf 112163272949836) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 14630469716) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 12617244732) (lf 1925227) (lf 1925227))) (node (node (lf 720655664502898824) (lf 3178845) (lf 8117414167024857743410) (lf 720655664502898824)) (node (lf 29140480991253) (lf 9298275985030361579536) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 102260219052090) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121114709) (lf 7748299118475156291592) (lf 8121114709) (lf 8121114709))) (node (node (lf 972865490509791368) (lf 927848735286345744) (lf 7748542345840383574084) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 14362001448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1117012562409111636) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3408145) (lf 8560235087493820203028) (lf 1597587)) (node (lf 6509830173) (lf 963877534318641198) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 102266795671606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 893029) (lf 122609640030244) (lf 893029) (lf 893029))) (node (node (lf 9887580933094851559428) (lf 3408193) (lf 97867675353126) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 123158389325908) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 138555109113976) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630988) (lf 1004421477313478724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161240211) (lf 3260771) (lf 7969876246530466807864) (lf 14161240211)) (node (lf 103916265447573) (lf 10469507100) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 1117005965339246656) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147495) (lf 8117315064743311228936) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 981874339434151964) (lf 990899677409542212) (lf 14698111115)) (node (lf 1548349) (lf 100059853537320) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 1004403881100640264) (lf 123709890977997) (lf 123709890977997)) (node (lf 68726792364093) (lf 7453367388276404027404) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 11408850980) (lf 10000375941)) (node (lf 1466531) (lf 918841538850160698) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 138550948364346) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1004410480452206634) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3342663) (lf 120957419880486) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1008905279020466228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 14496292952) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 3457393) (lf 8560280143281303289912) (lf 12147925125)) (node (lf 135802102669479) (lf 9297969746852769595420) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007638) (lf 1080977167783411784) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121147497) (lf 8560136001704948105224) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663781805736230924) (lf 112161125400616) (lf 13556875338) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 112155286896680) (lf 139100906021045) (lf 139100906021045)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 8560262104693537964044) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 882808885621522468) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 5637734435) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 15033172040) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 1004406083345154104) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3227987) (lf 7748524317148222898218) (lf 1187857)) (node (lf 100617462112403) (lf 9664364560) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995624981) (lf 963869282075836468) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541480) (lf 127556167499880) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12416376981) (lf 3391869) (lf 118759872987196) (lf 12416376981)) (node (lf 66524816023605) (lf 981870486714220572) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 963882476215369804) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 990866692060708872) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 13087703092) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 119852807913512) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942040) (lf 860285395295158292) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067521) (lf 7748398204264028389396) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8117450179329202356244) (lf 1138821)) (node (lf 1269903) (lf 14631329882) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 122607492284452) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3211577) (lf 14764703780) (lf 10403029131)) (node (lf 10920940896786378440712) (lf 1080976071694614604) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468941) (lf 16912449620) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 1044940129527726140) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3342685) (lf 118759201898546) (lf 3422724115)) (node (lf 4094107701) (lf 85766202261532) (lf 4094107701) (lf 4094107701)) (node (lf 119311441748119) (lf 918836584202731578) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599285) (lf 801715503818375176) (lf 8389599285) (lf 8389599285))) (node (node (lf 972878685320413320) (lf 89620666974236) (lf 115461874925636) (lf 972878685320413320)) (node (lf 103916399583387) (lf 16643981352) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 9298167939321234718810) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 765703198936973348) (lf 1409359877)) (node (lf 1319069) (lf 107214463991860) (lf 1319069) (lf 1319069)) (node (lf 118211393151111) (lf 12214501430) (lf 118211393151111) (lf 118211393151111)) (node (lf 827429) (lf 14966161444) (lf 827429) (lf 827429))) (node (node (lf 9887797112474236461060) (lf 3522881) (lf 828753598149492774) (lf 9887797112474236461060)) (node (lf 1433647) (lf 138551552344148) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 1116988373153087534) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788191944845590604) (lf 13289119814) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801187861) (lf 3260777) (lf 891813888537444408) (lf 46732801187861)) (node (lf 103366442524820) (lf 10469670940) (lf 103366442524820) (lf 103366442524820)) (node (lf 66526426882121) (lf 138546787287104) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 7969759126551875895304) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1134996726765027356) (lf 115462009143366) (lf 15944730714125)) (node (lf 33539064504349) (lf 1116992771199516712) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733389981) (lf 1004410478170505224) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468946140) (lf 882782500026875916) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1105927) (lf 3195173) (lf 11945787428) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 1008913531397734458) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101460469257547055112) (lf 688192) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 1004403883919212594) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3162443) (lf 8560280133385698639910) (lf 5301739535)) (node (lf 16107552912) (lf 1135039058432458864) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 963869282075738164) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 15570108479) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838659603) (lf 3178869) (lf 7969876248729490063420) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 85766739329052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 131948912214088) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034793) (lf 882780301003620360) (lf 8658034793) (lf 8658034793))) (node (node (lf 103914386186381) (lf 13086916648) (lf 120960372670546) (lf 103914386186381)) (node (lf 138551150198964) (lf 119852807815208) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843423) (lf 1004403881369075724) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 801722100888141844) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293831) (lf 3440943) (lf 990895278289027108) (lf 22541129293831)) (node (lf 127005875298439) (lf 117660831105096) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 113263388508236) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807456308923179341512744) (lf 12348547128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035172900632860393480) (lf 3359063) (lf 115460130095146) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 138548129792016) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076869) (lf 8265123228703135580212) (lf 51133264076869) (lf 51133264076869)) (node (lf 942163) (lf 7231754255613330292744) (lf 942163) (lf 942163))) (node (node (lf 14564139159) (lf 3383707) (lf 7969939299124273365052) (lf 14564139159)) (node (lf 11511308769138242388008) (lf 9298140883638609985564) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8191345281055680184474) (lf 1117004865827668044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 81373255860236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 12483584058) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 138546787287080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564909216) (lf 882810540257738772) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 7305712375291212873748) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 7748542319452104507412) (lf 1138823)) (node (lf 1564823) (lf 16107724912) (lf 1564823) (lf 1564823)) (node (lf 125358017388738) (lf 12080185396) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990851) (lf 122608163455012) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3440955) (lf 1044953867785797668) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 981897981551394894) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 3440993) (lf 103366441533496) (lf 5570453523)) (node (lf 33538661720085) (lf 1008892084880736284) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 117653516124224) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936103172049240148) (lf 972852292208590856) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 6107389979) (lf 13087506460) (lf 13154222148) (lf 6107389979)) (node (lf 138001260109995) (lf 837768490630152232) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 107764958093380) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 828739304498331660) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 909818389160312868) (lf 2483134469)) (node (lf 1843361) (lf 107214598209590) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 138550679928886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 11140587558) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3227973) (lf 8117414160427787976742) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 1117010368419266646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 819754093865517108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211047) (lf 1004421477447696454) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981059645083369476) (lf 3195245) (lf 118759604551736) (lf 10182981059645083369476)) (node (lf 65424633258023) (lf 131951865233436) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769417) (lf 1135030259721961536) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 7969822176946659196936) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 1597480) (lf 13288439878) (lf 51129237020685)) (node (lf 68723839311925) (lf 102260219002920) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 14966390792) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468700348) (lf 7969903243938975268876) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 846777889042399268) (lf 4765048839)) (node (lf 25841275035655) (lf 113260637044800) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033081294923) (lf 16107044928) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243913) (lf 1004411580500721714) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11745239183) (lf 3342667) (lf 101166478721066) (lf 11745239183)) (node (lf 1466419) (lf 9664004112) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 1135006070465953844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855513644349823500462) (lf 1564780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1499287) (lf 3252619) (lf 108864268189756) (lf 1499287)) (node (lf 1515577) (lf 981870486714122268) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 1008926169741606984) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 115457848393736) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914654638229) (lf 123156241842216) (lf 127557845188696) (lf 103914654638229)) (node (lf 138551150149788) (lf 138546787188776) (lf 138551150149788) (lf 138551150149788)) (node (lf 1843297) (lf 14966423564) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 891794094777729044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740205138888510980100) (lf 3162419) (lf 945863679390810148) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 123158389325896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 123158993305676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 1004418177973239864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1224996691971768328) (lf 3490135) (lf 11409391658) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 7896017190651223769104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385237) (lf 100061195796534) (lf 5973385237) (lf 5973385237)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416360585) (lf 3539327) (lf 972880880853516348) (lf 12416360585)) (node (lf 16711622837) (lf 12080021544) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9298167931624653324364) (lf 1810525) (lf 1810525)) (node (lf 1153058409375531192) (lf 828739301008506892) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270359) (lf 1597504) (lf 270359) (lf 270359)) (node (lf 581699) (lf 1135030259721961512) (lf 581699) (lf 581699)) (node (lf 876647) (lf 12819005460) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 1157563659344281824) (lf 7231970434992514236436) (lf 286725)) (node (lf 86441664369572614215221262) (lf 13690830915) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 102266258800686) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 972882532805312532) (lf 1925349) (lf 1925349))) (node (node (lf 79174032212100) (lf 3506485) (lf 13288128548) (lf 79174032212100)) (node (lf 31338833174537) (lf 927853684363739212) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 882810542942093372) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731940489) (lf 3473755) (lf 7969822200036403380274) (lf 9731940489)) (node (lf 3825639475) (lf 1008885487811330064) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 1135007169977679926) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139169) (lf 878301992559493136) (lf 108864805060676) (lf 14564139169)) (node (lf 32439015923739) (lf 13690830888) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 1117010363385823316) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255332411) (lf 1044912086343516172) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1335435) (lf 3293453) (lf 9932996628) (lf 1335435)) (node (lf 1318945) (lf 878301994572759086) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 1564708) (lf 860261) (lf 860261))) (node (node (lf 1155085) (lf 3326269) (lf 6936741474914936373286) (lf 1155085)) (node (lf 129205167055019) (lf 119857706909780) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 136354475212896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722712141) (lf 945863686705791044) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013723795) (lf 3162467) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 103916265447603) (lf 98966515908636) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 112155823800384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103171109584948) (lf 6936723444023752441864) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 12550627475) (lf 89620667334684) (lf 8560262135479863541828) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1008905279020367912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983244) (lf 1004393985495842824) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389501021) (lf 8117414146134136815628) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 828755793682972708) (lf 9463472261)) (node (lf 417827) (lf 102265520652346) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 119859250413626) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 122606687453222) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3211591) (lf 111061815083046) (lf 7526974222789667537028)) (node (lf 11745419407) (lf 1080983770423492698) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 98960878862388) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 14093639762) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339626131) (lf 3285391) (lf 945857084065988664) (lf 99516339626131)) (node (lf 101717107957911) (lf 6862999529118679597084) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 1080976068271767624) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 103363220307976) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 10939269160) (lf 118760812511306) (lf 85837127663781805736280084)) (node (lf 11658900734477227950108) (lf 131948912050216) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811278492) (lf 122604674187272) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105595) (lf 120955675049996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3506473) (lf 972878680487821348) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 138549404860480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233316286277107722) (lf 688200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 1004421476105519154) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706439) (lf 3490127) (lf 8117414162626811232298) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 9664200720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385299) (lf 8265060178308352278580) (lf 5973385299) (lf 5973385299)) (node (lf 1657395039200723048) (lf 1044950575089516626) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14429642887) (lf 3539321) (lf 8560199080687033729084) (lf 14429642887)) (node (lf 66524816023607) (lf 8265060165114212745244) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1117024657037197384) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 8560262102494514708488) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 11677491246) (lf 8117540285406610391122) (lf 103914386137229)) (node (lf 516143) (lf 1117004865827602472) (lf 516143) (lf 516143)) (node (lf 12987084341976450662432) (lf 105013292859412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067577) (lf 7231871355800711905300) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 107762072190996) (lf 548875)) (node (lf 1564833) (lf 1597524) (lf 1564833) (lf 1564833)) (node (lf 55530505183301) (lf 11677630510) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 122606686879780) (lf 1925351) (lf 1925351))) (node (node (lf 2885902347) (lf 3506487) (lf 111057922768932) (lf 2885902347)) (node (lf 57728185999397) (lf 963882483530252364) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625468997) (lf 15033172052) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 14966816828) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3244381) (lf 107764085456946) (lf 1204243)) (node (lf 3557187621) (lf 10469310492) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215052822) (lf 1135009369000771642) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389550165) (lf 8117233999950018412552) (lf 8389550165) (lf 8389550165))) (node (node (lf 972878685320429716) (lf 107212048072720) (lf 7969903274725300846660) (lf 972878685320429716)) (node (lf 103916399648939) (lf 14630469672) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 1135026961187029076) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 93467883945996) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 8117540251321749930004) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 981891932828155950) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 12214337590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 122610042732580) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797105876965343236) (lf 3440961) (lf 6936804525309719674918) (lf 9887797105876965343236)) (node (lf 1053937981793255562) (lf 131954482479188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556239) (lf 6862999539014284247086) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314408036) (lf 990899682979577924) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161436819) (lf 3309923) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 103366442524850) (lf 10469572636) (lf 103366442524850) (lf 103366442524850)) (node (lf 66526426882133) (lf 117653516222528) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1008895937198424092) (lf 1044942872938086468) (lf 14698373275)) (node (lf 35738222026805) (lf 100060390408232) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 860290892048072712) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 107761535320076) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 846774590507466788) (lf 13221601413)) (node (lf 10773132748219717271556) (lf 927848738104918074) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 48933166948361) (lf 589888) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 12819185706) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379332) (lf 3375433) (lf 127554489745446) (lf 918820095555379332)) (node (lf 16174669969) (lf 1117015865977405536) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 1135006070465888308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 14967046232) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 3482023) (lf 1044936275868319800) (lf 99516339626117)) (node (lf 100617327796375) (lf 819740898920677404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 117653516222536) (lf 1794139) (lf 1794139)) (node (lf 8121147481) (lf 7305793433487435923464) (lf 8121147481) (lf 8121147481))) (node (node (lf 86322065875085) (lf 112163272884264) (lf 972888577434910794) (lf 86322065875085)) (node (lf 139100906021021) (lf 113254932742184) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 860285394758287372) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 972854492574449676) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 891816085010481188) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 10939433032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 16107044936) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 882810542673657912) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 3277139) (lf 7969885246033140170794) (lf 9346855575561)) (node (lf 133602945179827) (lf 119856431841296) (lf 133602945179827) (lf 133602945179827)) (node (lf 5704933445) (lf 1008905279020630068) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 5460866824533992112136) (lf 1990771) (lf 1990771))) (node (node (lf 14563860629) (lf 3416479) (lf 120958896275516) (lf 14563860629)) (node (lf 66524279119913) (lf 1008892084881096732) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855771) (lf 981896874993287244) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956054201) (lf 1044909887589253128) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6936696433977169445004) (lf 12215148598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 123151745450024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1013431976714764448) (lf 1004400583371014164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034801) (lf 6789203541226405904404) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8560172037099036901396) (lf 1204357)) (node (lf 1564827) (lf 15033720928) (lf 1564827) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 105015708942372) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3277113) (lf 15570108452) (lf 11476770955)) (node (lf 10920940896786378424328) (lf 1080976073842098252) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 121509793849541) (lf 119861129461846) (lf 121509793849541) (lf 121509793849541)) (node (lf 7181262891) (lf 891820491177246788) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3318163) (lf 120958225186866) (lf 5570207763)) (node (lf 31339638464533) (lf 85766739132444) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1135009369000935482) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121000021) (lf 828737101985251336) (lf 8121000021) (lf 8121000021))) (node (node (lf 1269787) (lf 107212853018652) (lf 118760409858116) (lf 1269787)) (node (lf 138001394393259) (lf 16912449576) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 828753594659684388) (lf 2483101701)) (node (lf 10805813393) (lf 1135014320561684532) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 117659958689846) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6778560549) (lf 1004400584578973734) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3547567) (lf 7453331373773036159014) (lf 86321394720907)) (node (lf 25841409253391) (lf 981902379597906006) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 6863008549512073887796) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 13288333382) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10182836931262867980292) (lf 3309929) (lf 111063023042616) (lf 10182836931262867980292)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1117010363385823296) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130803) (lf 97865662087176) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 327715) (lf 118760544075846) (lf 33537319477269)) (node (lf 68723570860085) (lf 102258876825640) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 1004411577682149384) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468946108) (lf 108861046964236) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 972875381952888868) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 1135009371618508858) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532535098123534344) (lf 14362001472) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781927) (lf 860290894866645042) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3244363) (lf 1044926380263669798) (lf 5301985295)) (node (lf 16107552912) (lf 1135043458626453624) (lf 16107552912) (lf 16107552912)) (node (lf 133605092909203) (lf 981883680853655604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 15570821224) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 3277173) (lf 8117450201319434911804) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1134992876326354972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 136347495596104) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658034777) (lf 108860778528776) (lf 8658034777) (lf 8658034777))) (node (node (lf 121506572230797) (lf 117658683621416) (lf 127557442535506) (lf 121506572230797)) (node (lf 1135011022429913244) (lf 123151745351720) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 828743699055018004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 40133315338247) (lf 3457327) (lf 1044938474622779428) (lf 40133315338247)) (node (lf 819750800901554310) (lf 119857706909768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 13690896460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 108807751456828358694338600) (lf 12819300408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1224988445433233416) (lf 3408215) (lf 118758665027626) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 810727102059282448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241853525) (lf 9298140896832749518900) (lf 6241853525) (lf 6241853525)) (node (lf 942131) (lf 76974940848136) (lf 942131) (lf 942131))) (node (node (lf 10805747849) (lf 3408255) (lf 8117513251714218213436) (lf 10805747849)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 1135019264605585484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315055288) (lf 747674506507878412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8117414155484147122316) (lf 13087752250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 1008923970718318632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 1004410478975811604) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 97866467393556) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 115458653700116) (lf 1204359)) (node (lf 1826967) (lf 16644333688) (lf 1826967) (lf 1826967)) (node (lf 112163408068740) (lf 112162266251316) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990819) (lf 107764957872164) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3506491) (lf 118754504278052) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 1008919579315667022) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120960038027460) (lf 123159932829786) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846250155) (lf 13153894463) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3473761) (lf 7969840217733447778360) (lf 10134659219)) (node (lf 4094074917) (lf 1080949679992406044) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 119852807815232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172049240116) (lf 990866690986508296) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 7969939303522319876164) (lf 10537361555)) (node (lf 138001260109979) (lf 98960341893160) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556749) (lf 1004379691844468744) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 11140382756) (lf 4630618117)) (node (lf 15100813457) (lf 981891933365026870) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 12482773050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 12819152934) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3260741) (lf 8560136018197622521894) (lf 112709673787525)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 837768491032854580) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 13557555274) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 120958627840056) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 136349911810076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584173128) (lf 1117024657037197376) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 98966985670696) (lf 972886378411655238) (lf 51131384569877)) (node (lf 68723839311901) (lf 1135009369000722472) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053652125) (lf 945860934235734024) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056879) (lf 8117477196528920117260) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 882806686598234148) (lf 9597689991)) (node (lf 30239321546759) (lf 10939433024) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829979639883) (lf 16643981376) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243881) (lf 12819251250) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892722831) (lf 3359055) (lf 8560118005998136262698) (lf 13892722831)) (node (lf 32439284441139) (lf 918813493921382416) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 7600977391653600460852) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974385) (lf 884831) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 3375481) (lf 7969885255928744820796) (lf 1761431)) (node (lf 35737953558581) (lf 1008892084880998428) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 1080983764853276744) (lf 121510733439179) (lf 121510733439179)) (node (lf 8120901689) (lf 118756383326216) (lf 8120901689) (lf 8120901689))) (node (node (lf 121506840682645) (lf 131952334995496) (lf 14496399448) (lf 121506840682645)) (node (lf 1564735) (lf 927853678659469352) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695256) (lf 945860934504169484) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 9932406804) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760605864921497911300) (lf 3195187) (lf 972885277557686308) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 131954482479176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 131955086458956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 972882535221231672) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79724190736521) (lf 3277145) (lf 8560262121186212380714) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8264952072126085890064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820741) (lf 1116992771199598646) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 6272559592575707807752) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563844233) (lf 13086916643) (lf 8560280145480326545468) (lf 14563844233)) (node (lf 136351858475188) (lf 12214255656) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555817045) (lf 9298276018015710412876) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 846753699786424332) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1335368) (lf 270351) (lf 270351)) (node (lf 614467) (lf 1135039055815114792) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9932890132) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 101165002326036) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p38330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba416953318f921f443da532f87f6010c09e92e9082d137638384dc9897312c59f44dd825e1372996c5cd0ff2178c94683f4a657101c35086209897317c1d88c4aa653013491643a787d20e9a993c2090426062a437c8a910dd4c96108821f03154c8e09284dea6434c6498e531f85fe00bc15281ab07514c76031827ca637175c2ec84d8a633195c32987e285cf091c1735317846a062a98acc9b098e3282989c409024a1372988c791074d4a063fe9280a61f102426e530d810224dc40ec917103947ee3ee87db23f54c2e11d8192a61305741ac5307880a193421d49498492193c13c4871929221c2982c0d3057d4c0e301826d102a24c27e8c237079e16fc7e843a987d20ea2980c3e90f220ea27e8c1a303e93f0635080a305613efe31486769f6b1b6436a86208a8714242a1441387f6104a7d9c24501160a8a2fac8050be93eb67d68fb51f6612147e84fb59f5a3efc2418fb49f7f12247d6cfc11f7e123c7d652ffa43e208297ec7d10f8e1dea8d6c15f0a45122e245848723594bee01f92f4a5f30824109818ca5ef091404882a2a5eb18bc20c4869892618bc34a83fb048a022c01f82a310d21062460c91711814bce104821303254bc608b8041064613cc91b92efa46604f2976c91710794bae37586e90fc54ba6461883f915220fa973c60f0c221e72972c6070c121e725dac65917694b8e09a81c684e71f5c3e987d104e60d6c10d82cca5c314e42f152df8fda0fca96ec5cd0fea179296dc62d006e496a96cc62d0f521ad296bc6310d2a0914045926105424b5690f8852a5a71bdc27e8115027a0b9c43e8836a5a34aa43fd87e2a59f1d9c3b687e2a59b13f409e52cb859a0274074847aa5930244150487d92d221f2963cc7d0d5632a2962c23b2587037c08641958c5a18cc8ce41918322082c0ca52c1825e13821a0c3e5068101f601c841500fa4afe40d88baa5130f8494452bd8072105295dc34517694ae68cb84931f894ade04c8478a56b22ac959c97510e14ac61078221021907162e685e5038a4abe48d92ad92de210a955c15f03254aa63c6878b0c41033e2c28c7a8197032c00a80ce84f7092413d52a7813211ea5dac24917694a66952919d2532462a952d2a5090e12147e552a5a39a124c7dd52a385064262950cf51253f3d942428f5a8407080c07c529d8f1e16dc3dc529b8336156a94cc48d090a3eba25fc5db01d212fa94bc09908f94a567a88f6509263bda949d293233a12447e55293891e12547d752919f8e478c2499198a51f173411992890bca4a36459892192462482945c3e506ca4a2611983f6a50f013408f802ea50b1e240ce838aa5070fa43cc92818d961f8a93fc5d707d21e6c3f141f98e0e04bc17d41f783ee08240fc52658c06499435a527d8622141408a813ea4f718ac12a52798c8e017421852778476043203fc07f24eb215440dc96b103549ce02681e702a149c602c80808efb1e443f147798efa1f243bc526f8ffa1ed2936c93f10ad49ae3c787b4a4d30a4412952678f4e125435a5265927625a449352638f4e140c3925261848200f412b525f8d261ac292ec047020e032292dc24124b30c7c12b52578d2a1ac292ac0c5039e076c1125253872a0892928c4150d6a493e45e893f92ba24fa926c1e1020a0312925c31f248f1ea43924869a48e21a2407c80f12ae1c92924c74702d20d5a46ac8d5248f25a445c5245803a0054043524391aa25a4429524180520054211523f82ee05ac112523d8c66010c2828418a4771c143cd82fca47313cc08b813ea46f18d41918256a46b1d1c0b48522a467216441dc947107548c646a8969104110860278420a45f1d8c444897512bd48b604b80c4a44b17542fa46b78eca1dac3f146b3880e48922fcc6b70bf21aca915c179245305b411252278d26122435a52258d42028c23d4007800e00149124121812e0b04157411f8242047c11244bf8db612fa3dec5db0db6130a20fc403083d1eee3dd87c70f79489637b82e6a44705741bb818a90c7176c25f4815902a218a465c9171195484e9098868a4431f143738973129325d44a448c592d22352212c4030849202e40588c4a0971a54349904aa43f25a4434521d800e000c34a82a0a437057c112521991260dca477c80f11dd24ce320842e901b203449948c7901a231a43fc40308452186430896b10fd204e409886ca42f1ad490ac8d5242725a449d48db8fd21b9a440c12302a1204e40988da90bf25a442f486b9102257443552118c8619da907c12502a1483648f8831929e20c2905c16302ce00ba904c16502c200ba903c15b02b200ba902c78f034a15da901c0d301f52ed6037827c9033175c23584be87eb0f841fa48178d821fd42e780d30462179448c891f1032205c4818831129a156c07c848d0dc92eb6194812305f50d8e1b1836d06be0dac5da436386c633fc1b08bc886c70d8c1b78baca403123c7b051ff846a05740c951398342069423e5127a3fe44e42499126a3ff12342439130a2a3124c8a851fd8f9e1f348fdc1d303be08928fbc20d042a07d2129c24104a547d68fa831523ed47e62638a8ea3ef0c1c18c904ea3eb44148328309223947ce033806b044947be02791eea3e301340a84ef19de247c401980371ee147c67788efb007a3bba778c0350076010477851ef893210928f6c23307e5) (ReplayFast.packedGroup 6 0x4bee3199374a5eb1b3c37652f181aa03ea970c7eb0b3a178a96fc12f0e0e0bf2969c013003e0542966c62d0f5d4b2e126931ea4ab013492a525187f6494240bc581102d4b263979350a57b0fac984529b84924c82948c24725a5071611681c480fb0fec03e528f880e4b2a945c24926d14a0601a92cca4fb1fc497052638c5a498a925c6352495499e3169266a4f70f84947525ba5264a42926c5d726a548de2e7934a89171234245520389264bea8f6c78d250125f6124933492f70f9c982497987c24b7a4bbc24125e125d61fd92f492df0fec95e496d8d2e4b224b5c5cf253524ce1fe893292d3010491b49638c6a496a4aec24124f5253e3fc928a9247011c9264917808649f2090c24b02410b9612382e4849f090412743f787c20fda15ec3e705790a7e122829e8547091415142a1848a0a82234c3ff08d1242611792028bcb17342f2442d87fa10b2218c3fd08610d0e1f2834284db090c1364269848609a2135c24304d5099e121826684df090c13742bf87ce0afa232c3ff08c90cfe1f2833e85770f9c15d425584820952128c24104a10a76122829c84af090412b42e9848e0ba245bc3e123d90fce1f083f287e30f841f843ef87c20fba20ac3fb082910461fd841088330fec20c44cf8802133a217c3fd085d10ce1fe8432899b1004266455b8b9e156a259c5d30965155e2e78556909b22dc42648b5916e22d2448c8b7112121ee45b887a906b22dc41a42079246081a423c923108d239e49188e69153248c4844833924620ca453c8a9114d2176454885c905322a4414481f9152207a442c8a91109004648b80109227245c4894901922e2402413c917104d23c648b88f0929b253c4a648e5929e2392469c94f11a521de4a7887691f3258c47c48d192c623424abc96f12d924164b78904913725bc44d492d92ea24b2408c9751021240e4ba890291eb25d447a48df92ea237a44cc975113122264ba8888928f251c4ab4911928e244247fc94711fd22964a388a4912f251c44b490f92ba243a46bc95d11ad228e4ae88a290472574411489592d62252493c969124d20264b4880891d725a447547c592f21f124b9c97d0f8924c64bb87c4925f25ec3e2492d92e61f12301c92d0c0524ae4958602925324a43014927924e180a428c9310c05213e4978602840f213c103484d90a2081a425c84d040d2046425820680232044008480990120042421c22d0b9a179448d896f108606640e38783123225d444c831107154966120862d24b10e2e1f1838a871b0f8c1c6455d8b9e15722acc5cf0ab1142e2e8850a8a1b1744286450f8ba2143a258c5d3096112d62e984b488c70ffc231446787fe119a230c3ff08c1134620084d08bc717342f145df8b9a177a2f0c5cd0bc14db6125936ca6bb08cc9ae534787d24d1a211c403084517d62ea85f4a63b092498e51ad8bb246b2995c24b26554c461f493109fa303047e8532388124c8a95dc65925754b7611892dca5131fe494452f78d2e4bda95bc407256d4b0638392c0a52f101c94b523d87f648f2930c63124c148ee126923aa50b0f8c94252a7880e4a9a93cc3fd24f110862018420a6ff18e443f52058b6e4812166c3ed0599130e2ed84c28557092c15542af84960aba156c24b055947be20391ee8ae7175c2b9441d8806107223fc40708fd11e6203847888ef101c23b4bad849a2eb225ec5db097912ee2ed84ba8983176c260435587d60d521acc3eb06b10d6e1f5835a89b3102426c43ab87d20eaa1d2c3e907490e8e1f483a284fb092413e4279849209e213fc24904fd0ac612582b085ef093417b42fb849a0bea270c40909c1136e20484da84ef092413b443d880a10f2293c5d90a4d14962ec85248a471764291435387d60d4a1abc3eb06ad0bfe12682fe85f3093417c42fd849a0bf2159c24b056510fe202843e8877101421d4437880a10da21cc405087111ee203847a88fb101c23e44df8812137a28fc5d90a3d14862ec85208be317542f848198d9e20622bdc5d70af515de2eb85768aeb175c2ba45798bae15e289cc407227117be2ea85ee8bdb17542f645f38baa17ca9b2c40526c94d7e1bd935ea637102498d4fc184963f0291ac5d9246907e612681f8a4930fac924537d8086105a974d2e9082d4dee08b932e907b245c41e813c90cb258c4325379911e23f649188fc9117258c4455377834607ba9bac72326e7105c9b8c8c112b14dbe08a932ea6db0b0c04d82aea6d74bb44ac536980ce4d8413d53678cae193c3ba536580de196421f5363849a1e443c582fea6c30394070802e882f0fec20b535f87d61cf40ae8356a6bb17343fc85e29fd73fac861c4e709fa13e4808502987624d6a7f5cfeb09e613bc8094feba05214148cf44dd881213727f3cfe71fd614148614fe789e613bc7f3535b8b2e4cb29acc22b076206640e3535789e646829aac50509e6468a9a9c1ad01b208929a8c7f10ba24d2c2638903120a25d44b7891911ee4b840fe850ca69f1fc429c8597266e4d361168849924a071c45b8848a65b08cc996534b833a1e242638558a69308ec0c553478f220e922f3c5cd0bcd4d1629c852f17ed108e0258422a68717642ea854ca683193c343533f8d9a1b2c310533d87d605741a9533b833e00ba99cc91d12c3258c4b053378b9a08b42cb85e2a66b0b0415653338592)) (q (ReplayFast.packedGroup 6 0x54e61f583ed129154de318825724da489aa9ac01d018d54ce1f682d0aa6301340f493a2aa5f014420f552d811a54ae42d8827016510b6320842caa53157c94b552780ca10f2a92c0910d2e119aa91c08d016554869778256aa3f1d6c27e8722aa1b06cca86551d877230faa6bc3ed29ad546e42c89470e3d546610e820f0315545e020813caa2b18e420e551387d20faca88c12f0e0e0bfaa87c04b084954363cf83d8aa1718e42105509927e1abaa83c823015d21ae0018005054621ac17455058abe172215dc6c1057625ce43d8972aa07041c168550187d20fb4a7954ff8dee0454a6d836929fb04f4a7dd36b0e4553e60f383d2998b0ec466254f7811602caa6fc3831f671a547d948239046215a9bcd4df04a92d360f491f096934de4a4a4b4796922d1c1d98b4ca9eb1d6c61454f3812e0aaa919c13d24662572a78c44b0c82016421854ef808253b609e923304a953ae22186411f7d53a62889312a9cf1444a72c64d0879538e37e811d099d538612b94df8e4653764a38858a9b70b9c41e8882a9b31bdc39154d78dda0b4aa6ac63929a7014443f54d1974a0d9466554cf8c72108aa66c3eb07da532e0318276a9930f8c3c1892ca98f08bc9f254c5a7ea094a26bc6110876135c293541d8e0a50723d7c7830f5d530e7ff832320c95306402939ea97f08fc2fa542181ae5082a5ec15f031952ee04e8093094551c611880d528e2179aa5cc0c1046e07d2a5bc0d511f623d44728919096a1efca4b54b5806e0a3431a831929670204a58d27504a94afe02b80390102104e95f8412a95f06bc3cd8576a95b200c3bb54ab81b2036c01754a98342067ca53c085010600baa52c23d28831ffca2054a3a75e0fdaa50c1990f060e2aa4fc74506b552763f585830bc9526e11f9224a9331fe4a4b5437846250daa4bc2310bcd525639a815706852276445889ca927217442854918b3a2fd2963d209005e0bb41ab5287812e092c9434ca5a58e3292a47c5910b163642a46c22d03361614957d2af0bc5522e8e88ca30b0a2d028e8c5830b3a2ce2600c6691801473e0b48526a353067c0f751919f5a122c8c8849323a104a6096812904493f3e8e78fcf090e46a2a44d3e902ba0cac0c754878b32166c2c98b70a90b068c1e581eea9070fa40d18224a903068c1d4544f855e1b4ca27547f8db603a4260547d8c6610549b8871ca777038c9dd546582ae5192a3dc3f5113622b2a17c3cf285d4eb611993aca7c7068c98852e38336162c971468b88e206bc9f183a88d131a24302868a840708a44198847040551e690680f8a8ef011c062547580ae09b2a39c69f056151c6259946f91ca247aa36c2df250951ae09182f6a8d305a4292546782be1492448c89112e5519639a834088e311c40d68578a7ff4ffc471546383520892a30c04d0189210e2ce8842a8bf066c2ac545d901a24a2a2dc01110d9516640688baa8af08e4a02541f87d2507aa2ac049263e00baa29d00d0a0a4552a28c04b083d513e3508862a89b195421e544b900a4ef2a24c15d031d4f8e15782ab0d424f8aa23cf631e360a1479454459f82127aa21c57d0ffe4ef2a20c5b90be550fe14690949237241448d543d847216eca02543b87ea0724a1cc847116550de06a80f8a86b4fd420b539b8ffe4e6aa19c15f0a4d50c60cf81a1005d238648288e0a85f068c9804817833a1e2440b542d8f921f443dc542b8d6a50a64148944a84f237c25954258e7e1f8aa11c45d28431b24259541f8f2a0e9ca0ec7010fc5506e36482bca83319dca0bc80d10a9505637b8926a82722cc49085e6a8231e3c2d787b8a81f2024a06c85304ad4e161df93848d8f0ee4363540b8fb20b32a04c59d280f1fac2f25405900a17ca90dc5d92435500e3f6895787ea1ebc4ab88aca803234c48f53e182924f829ffc8f90a1d4ff62a392aaa75708cc9d5539da73a1b929fdc04f083d4fe63ff85b9273d4fde12a93f590ba230a9f9d20d0bcd4fc610d818aa7df1e2422e855aa7db035c25a53eb8f3615ea966c53108521cce39a81570a1d1b1e3c1819907c616743f5822d0b9a246448d8899255a255c1c6838b038e07243d792cd01161a5437b811501561ac449d921f10fa249c15082e70e661b1c49653e982ba0d5a9f3c04d018d4f961fa93af01f10bd63ca81a705ea0eaa9f1c1af0af14f860a1802ea7bf083410d818ca7bb193c9edc06304f54f6610d818e8407080c0e453d78da21bb29eac64f04f54e163f683f481e74e1407953d3834a15e29e8c4f323294f3e32c843ca79b07c49e5c21502194f260cd8591278f1e042ad53c585223d929e1c631278349849dfd26d0d694ef611e85f2a77711b405253b9847216ec2f953b7835e1e6c2bc53b584564ece3fb83f4a76316c42f953af906622ca9cdc5bd27354eb63fc83f4a55f4abc0e453ab8ff20fd49d4d28d0bc94e9e41880faa74b253437353a3813203324a9c8b512a54e8640488b8a73f08fc2f9539da71a179a9cdc2390be54e660f685f2a72f4c7c043539583361e049c9c4c70ab14e462d684d8a71f17949c6c92112a14e2e36482bea713193c98e53878c7219343435385906221129c1c8ef117d4e063c08558a6d3086c0c95353847a48929a8c0c103e14d2e460884ea66b21bc42853218136028c431531f80be01841125309840e24ba982c6cf0981) (q (ReplayFast.packedGroup 6 0x1bdc12a82e710fa214a14cce3f05020a0c73781891b65098671384691bae36fc72c82992a02392c37b86351c7e090c1f68eb10d2a25a44f38853124e09845bd42999b7e396471f8dd72a02392c08a8e27061a01041d6824307d2096c13186350dee140c12a8eaf10a6215c0f6887d127e0f64174879f070e0a6414d8eb110121abc4cd87a313f511a66df8e59022a0c342ae86f708d10f166df8e591bea045418686f7078a11a42aec3ed181d11a62ae8e3f04b6010431a86fb04a90f1627e8df48123389c6df80911b9236fc6e7830d0a0a0f12048c6f9012214146f640918df213fc37c95970a0a38fc705830f01220a0cabd8da0812313e470384ef1c0618dc0228e3f04aa2e7442985fd0c7a191c4628df90a2210dc21e84ab003e136c2a7855f1bf602442344b9d8c6e01141fd8e3f04861bdc18784ef04aa380c42989270d1a1a5ca948dfa968b08aca1d47a384561fdca1d46f98df255f237dc3e910b621649768947027e543439246f98df2397a1e2c0451c7e090c1e289688df30c3c2ae8e3f07d20fb46228c0f05c20a6431b804507f6090c12d82632a8915761f58c34878b0454977433d823a1bf4268408f9d16389c6df820f042e023c6eb8dcf1b9207bc02286370612095c429885b10ba4bb4199833c84cb38fc12183e907da099219ec11507f62d1414e83c507060cf46e643c59c7e0fa4ac9433d9c7e090c1f483ed05c60ec4658826584ca098c42888090d1a0b9604482b2853b045409b408f9c4e36fc14e808f1b7e39641848e3f07d20fac1f69501173a392a0dbc33906e5023e6fa80411cb20c246ce8eb10c62095c429885b10b2215c90f887d25da24fc0db88a5022a38fc1c18695011e0b9414f825b2b3506dea808e4a811f045471f83df07061a5414f82a305d20f141e382e50d5e0ae415b808f0df21bec3fb81b706764c2214eccb71cbe011431b830104ae215c49f8859114a214c43e921f10ba56646f58383067a0a7c14e860107870034174433d87060fec7068695067a0a8c00682e4867b38fc132833d06760adc15c83831b36090c1ef86950546214404786fb07861abc1e283c70fee08ac98443c39c7e096c1c18dd307861fb471f8265067a0ae41c192f71bf6366c12183e907be1a543d687a305462144705892f011e1bf44548e030aba157c6234dd387d2374aaccc0450c6e0c0412b885310fa487c08a957d07060b9417486012b320a7aacdc30107d2374c09b55999c7e096c1f48b80996f0fa465b95991bda0c2466183831bd5566618e8c20996f397c65b95978a0a37aaacac3b3183537aea808dea996f0c2471f83e907d60fb45ce4caf916a259a5cec383195e2e7465b559387da32bc5cec25b173954a624d9528ab230ba44428850ab1f1fcc1fb4c07980e096c5c0558d877e313241fc55f1dd2137a09cc8c3107e04e2ac5c725107a256265cc6fd023a24ec43e82e6968b0fa41f58cb719720ec45a255898aa21342ac3c1150086536aac2c8c32b0720fc09e4dbf9b7e389aabfc85f04d536fe6df86372a6718c47584dbf9b7e54caaa8c0172a2700940645503803a0322923c6110c121a1a774c017004a031a6efc419249e1ac26e9c3bf176d36fe7748dd31b7e0114a898dfd1d8a0c8c77682549b7f38fc1418dbf1b92041c6d04dbf9c7e0114a8982431b7e377c1918eed12d136fe1918e3f05060114a898257020e3bb46df4ee99ba6544c71f8dd71d4e37d402083232a663bb412a82831dd13bb6279811725dd3ba60838db29d43015c03d4e9389e61bd49234dd39d4238fc1f483eb2ab651ac30b830106520cac6e98dd71cde3ba41408e4b04a2216c42b881d127e55ec6d980371dda3a1c1f682d70dbe3a4c7584eed9c7e015c773c0ed00f53b8e132829b124d3a4e3d48e918d2a1aba6e9c3eb07d251ac19483011c7e0fb40228e9112b6217412a82812afe540c6e94e9187d60fa4a35832b0652556ca898e911dc63b9c7768e6b0ebe05fc7494eed8dde1d2c92586090c221a1c7764ee987d20fb4aa84ee7aa260fac77183e928d60c04aad86ef0e453b8e27c84ef02fe3b8a748c3eb07d251ac19583290602556c37795132afe3b9c39184ef0e3e3a443d48ee8aaff38fc14082831b553b9e3a583eb07d251ac195955b0c121bbc30895130d0e0c041f48ee71d2a13bc3928bc507662ef2750d5131c7e0fa41f582851d420114abf955b28d61bbc180832912ba21644a38ec51cee13bcac0c75d0e4555fe6fe8ea1008a38fc14295130646257442d92ed0a0a55b4762557daa02393aabdc3ed2a0555e634a9266aaef0944abad26d0d61535e22592709c7f1f843e78e3f29ad21ae1c1886aaae7190433a55718dda0b62ab7c01310fd55b608b813caad709549fa8414aad3111475a556781160234725954d1d35559618c8254aac71a5c99a92f6aac32074938555f901a19caaaec11d1011556e1f483eb2ab3048c17f536f8a0a4dbaa75c04529d60952aabd4170ce553ae42a880d29d555563548926aaa750d412a5551812e0acaaa7c08b015d55361f483ed2a971a8405182b2aa9300dc187895caa735374931545da8ba19da71fd5391c7d551e0098424aa8b20244298254aa7b189c188953caa87133caa0c8ef11915066315941912b949d693a8080aa7f49d41295233822a0c34919553d8dee547aa9dc01110b5) (ReplayFast.packedGroup 6 0x1d6c77284eb29ad547e3a59342aa27035411893f3a7e603eaa86cf791d5153b62a88d8c9efb17642eb8f7ca9b7048c17e54d78aa2175c2ec8d831db6176c76785091d724d949c68e411b7a0a2c5f6543b901a19c2a0dc6f520b648e299cd3390ec54f96242869311da23bc46b88bf08ce000c4ba53cf8faa1f342ea85d7093a17042e193cb83da1eda9d2c1810eea4d0a9c6c5d90bb63c22407c80f117d4dae2438418812310649fa809096e317542eb8b711b1e16146c853098baa175c2e2530383d6170a977c5d70bb64b0605186a108fd480e24b91ce827300ec08b840109e204e490152bf8f3e171290bc01d0189473e2eb85db08f211dc00a86070849423e2ec85d71eed422e1c783d2a10b0114a628418a0df124420c506185064afa82dd36b0e49412611880d527c9411e06b941aa07b1f543e681eb0f6d40ee1168f830bc940de7bf83f6a06b1fd496e8f83a71a1b9a7bfd3a511613df609284e09ef7251c49a4f798bb2175c09284da9eef10249604f1583d61712788c32304a93c2603284389e072dc4780c58316d93bfe3cd81af0751255e3f6878112ad3bf63498ddf8c5e377a77dc06f279d3bd61e693109ddf20043bd477d8ffa1df2757d4590ce93a5e10493ca9cbf189ca8f4e0b87020ac2703c64f1bd9380e701830f06223bea701cf0106463c526fdc6170561220e47888829bf302a420e4deb90021dcc6e9c7d90dd9373631a831f2a56095a6cdc78f0ae5311e1578a8b8c1e09ea40ac6a108f9106ea0b82528153013c025805100620054009841b0c7202a4279881494db0b0413d48f3811a12340574815a04a2054785486f830e05d411248158c463dd440a86070c4618147ef886f203522162e081a50b9521be23e847b0522094c429880b0956206c27584e70dea406414882530bae21644a3843d097212dc6fe90232042159c2b285190a2e08943f185eb10de08d42e5486f8f3e1ecc804831f030e1c7c3ae8ffe902b409c7ef848d0d260234148825310a6216c42b88c5104e24fc23380b30d6a153c2c481b30f3e1724811465d80160202054c031002e00540098cb7015220547ba90270c0e188c3028fdf0522094c42b893f10a6090420086f510de406c349848d124e1ac432e8d4290df1bd4148825310a623ac405847d08f6153c25584d1099a002c283843d1b36406241cc30f1fed1196046869308c9205630486070c4610047888efb1dde1bd440a926110a6216c42c921f11d6209c4a387250e46492c3cf87a70eba3c147878f0310723c0419e854f08fa172478481b3011a12340594839864e0bf41c0838f1f663bfa40ac2410c12188c180830f063e0c647808f051e060bec17e834507020e3c77e8eff0c861a5499a8fb2815300c400b8015002602a44bb8f1a8d4f0904479885d12d102a608b86090c46181444286a71b9a1bd408b86070c4618142009055048e0c4440a92ed11e248e46f5844b00b2350c0548010903719042258059085d20564ac88150dea100439287232ada20dc475881b0cc619bc53695551a85205637a811720b60c4441c828b208a09f419b94da8d4f188c3028dd30d4e0a4c145881520d637b4822481585160a4c37a81170c12181c311860512662a2c40a82fd10de0d148324a8b8c12181417d827d10df40dc1939038902b0a2c149881510dd24ce1908e9303762564976923890df1004499886d11e2133c26885070a9e10f423e886e92670e047d98df9068a09ec1609046902b112c02c8d43091a205423e847b0a9e12ac268954112652056831834520791a9e30286231ba61bd408b86090c0e1004623830106420c6c17d82fd102a23344798939099e1344283854f087a11f4437864108960164217867514da350c22e88510d4e423a437c38120c241bc8459085068a0e3c246903b20922a2c3219562902b0e0419b886f102a373c6fc834520d641747d9838f208d37e61c090451f6640e41c790349bd7133c283843d210d311e30286231ba6045c3038839988e206e37a8117099e1344283854f087a11f409e8839103637aca6b908a9bd737ac22590869bd7350c938848d2109374e08b8dcd864637aa442c6f5022e10044428dcd1ba637ae14894ec9ba7100437a8dcd1f12374c6f54ded868a09f26f5c6f5022e23cc4ad84cf0e463a4c283875d1efe10f47be83271f06112c6694dd388021bd46e681172b05373e32194749b9b0c04191832106360bec17e8f891efe3df419b8345071e3ddc7bc82430c860a2c02b86952605372640a8850910b221418883231ef5221637a81170802372414582911eee3dec7c4827d04f6091c19b82c105ce3de443e88850d2a255442886630e45372637a811717a2112c6e484cf0a0e10f47db4dc991e621744ae8f849b671904225867688cb12342324da1868a0bea6cdc44b126532de8128cb192ee425a623d58311e52e76977926093f7057c290499b8fa21f243db48a38e8e473a40cc08d0d26123490b84648df7095c1e388a310ad1be601e80371de91576026815108d3009406643c58abe4c8a130c7f90bc9088631b8091808a095a047ce271b7e023c0488e591bae37d4020830d022a0f14755826105320884429953304a9088671f822107da217c43e82e70bfe1bbc37e826d1d4e015402b805d1b663a5c02381070a220b5c26c930f08722064a89429b8c6a)))) (q (q (ReplayFast.packedGroup 6 0x2c3c1df8b82abbf007415741c5826a07126f6c6090c0a0d146f6801f05fd56fe01b95dea83713cca0d55778c6255da5cec03d1739558e1ff9562a9ff0c6ca7f52518c5e4942ac0c6272b014dd62bf95be89db13b49ba4661808a19822e3c62d0b8d554e31495529d430a1c7504e9386423a4a14dc30f053524ce31689329dfb121477e44d7803e135a919c041246553ae31494eaa9130ddca44468b8f361a2a9ccc23927314b2629992c890870edc421529ba99a4a6a948c31125214a3e1f6928eac1313e4b0455db8256576aaeac22d2ba9574611895d0812318dc04846658c561992adbc03d04a556be02095aea6d700fc9b5558989da5622a50c6292b6d1df61f4877ca0df00fc837548f8b0a523aa11c0d728454fbe0ce93eea72b162c9ca527d8b9a49f252bc63714ad49a601b92689b9f0a2c6e746f9808a1be2a04c3b929414ec611c93b0a70b08ac9c253fd845a5022982c23d27f925b6122896c92d309044b448b78ff222da902c0df2609299e2eb920494af011420a49a194ce268452b83b1136926861d983bf1341299e5238a670772268ab08c3d507ba068c1d5496f8c5225bab07c04f09324e8ab06c6370a020242b05c08b0d2a0a82b04c633089e105ab03c55f08f9581608f8150a8d31d1ca3456038c92192c3f141b785020c0c0db4a6d8c9e29b2a87c6392a1d58063988340abff16c4a2b55fd8bca51bc25a55fb847217baafcc7d90fa61c2499f55f78c26182c34055f580da10e2af9c213041607c2af8c01f02c6135aaf7c69908fd57b62da84deabd7194421d55e98fc21f642ec81670a4a578e0348224abc308dc06d8224a06713fc28290329e9f3d3caf095e30896466aaf0d5e11ea13d3eaf495e11e9d57a6af19186abcf110c84355e59e663bdc7b292d71e3509ae321826a90730c8c41c4ff5861e0c8c7fa55e388a211148dd55e19ec6110c7ab4e839c7e0a141408e82abbf0a0ca9f807aabbb4c648f9827cabb7086410b95d9a83a0bf2aebc5db01be0892aeac5850bc523b648788ecaba71b4c31055d181a651e496e527b8ff249eaae7c0d50d7e12d2ae6c0a10ace11f2048c0450121572e04b82b0ab931f2c3e987b4ab8f1fec3b9546384764934a5385d728c557163c882eb079a0e9c1098352ab8708dc06092c2ab831afc81a55bf8a5648dc48d85e0ab7b08b40e355bb8dee0b9aadcc32306223852adbc44326f9562608b9588ab6b2fac2998beeab67079c9944f039e062dbaad8d4c5082d56be18b8254a91b1fc4a46559f808e018cacf54d1a9a232f2ad6c6df05b556ae2ec85d72636136c304801710fd232e120896925aa25b240dc81b1196216a9bac32126e9383e2ec85db1c1d4d962ed85d91c824d9475c556faade10e2ad4c34506fd569e12b885b25da04daad2c1e728c1568e27987229c1721f4123892705d21a3470555a1808e567e0838086a7ef0d1417d801f1bd938de2ec85db1c6d4de608b84f302794dd60df87ab2835199614882548cc317dc2ff86608cc7060470046618cc24dd420b866327ed19862fb85ff0cc219949bc54dda9ba0952acec93f0d59566e0f485c2aaa7011422695529c6f39749b28e36ab3317642ed8e4326ca3aeaacbc4ef1d75560e0999324aa93190431e8eb92a6717642ed8436a9af0a44aa454b3808a554aa2cc097055d23360f394ec903f207c466543b80ae52ca984c34505f14746027887e9f7f0bec1d543db87b638aa729c5911b9b16746c54821a8b23efa2e3c7a70e39138e37a872287b73b847008e5309c60f6c76d87df0f9a1bb42e3849509263b4c9018ea48b8f1a5401e862b0baa175c410885b10ae209c49f94f70d6a06cc3cf85c723a1208601e862b10410f6e729803d1db618ac24083db036653dc413885b1043094c934828f1b7a05f473d43db8902394c34a803d1db618ac6e683db29ee20844148827243e251442d8fb30d6a49841c0879f06020f5c74743db89c60f6c72951d18d2a022c01e862b1da6474449d8943243e209c1508f152a9d474634a85d50bae1ad42c8859d0b46362a78ac2b501da0b621edcdcd09021a54045803d1db618ac74783db092e4c243cf86b52b06250c129926911820a3ca6b8f1487b7120434a862b07b61ad48e88ed287b71f543e6893b128a487c42e8fb324c20e0418087b507b547462ea85d70b22474464f4dcd8902022c01e8edb1b9a1a5431585d50bae0704a1d86b5257e3b4aa1dc93b128a487c42e8fb3076a4982729c4e325de394a78acdb502fa39c26d8d43b1175138e2718e011dc23b0c2468693011a0ffca998edb0c4a3de4ac18e2b04a60a3c1428db12b2e3c540be8e7c9e2b090437a92591e29565e320938d02fa39ca78ac6250baa175c932879f1e2a3a3a6d8d269048218947bc85d50bb2175c2ed8dc11b4e1bd492c93651b6236dc0f586410b8a1e7c9325593a71a388aac1c5d50bae216c42b88272b0525be228896eab0724fc05986b52afb06cc95f557b83661712934c62b24d155b63158252aaab0c6461455458e6224b2a99c03d1c55547e0c08e18a9db0cb41ee54d7882a4e9622884431d724e346de4e0f9c1e4d947114ee584661fe41fb928d26b9138e7008ed31d86535c2718d8d8f9a1f6c9d244e39ef21f343ed85d70ee63b94764855109c63632772c5d71dca13aca7654d79da63b0c7bc951f1db6) (q (ReplayFast.packedGroup 6 0x54fc0405535802654d27dccfb908963f32babc39b065d5b2e3e987d92d955d562219572aea708acb324d3d8fce34f2b30c7e10fbe1f641ad82252cc23e763f087df024e3e72a00d40108ad442e838830f22155d46328843eae9f037c25e4d398fe21fcc69c56658fe65992ba6c0db00e146de7af91b708964772684c72f0e623422ba5cf5f232e11148db57498b0a165c6a857479ebe465c22891dcae8b194421b46dd8c0a1b72880cffb06224402844d0891e3a112c84e4b53875e0eec1de8b529a5b5d1469697470a6629d2ba2d745159d5d1e29e8d2cae8b2af42988a829a5b2ae429a8a7c8dbb181c36e4cff8d3211ea65accb51a4634dc69693ff19fd5d0e3f98930ae831cc4498573f8fc21f7cb9ec09501260892b9dc04f0189494e3f087df2e3a5b44929573980260054075573782560e4417b573580d210eab4fc72f08525a7c28757338d360abab98c2df28c95cbe2cd8be0ae5b2fec2988bf8aca7586cb29572b813e0892b83d2072e0e00bab94c1cf01995c9e30f84deae4b0bac77a972384260d5aaf8c013003a03328b4c6cf0fc21f7c3ec933f241657c48b457218b7a5302b8fc15306b533962cc858319c95c7634d82acae3723f4459571988ba4732b8bc24d06b54b8e1dd92e2ae2b152ca5f5713940227fc310571184b65252b87c3af170151be214946f0bcd5c363248684a8df51bc9f6570b804210eab84c18b028a0534a555707828a062a177c37705dd5c162de83d10f7124c62e993ef0f1224c2b81c5bf2b915c06b808b2707623062b80c3bb075e2caab7fc35706aa059413d560183560aba425d60110955bee3e987d905e65bec1ad56fdabde128ab7dc21307555be60d183cb05d60e9ab7bc249049a0d52ae9c7d30f960f443db4931920a24c28b4d4ab0449456e36b95d29f5745a47d5915aadeb006c01480ccade716ec9cf56f187822cb2b77d6df18d231c42978c66addb0cb43db41678a46147c0b3843aadd71024202851eadd3093420487070c41288650f8a210c41286650b8a190c415b9e009801d03ae0332b72c36701695b8e0ae837b26150bbe17793e8a0af0c4482b56e1adc2329c2988c9aadc314f429a8c98adbf5b7c29a852d19255b7e645853b19355b76334866f17255b6e0d284deadb3057c2a48524adaf06940f853a984660eec9d456d584b63f9ab69c5930b2a320a2f0c537045a165c2f056ad8a4a5ab428f56d181360abab67d30f0af535a66b48d590e3233726bfcd7f0e3233a2b66d1dd232e110c8db48e1a7de2384a1156cb8af6084c29353ff81ae055c9ff56c98e3630a29ffc4290e6a4ffab63d1412266110c89456c5877e2ceab61c1a50b6a15e2b60c5b727a55afe3f885e6909302ac59745e190921782b5ec2eb24915aee87d845121d15ae60b4835aad6f055c286534da69a179241cc8391fbe0c4482a56b585fe0cc2b59c75d1f9122461f2873511225252b58c7eb0b2a178a9ffd3ff0969579eaf39096ad5f16741df9634ad5b058c26f55e7abce41eab55c4dd0af55aa6109835aad4f15e42b981a9261d4ea62cd93a8ad4b1fe49d4d3a9116d3fd63fa85e69fbb3fd47ee533b812a183430580bd26755a8e2d78578ad432ca41df8c3cad3f081425a54b19e3641ec228909680f752c403d569d8a7a58cab4dc64128315a360228418a24f5a347b24f9d825608927cbd1271f3a3e542428f96ad331e844965697835e069c26f569582d20d62b49c04504a955feabf8852ad233d948f2844b237943d627790f4a3873dbc8d784452385531602294c4aa13542442b568f9276251490f885d243a094ab46d19d088a46f207ad20d01e948be9179494ad1744a479d8445226543ae87490eb088a3cca1a1c88906855a260959660ad0f08ac1df8978ad0b2414456470f8e1e249aa62d4c514ad5a0e01e954f1047208c12956818ee218eab3fc7710d1104d609a8c54839b0e3c19841cb839607ec0e6567d8fa61f2c3db567b864659e2b00c88b2c0159e6282809090871fac42156778afa12a2b3ac3cb019959ce035827ca0a7127420f4fdd9fba0c44829565b812a596ab38d2df06b559be3f89338acdb16cc3da566ba12641ec2278f1aacd306bc1d5566780de09eab2bc06b2cad5996b3183f2ac933c6cb24907aacc732bc3b1451980da146421e566187220bf29a7c13503364d3ab2fd033202d485e0099216acbb0c1c82a565b83aa0312b2cd24f12e9595e1a5827cacab11048435653831205c42925633846658cab28c09503aa0332b27c8af11165252b26c54728cd592e0ae93e90656062ab24c445210d591e28788f5119d58fe5c4963f17095006a0085e6ac8b202c218564392be259c44488b5068607f41f95641872a0ac2b1fc429171958f61169338ac7710a4287563982460beab1bc1ed019546262258451231158d69ae928d116d58ce3fc9413116d58c66108c950e2a324ab17c02501894ce629e93390bcd02d63988762816302d400180b0a6974d2c91e562d80ca4c1ab15d62b077a0ebc626562b987e0edc6304fa197062e5c1d98b809f3f3e842428f9eac5341ec2498f849f57121c7d55627812e03222aec1e90ab958966418c4307663142b11c71b2c431c64656561f808e0322b0ec23703dd586e032843aac331bdc08a82e89d5f3abc20a413f827e585e00680b2ac2b0454add5613972e) (ReplayFast.packedGroup 6 0x3c92786c28528313c1e01c92fa9deb1414279912a9ab7356c78384ef1e19356e28284f31ea52ee614197b6969f1bdc3924469802e11a25a1c6f50e492a065408f4d1e320a147934a81950241dc145903895030a0c14890be94f7045c9d04a77a0fa13cc7ed4a73835e3bd2537c52f1ab5292602b95be89a7134c3e987d90fc21f7c97597c10fa61f2c3da810102122d3c9fc80c109a61f4c3ec87e10fbe4bac167967d079a0eb436686cb017e02e4053857d0b66127431d8a6f1e9e2ee4539948928ce09e4bce8a4914f62ac45418a7d14ee269253dc3ad065a0c9c5a1978f0c422a0c53e8a779a5a523453c4a738fc21f7c3ec854d09ae486c09481b094df1b3c20297452bd6008400f81b122d129265378a8114f6292453b92c914e5135ea19854c89a704245a797bd017e02e406081010fa61f2c3ec8d0909a61a2432486850c161834b3e87b5079a4642269d5c71a1204245a780b901824fe4080967d05a65f0436a83cd0fa61f2c3ec87b50b66127431d84d709a657e4a3381912f3a5ec4b8955f98daa1f6419394672f3a5e3cb8944d78fc21f642a6921b02be06c4016802b09ae3ed2ae3cd09169e02fc05c80c1021204043e987cb0fb259f41e682d30db20b24ae386890d0a182c30687b5232316ccbe4877123225c1c9038070a3231f843ef9191260d571e1e68b4f0172030408481010db21f843e987df0f961ed42d9849d0c763d3c26995eb232314648c84d098db60b4a5a7cd090fa61f643f087df25d62d3c36786cb254e1b3408481012bf25dfcb6595c6abf334243e987d90fc21f7c97582cf0d9a5aacb3e83d12be209ec05383ad079a1f2c3da857d288e2ee25a7d6ab1a120b3c3e987d90fc21f7c9758109020252fcb9094c12f2e5bd42be85af27f659f45a785452efe5e7419396812bf12d3eb3e83cd0fa61f643f087df25d65e9a5a1cb5b16865b545a757a7814e0eb45dc86cd2be209eca234bb997b62f0458b97a917715aae68486cf0fa61f643f087df25d659f41e895f12bd627869fd8f4e938f0ec4bd349c59ebe0a44849499593a627744f0853913a627744e3899520522712684c7cb0fb25aac68497c986fa1ddab96cf5f21260a0c86555e9ae5a14d429e8bf69a130b4c16496ab1a12574caf45741a88e2e12af4d3fb0d121b6c3ec95f12bd659f47a79467075a57a4a23973f97b64d145e855e9a88e57a2b55cd0905a61b5436c86db254e5aaab82d7c52f955b9e5c8932d17055aae08481010fa61f2cb65973f03164c9c0af95d30f6a170cb558330ad971f843ef95c92dce0df40ba854d044a5b2c0eb85c29a13042408087cb0d725c14a4d85f327f614a42be85af2f920b4c36a86db05924a5cbcb96f52cfa0eb41e68b852e7e151c2a5979d0d125d049a4815d1a125f3495097cfaf9e0a4c14390ceaf9f450414590b0af9b35246808b591a3219acbd25741acfa0c9cba057c5af9a5f1478d57cd850e0a3481f57cba16241941418f3aae835e3c31d8fb49a1334246904bd5979a2f6c5cc8bc1179e2ee45d78bd50fe60f9cba046d38da64a5cba757c98f9604242f9949b27f6040416986d90db65b9c7a797c78a961a22be2c2811e515e4e8948f3b08a24502af4cbc117a22f5c9ad8b1689a71b6c36c8405086e57acbc98021003e57a47da967d09a60f340d857c397a22f5c2cb8b16af830df4bbf57138db25c4abdfcbdb17a214e45eb57bd85920b4aa23d7bb288d5cfe0c0816f02965cfab73c7e10fbe1464af596e704495eeebdd828b052240fabddd0970506433ab5dd6bb1e655ee67a3917108a2454abdbc05700fd5ed6318862521395ece3e587d90eed01fe01b807f04a92ac6903819295472ac4555853315455d8e1269762aec300fc6af57438086141497d55378dea1c7aa15c7072ec1359e31882549abf1a54045942b015d353602095369a8f016402b90c49a270d9c93d4d0987c2359c6848d4d1a8e357cba18d1294ab0ec452a57b186565e3abd7c4ef01215eb6bd68c4e9eff1fdc7bf93b4ae1308ec08697772e115eb659783b118815eae3e9810d1d2e0364b9997a0af531fccbd3c19916895e96115975aad971f8490d85632d955e8e0c5819102be1532bd0c3cd07515e7e1d88c42af3b1f843ef979b8252136abccc72f2cc930de3978c36af2f006401380cc9feb3fd43348f82af2b19a437357058fa61f2cb8257938fb219440b39744a05740ac2779014af23066c2c295bcaf1f1f4c3ec8708af1b1fdc1fb54c58c6e5312bc5c7f70dc95e26a099288af0f4acc15f539d8fea4e72bc2c2330ff2179cbc1d28d27595e0642381c2aef75dec59d577f8f961f643ba577d88d612f2bbdc3b118915de605c80bf241158069a3960126215dde105821b02195cfe0c5973f029a0332aa9c4f92aa55dd6397850a9f3b3e7417f5773847a1f2c2a39224a3270bec30e9206a323089400f81b0814b084c10d80a5240d0806100838a9f5b0cc430482fe89173eb48c8848b092a12448c9577180ba09b23d7c6ab0f5d2d5e1da83b716ad5dbe2d893d29a7b1fcc69e576d808e031a498c58712615dae2a3818eaed31d6c8a05767a27a1d748ee57658466179abb1cf9d005d4ea63fc93a881eb03d42f25761825e137abafc14b262d5c8e1759723074d5d761df975b8e620d9cb32566f846259bab1ec7f12c795d6610485f2aa7f))) (q (ReplayFast.packedGroup 6 0x19fc33e92a890e7007423e41fb90e64acc44d88ab071a07ec9d9537391ce21e2964c23d0a9605064019224827718dc278811729dd00160a0800502754a6e3268684a3d354ec127503b8fea40ea589c3b3162546be807844320312ede58a8bcb07722eda8a7c50526f5451e11d814b295207ba750c0351d413a4e3168e92926700ec49951358afe4b22898c637235d34f63f88d3ca1c31e44bd04d398fde34e286fc78f2d4542d636493eca00b00e4b044665806e19927a9c6312b6d0bbe3a082ee9e871e3cb604d5f8e8e5a5267dc6592ccd29ee1e793e2907b091cac844d3822e20f215dc3e7057502a626987e10fa61f7c3ec8a7b2f6602a4975868881531f4c05487cb0fbe134c53d823b1abe4a6cbd987d9293633ecaf594671e6332d489e8f312089357e3e987cb0fb252243db4cfb8db61b3c1694a7b9e8629ec37497c694f71f6407680a909a6041c081810b1e864fe43e5939f0b5e020c7a992bd0a8e5e743f087df02e608940bf80852efe51443cf8cfb0112028404f929926e657ac6828d5f14f53d0e3ec84d30152042c0418f53257a05fc08190050846134c054810302161f6408380831ea64af40bf87e10fbe05cc11280850fa61f2cae987b519f602840d684a30b8534168358f4299f71f4c3e587b706620f347ce861d2ec52ebe5d78d0506d20dc467d50a5abd25cfa682cd0506ca348a802c609066a0cc41e68f9c9e633cc4147828920813cc684e828121a5357e6af86251e61357e897862f1abd3e6e8a090b1050a419253dd0e1226a40148a3914f226242d412283fd00ba010c2828a7b29413cc67cc90dd2ec244a26afcf9b21be5d848974d4fa28634b67cc8493225134263f885e295471ab49278410932b0694a5c46d9a19e0a0484b44d386fa1f4c3e587b7079a0eb436c86d1214a57242be86cd01521b3c1ae879f01da1f843ef86b90fb2134c0c483772ca652fc9758995090216cc5518cb5adbe29be5378c70954750cc6848aa30cde357c8f44aa3996a31b24cac7e101521f4c0b887df0476040c11286d90fb24bac0c494bf0d9e1b34b2995d30da257242be899521ae0d746a78085083e2a8c2e14d09994e58d462f46d99a1202a4af595c90fa61f7c3e587d90f6e0eb436c804b03120df41bb9467253634b49fc841e9a5b34b40544d4fae3a50ca696cd4f009615f4076841f0902127479897092dbe5b2a537cd2d0a7229ba6a7c6490c721a1236cc6d905a534b66a98d570a66353a36cc7d30f961edc19395d3015257244ca80ed0fb21b64083810b2f7a3cc40c4817106fa594c344863b1a5a1f843ef80dd044a1f2ca4d8aa3274534b68ef92b92e112a8e6968aa2a7471f4c3ec85c32f3a1c24bd34aa3a8c6158c7f58aa2a1ff30d412d8c0e9f9b126c9d14d5faf6a3f3484e90ff007a357abd8c29510cb219445757ab8d3211dabd4cc512f3e2cc2bd3c5b30946101caf780271f695e3e1428fc8af175e2c8c3844723355e2e226844123755dee09581b0abd70194af5571da126432c14291dcae2705c41125709a126432c7e290f723ba18ac1429682addb45ec85d828520e555ae618825b18154dce36b95272e9d49de85c9071050a45c286bc06322d1243e2d3890f117943562c7859b1b15410e050856d03613f8631b80452ad5347e27785051fc109be02e826e9a3b41ec860828523352f5631980430a0a4dcc39344d3820e02a605484d32eee4c2c26997770152265411d818c932b1f4c3e596ec8153134c93b86e90da21b3c36686b90fb23474bbf8995047e4fe4a6085af021a15f4bbb80db2e6a45a4bd583590a8e02a47898bd4932b134c93b86e91a3a5dfc36886cf0d9a1f64bbb823b2ebe0434bd580db2e6a135c8b484091e262654b844d1d89a649dc37486d10d9e1b3435c95c90afa347411f93f90b5e0434bd580db2e6a45a4b8a854706ee02a4a238bd48153435c20f841d002e1824054930f23ae46d42258f5c9a3b49dc36886e906ba57241bb86530a52511c2be94329a1708fc9614cb59dca32d468d8d0b1a3a4b2468f4f2d9e5a410c148828321a9194e3298278a66b42ec7a4828320e51a5e34b933512d94e3e3fa938f0dc92ebe5e08bdb06ce2ebab6ac2eb268d5b2e63693ab189d435e08692c321ae3d3ab55cc4f24f631b2951cbc124f62f5a86bc0db2bd501fe315844b00b201fa835cc5106ca30ca822cb83172a0d9c5bf4f4397ce2f0c1b38bb09e630b141694f239e6241ac8228f229e633d0c82282811e613d0e7a1828321694116146828720893cae7b38f2b050a3c72852c7d30f965c741e687b6a00343449518f649edf400486b90a505063dba800d0011e460a14798500185224002b3ed777261557e6bbd8c5a92a7254c9d955c7846608b458a55bf970658cc5c8548d89fe10626c9c66f0cda364a4a9c9532f1550d662a8b3507623112a19cb831dca2e42796cf2d1e3e0a147b5527789a649dc1695043a1420a2c821527781ba49da9d0d20726914dee1108637008a50d2997c63326f54006822828b21493ff67fe84ef20013d061b88369185d3cbe08b84f1265d3c9611093f514ad3c8619a834506653c5e27792fa9e275f3c7928f211e260a2478b4f259e4a0a3c1408f2e9e4b3c947a051af8c5e18a485251918c5618c431b91aea2d3194c13d507da13212148464f538ca60b2413d4f25850a) (q (ReplayFast.packedGroup 6 0x185c14082ad0c6a093c725885310b2251c755984d1dc63022c26c3b306ce1c7a755c3eb185e0ec40a58b2885330fac1808c2d16fe0fac1f495111d4e045c6df82991c3d30b61f583e92a223a9c08b8dbf1c3e30b414cc2991d5613a45ce8eb0985b0fac1f495111d4e100470f8e3f1b7e00f4ab3811704860fb412788531012098c5bd4c07985a38fc1f483ed180d30b61f483eb1859612e01d81bb0165612631895751ea5611e1f48fc12a023a6c2468dd6b08b190c33a584387d20fac19482f6b0830124b0281d3247d4ffe0ae83eb0fc64ffc95e55db82ba0fac3a38d5f0fc64ffe1ad8377073e576a99cc6c927fd0d0e29e87f10cde0da412d80b52672257c0fe8342b07f1a5435a583d96c635dc2ce8d70b07750a4a7b58398bb2176c0d658378c9e1a12c1ad4cf1db54dc6277936b26e22d0aa6ec63529ba2d0ac19c11709e6134637a84d0a82f126402780c69b6718ac1489269282e36caabfd57f04a54a36a4b928d2f19517e2c49236920b162ca2f48f7920a23da957c22d255d06b63268436835306b40d457f7808e5fdac18c235031917be11f85eeb02f605c260582f8b5e4ef2c16c425253160ae0d7879b074d60a63269526b04f126c94b41a9835200bac12c37d03215f263fd97c8b0471b3cb8658218d0e1bb2c0fc5210a3e086c3ec84c0b03b08f42fa5439a8720fca748ce910c41606e1e885c2b03312ec25e87d9302f086c29353eb835e4faabacc4230945437e3ff85af2eb2437a3c9c7930f2e1882c0ac6cf10c5604e31a84eb0f560c7c5a1581181be13026c5c5471b151cfe325873f0c41603e288855f2c0e185c26c4803858233ea2f6c8030bd960363ff949ab0171ffc2f65809a6464edcae5490d88c22434476580789324feac02c6cf300720043765801809e414abffc8050dd95ff625c9734aacb0a3cab2481990321c6c93057fb81320322231c5d30b9e118abfcc1e928c123b62e785cd2fe113362e785d10dea13322d3c5cf0ba21bd427585a711da13322d3c5cf0b9a1e9c27585a6afef026401757f5812a48fabf9c01f261d23fe2e785d109de1bd447f8974afe31e9c2d348ffa7061332464c8ff11915fbe049809910c511862e985cf0d261182216c5d30ba210b2bf6c04b010d5fae14795ae88c70234231490d918a2432bf4c8050bd95f9e32695270d0e1cec8d657e5900a4bd237ec6fd05cd5f8e2b184df09b61cfca3357e181064c2abefc69308cd5f7635f859720755f6e2a4905aad4b1ea431686aea6e7035c9b94697848a1a5a425c2332d49044e0898111022a212abecc3eb0e7a1f8a40ac0a310295f4e03797d2afaf08f42f757d58cfe19f431051f38032009c0645051a3e609fa7f9d05106460c3c7f957d38cb210ea96ad2d504ad14963a18524a8e70e5ca3950519fb60c4482854e18c1e181c3434d69a83a0be256bcd692d92334c38a8d56946f18d4a704a35946a2ad456b8719146d28d6b648ab30e2a28d2b64c7132d915f4638186ff0fc55f3e6bb8ce10e2a35d26b5cd431ad610a46b657cd8c9e09f29c5c79107553a0606b938a9cff3a0473f8224915b4ab445683eeaf971fdcbc4c2332f115f1e39c87370c41528e11794a2a28b4514277912ca95b1cf41bd94acaf830df434457bd86f64af2918c8f324621192a51d4a301f5525e3fa9496a7971fec3da4e4f8f861b9a056c7fd0d9e4f2cbde80ad0b7e1bb4706d4cf095102b636787fd0dda037cbde92052796101436788630bb61ff436f80ed0c9a549c0568e4f1c193a46013847c9c9f48fca54861b2271383611b8e911c1a07c472787b49d2358743db8e4f8f1a44e2706c7b103b21f8c28e8224815b543c3cf81b30fae553471387b50f6e07ac727808f007a022c0568829104e251442d8e0d0c5a3a42706c9691c195ef608393cb81be1b3c4318237021a570c9e585db0d9e5f043fe86ed0ffa542cbde53cb8fa21ff49e587b4af831ff48f687e30f1e4a5abdec0a70fae023c0f481e70f71441e883830f20cd5ede053808e8a37146c036843ca0b71cec29249178c66245c37b905aad5b013c9bf41678c0a18240b396ad09be007c21d57b5989e0dc46385433a8662f42bd0c4372e8a5e5632a87e2ade7181c23f56958a6a5a52b6fc8030a9617c2ac8c14902860fb49b0822503424f825d4c669175108e6ac885bb04721754b6f979501ba5bcc08696710f9617bc0bf817303e2520c0d094a92f425e9e12482ccaf433f0415886070846129abcec0190042021abcad43d05b55d8e7e082cca817502c1ad5595ab2a2f72bb0c5bb2bf55cfe302887eae1701a421c5709876e0ef468656dfa87a0b4ab65c22f07e921c636082bf10e250863f79794a6e71b24a109373057d25ce2e983e70d9225cc15f56958d7e1fbc33486e71296254447c9694ad83528c07c56a382ba062a8d7d1af20495a56473969eace3101c201849eaccf315461083af1889598e3348762ac131854b8555e98e5e14d4b1d5595ab2a2e82ae9c08700be019426055958e2a2f6aac8d43d01820b6a8c9c24d02b205748c9553b886e10f40348862a9433064aca8c2aa9130194043543397e619a45f854138e5e4fb6b3183f686831a7423b4201915e22ac445889904020d029f1c7d30f8e1bb29d9c65b0dd93fd63f78ff4a74705a4a34923519f659c29bdc7f304664a2429e94129137) (ReplayFast.packedGroup 6 0x1a4ca4982569f9f021c5004fbd8c6e4212662c01b090261fa5a9ccc516a53ec67e78fbd231e12347d84fbd890a3ef2869c0370c6255d41294fbd89263ef2500c403080a5d2c5004dd785d60d541a987d11bad4106869828321390a2e148828b2081624e18792fab12318dc1294a298d821afc51484c315115bae394872f2dd62a3ac47c7d10f8e1ddabb8c6472ee1623652288a3157d622e0148619055e50baa3cc58111c14e5620284072e9d292e11894790bc9246e0af8a4a8bc7167411687eb0a564e5448d85e2b113100c20396f52531621e202840730dd62162d793fcb107030425158818806101c06085bf094d61fe01480c894f30d3413e4a4b880a10242a385209487101c2048a4b27d629e24f8ca4311462ae24c8c40713e1261e4c388a3132161f6335903a9f071fc42ef853d13112b4e7c185de959f61f456787f515a561f63f787f1159961ee24291c8b0f3267c45189aaa7fb101c2048d9aa73b1afc9ce4843a7fa210c36358778052100c00d8407018a12827fac53d1fe95b7e11e96deab8320cc07b54b78cd65702261c6db09854b3621492cd0a6252da261c405080e03a42615875a3ce13bc8d25873881214dc29d852d159e51b455c58718c3a182c30c8613143161be36784ba8f7b03a43de586d846a052c0f9425f85d6097a9b8c63326e161ae51e88a3154961a69fd952f03e1619e1bd9448839b073419a5865972e2e5438a8b7cb0c708d4a414cc5877e2d1a5a9cb4716a63312b6bc2352dad5efebdf986317f614ec5f758638a7a14dc5f95861802e00540ec81b0b0bf51b496f935e9fab0c7c190830b1fa961763f1856b1ff9616e29e8ceeb0b3549cc2bc5470be96156c288358b0a75abc58b58518caa1d1ca9343438e620d0ac27d23f03e161368cb850520414d361168585269953e6a7c9298a80314f4337940096db16042cd859316d9611e2d9847eaf9f028423f57bd8caa1ceca9357a78b32164c5fa55eb8d9e57aa0a0c23f028156c631b95b09ff33f8c1878ff8ae57157c2e255fb83d257eab93c8c72d7f04bc91a5191890a44da898c31709f652ca841c7d90f961dea840d1912262420c3129080ab630114ad85453846a56440c75007a8a613f427c9006ad730fb407080a10449343e1e08d0e97f314e42958bf882c7058c291566389ce44aa80ac4f7202956160f58150aacf1cec291555b811a02baa7ec043082953e606f80d908f50ba637b82e889a713a426943c387060f0c15154b38c6e52ca6fccdf9083d537e06f9814a8db057c39d85490a455196327896ea84b41c49e0c28d1e8d4ed62df84a8a5d308c4b5f4ae99df651fa4b7c15d2ce524a69748004918f1d1cb5c482188a220844b7489d8abe50aa1dbc3b705be51b444e946489930164320840100661894122808b0d2a24a442788c700221324a78484990922ba29d7c69d0aca11f28f4c67f2f8d41be05186a1055d3ff6be884de9deb0e041ec4ee38dea28da5cec32317393afe2af84de9d630c3c18f83231fe13aae39e97bc9d4f14bc3b14e9ba75e03da743c2eb26bd39be39785352cc539661d893b496a31b3c21a84c0968f2d1c5a98b5716a1393e27f906e8613537c184921f10a64982483c0432b0923962ec94248967507417f41ff88ba1e240ce93ef0ab6241c0ff88e50965392e37a811729f92a2e163827a81fb0b04545812081ef03dc0ff80fc9c3f1fbc45788b112c2253472787629beb083c10e818c9baf084c1d34dbf8fda066c2c88b448fd3160422e855b8bca246c2ad47af8fd21eba6cec27904ee183caef4d7f8556026cb954c2d86e24a22603c6c10fea3e0ca4b45618ac21362602cef51ff9300ebe796c91afd2e6ea1588a293e3100c94c46fd823a1bf24f5d19b092647924f3c7d921ae0d62340c4871d7d0f7e64183b318850b9ea15832e85c704b4b93943085c3124c84c4299a3be471c2468fc484cb183c303868084c7092cbd3425f8e7a0d5a12ec2ed06a507eea1881ee83870ce45cd41199c3e0fac60381190386559c01e825f1bea07ec72c8323185a305a0fdce3f07d60c340fd825d182d097e70f81c3007a559c08c8c071c7e0fa41f5946b1cb207ec12e830f182d097612182e105be096c13189eb23d107ee1f583ed18060b7c60241c38232301c1f48dd71b7e023ca808e591c960e0ca7c8e8682330c046038e1f1b3a38fc1ef83eb07da0a6472c825f180a30bc0fd8dd7011e54040998e4b07060e1c15b8e87065a079c7378b29050218d437b822b04a2070c429884110fa204408c82e683f70c0470f81fb24c23ac20fdd56707d6097c61783ed180a0a6472c8301180e387c1f4885310ae231449f825d022a37d41328e4b1f820ab474d8eb10d1a611c318846527825f7c358904707661e040fd426587d6097c14c8e59180e387c71f83831d0e0cb4737828116fd09764298e1f007a559c1f5825f13e20fb46028e3f0486202412e8b7e84bf0a6472c8301180e387c71f83ed05c20ce473782651d0e0cb46fa808f0082559c4b4885304be279c12d89ba84bf38fc12183ed1012098c12f8b7a84cb301c17182e11c3e0fa41f683831c963f04a8082ad1d363ac46eb868d07fe611c3189261007a4f04429885d0766099460442998602301c70f8e3f04860fa41f583ed2a2236fc753803d08020a646fa83290656556c7378e870dde))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa43c085cf31621f9c2508a75125e23f4473969f09611b0e08d8403080a461c5388557885212c648d8aa48237101c20188f7231623dc53a98b1156a1024203819d14a24fac5548aad0b06177c48c8903278e1e042ab811b0b9e1f9c2509873125a1b14361897f0e5a0fe4388870b124e213c45c88f1082212c426748f7955a29d4c588ab50812101c0ce8a5127d62aa42c185df0b9e1f9c48c8781094261cc49686c50d8612b447b89fd046662c43f3872d12fe0fe4388870b124e22e42088419007250044ea48f7880610148c348178e221c2c9a547c5880a101c204854d303229aa2efc7f10bbd1e1e20184070812462c27791c4805b068c30e802d079e29ecc3682fa8e5b264424080290036033453a819d141e1cb43e28cc5020e280420284072e9e10247a185bd03da07a43c387910f6e1fa63e484d68f0f294c3c38a4e8f8b283cc5887130e5a283c240819d0052006c2028407081229649f585c9159626440f4878715425d3c0644787880e102422e901b09e64712396ca0f31621cb43898a248e5b1cb42408403080e122c3dd83cf2de91cb64fb819d941e62c4389819c8dcb132447b945e833b0674512455b8e2662c20cec19d310a4ff42be855b14ea187430586190c2627f41d8932d1431156e0ce93fd0afa10245339885316226c44cb87f1157a29d42ef891d12c22694337855a8ccf13ccc57455bb0f21d8a0cec19d03fe28240ce81ff27366222250d8b1080a10242ad42bd9f5e13bc7e141ff8806101c2dc98a90941067650a81ff033a61c44fe84cb14ea4d7448c89030cce4fbcc4382bc8ccf132cc588a75080a10245469135151e228c3338a38899715fc2c08a8c857b62c453a8a99226a1b920ced8b1057a12040ce83810806101c24f84a30afa626c2df80a713fa1fcc52a8b44857b283c2018407057a16fc24f42bd8afe62c489a8a75080a102415e89ab1146267c33389fc857b29d468941ff943a07fc50a83e30f120af456798b1155a132c55698b1080657dc53e866909de466a265c5cf146227c449788a9120a1204c4d96708993131cb5b42bd959e62c453a82bd09924e5426586bf153244d42bf89fd0dcb28ec333c3671dc9132e2658a0e8ab71cbc398986a89972b3c3c485cf07c662c453a91350afe177c48c892d0e62132c33589c2899729d456944c98f12173c1f198b1131e44d42bf89870e62132449689191f05132635f86c1131a130c4c242bd833a1e242e783e3316229d4118949712320af4397937509910af653a94971232173cc58840508120af455288a3147a1cc4264c92d0d7e1b04c4c8a98857b29d4a4b8919120608c42e784810f3e15fc2ad855909960af44c084c90e6224b435f86c11536130c51644c994ea525c48f894d12320fe43c3892d0dca40d439686930cce499215eca75292e249448c8231080a102415e8787125a1ca42938153109a034c06a84c88f0f1afc36084c99476130c4ec42bd94ea08c44fe8367251907fe56783e331621014204893103fe2a345498a9714522a444c591350b9a15fc3c492dd153e2a3a0ffd8b1080a101c20481ff153a0af45578acd158e44d4c0c8aba857b07fc54e84c3159e0f8cc5882bd0b9e1e2426489f114621f144a6942114f913263c485cf09862b3c1f198b114ea101420385810bbe2484264989f125d1326397873113b2205c4c342bd87c662c453a8403080a101c2048aa9158628bc51f89930b2617342ef80d3180e1b0411895d11232247c9c792b3125a20c42468493057a1e1c07d9185099246320ffc9fd159e29d43f481ff15522b0c56389930b26177c1199471123e4e3c41894369a2740a44fe4a3f880a10243978731147d24c69ca8a9d0ba62b3c1f198b1080a10244fe8931151a2a4c54b8a29152244d4119857f0f122a3c93e8a9f91462464aa28a38926327f49ca8a9d159e1fa450a81ff926216040ff493187c662c44f8893115591fa63e086bf159a2b1c119819d0fd12a76c588a99153e2a7489a857f1476344c4fe588b8986622aa1bc48d286d62c630e860b0c32184c51058ad829662b2c57c403081214148ca58ad8812407ac55c429236962a6014801b27364fe406258a786e24deaaf4c66f06d259ba258c91911be247447c95e9085208142584a27880a10243978a26a8df1b24a37589786ce4deac46c3712d5d61e61b889fc93e31014204872f0e6227c251dc405081228ec4518a9a930f10142048986944f1cc4c4649d9880a102451388a31459270e202840913b2228c4e14abd880a1024397873130f12ade53a8fb0947f2adc4518a3e95070d84b884a75b12e29d455e8a829567100c20281071e9d2a0e5418ab2b14b0efc6df4a5594aa26c2b31c4f92cc5628e11a81ef3143084c0c7589f8d7212eac4ec7ed29452ace5598a7cb0e70f844fe4abd8a6214ac5384ab9885242d2559d873155928c635f86c1153e130c5184a8395722a0c296853515652a0e538852f25922a0a55cc529312a29d6c4e8ab9154a29d429d92c915796276552853714e95e464239790b13726c42df8a92b133130c5154ab3a5922aca771c03d1dc5625e2949895880a10244fd587f89461722b49c2190fc5524e31b969286ab1cf41aa540f83460e8a7d8ca010046100c00d8407010e041c2518fb1141103ce0e5822901e5463e120803d011a503a842c2410c62) (ReplayFast.packedGroup 6 0x41ca87929914091b663fb82491f36092436c47f78492196c7cd8289051e40fa3efc0d5294507fe0ff8a5a860b415483283051fbd071616d81c5131627944bf860b0fbe27e44cc8a23142e16749d547df93ca037413187df07da1fda4bfc3ad12fe16d44ca47f7818208dc2da87f6931707142d989e501ba098c05484ad0fa61f7c3e583ed0f720f4c06082370fef0694c27810c838b279430588df0492262c0538107018225fc0e286831e5a1fdc32d8a5d14ca268c53197dd14bd1a0e4c78ac10d0626ba4c7c98f135a15fc4d3498f8b0a165c55341c593ca25fc06e82630c1615f42e280a9038a1fde50d860b0fee4eac560898d135d07163058a65134629845318a5f1466066c3fa81c49317009c30d89e511be11fc251860d003221fa48dc3b313e91a0e2c58aaa8c17279446f860d004e186c305868312364fe411f80dd04c61f2c9cf93b90afa16b44bf847f1312043405389f9131626cc56a8dbf1589262e3fb898b136a2b244c6c19b1689262e4cc8dbf14252626083975892ff0eb44bf898793f226164cc83b113e92606117978c92ff093412583a3074a08543e982629237279430586830c1a1854342891a926316b423f491b91be58243068249003221fcbce8f4f288e2722341c8df0c1a009c30d82490496006416786d1100a50f416680c5041a17cc2d6847f10fe128a305c9e5140a182c46f8682920b0eccb6546838c3618348f9802708f60064c16460b8c36237c013847b059e037413187cb0fa623c4bcb81072ede4e6ca4d860b0d0623de50d86ab14451a0e30682490c2a3dbc79187710d05182e30d802708f627444ed860b2e3123c611f810d28a24a6246fc0e90db6098a372c7350dc9225683a830f2219213e2cd93aa895b06bc25646d58daa0b3240bc7f329451f1600d823b02924f84a5580b702191f0e33581fe8f33006c44d92ea896b10a446f88f5096a1f0cb1d479585e20eaa3c3c7f101691cb600d8107228d1c5e2888efa8e23010c31994fe8e170e9c1d1869f28b107fe11986bf03fd1b1616082d28d8707a433bc09927cd199e9a295b48c3b35945af85911ab9186636889e68c27190c31582850ced182e4e689df0d56278a2abc7d90f961dca2a9d74b0aae154c2208f568bbf167493d457580361e543cc97d48ab70c3c51b45579ea2154e224844f230d132e27c84e7234113262c585a30b2e3652261c3b9199d12c629896ec895f3e8c8b781bd201112b6126824b0f360eaa250c0e901be0b4222fc57b0aea1e3c2e541ff8fee40da00dc60b0c26006c30e861903fe286200dc01b13f9101e41884068857096c858401b803629d420244098b2649ea203c8b107dd10163fc97888807152ca56425f8e6a132200dc25f003629d430e860b0c32184c7d8854b1431097e4fe835d003629d412f8403075a26f4507836b06ca27b44f9873d066a5c940a589f72052267212fc9fd06ba006c53a89bd141e28941b583650b2a27b44f9932d02ba097c1d989f6880727f453a978483ff4b2400d419d91ce508a0aac7fb0ee9046ea3d928481e7225442a402daf065262014c80105ad008e39e835880370554396819d080a101c20480290036293454984af27d6132c2e1802302be149c3e480f2803700a400d811b134a07fc0168a7e83ff4e5453586bf3162055453e819d148629c42c5987d1395046e00d802d2bee100c2038ab3094503ce07987910f6900b60aa8405081200b43ec84d7156d00b607987fd03fd00a600d80f33102006c11b815501e61cb40ce98b114ea00a430c8a4d152612bc53483e9285e068cc4584cb1512177c48e88f9055e037490d854d151e046cb7584290a15006e0aa872d316229d4202840900363ec42a684d711461ca40168a9314d2262c51c95e9139d00b6079819d0b7e00b44fb401b80361cb4504402382aa29d4204854d0236479a00dc15514ea008c00d842b0a9a3f3a215d89530ee15f421595f702aa62c40118403003610140438f4f0f8a29f44c48a7f296e272a215c4050812057c29387d90f9207fe30586133041055648d80f30e5a101420481ff151e046c0aa8a89315629a20aac0f303fe1cb408d9887152e29a4c5884090cd257dc8eb411b8e5a2a348fc84ae81e710ac2048407033a29649f58acb01e6055455f84c709421014c55811a82ab10ac0aa891b15a110ae2ad80f287f316547724155b1621fc42ee84a10ba603cc0ce8a750806101420384090e261c6438b870d146a296451393eb159615fc2ef891d124223e43c3845f02aa29141f283f909de154c8c384ad125d0fe62048407033a29649f580f323aa62bcc5685c482ab10242038a5927d62b2c53a83f9080a228c1758abf098e46d428691130856055441e44af8e5a06742038409149a4fac54844a1823603cc53a8403080a1284c4395f71e9e5b340bf8667235d128607998b10e262a8208dc0f331621c4c54240f3833a62c420384090942294455a93eb0fce2aa42e7878130e603cc54c84c3310e28ac55786c1244219a453840f394e21b0c203860b0c26101407991b108861a1c8e540f38d8662c455a8409080e067452893eb1552046c3968a8d12fe0fe4202845f0e221c2c2ab91b50aa246e42dd89a909621afc36286c9095e2abc493881714560b3c45c89fd131e10649b583bf007203ca258d8730812101c0ce8a5127d6)) (q (ReplayFast.packedGroup 6 0xb4c4fc801907a62664256822b14260fbc4d888b28c17093412489ef0c1626ca4dac02700320f624d7c9af136926f614291e4936b071412d824d049227bc4d9d33d13d2009c1d681c5056a0d741bd82d313f2287c00c87f307a626641f884ad1166284c4d8c847057e28324d7c1c504b6182e30589ee935b183430a868480fb18bc03e483d822a1bdc41e49ab815207fa0a9c153094526a671f8e310512385a4d3c2172d2524163f689048f870dc43e144cb89ee132a4d2c7312bd126863f78e6e933b18acab249958a624ce23cac1a70f29264e022989093231fe4bb245618e0615824c7c0e716a1262e01e8962930f18cc72749858c565faa4c1c15b2fc125fe04c941684bb058412e496b879a5b5248dc09728e523c6091984291c3006c15a81c526c103d611880f48da71b4cc0848df8d36494a448c53128dd20462e888908fef18c4b474783848a558a36cc5a121a901fe148807e87cf0ebc5ab42bf84564b8a15bc7f32dc9054e25485b508fd00ae85482831e6500660158027075a288c00c89f90fee4eaa00cc01b004e187c306861b0c2a006450b943d28ae57fc50281ed084a1b62015c027075a07144d19721015a27e450b8a0b04664eb43fc86c901ae22cc15c892104b627bc2f3824d0492231c5088a170c3e183430d86150a661e0a013c02b02a6262c01380ad1345009e01581530c360f9c013847b1e860afc0e28a051416284ca3c82b687cf268c015898b0ffa054c94e85bf004e186c05680c108fe129215bd39b142d054e4cc82b70056054c9fc979707cd1b66748929887cf006c01593f9140a187c306861b0c2a0f9c46f8a0b1d22037c47843e7940a0934125802b268e27d40e288df1426163c470415382a6260a15fc24d049600ac9a389f482a70934125802b268e27d415f896b13f21b6415b819b0b9e071411480d307ce054c4088207123622ac43c889f13de5b2c1f792850f7e0ce44bd4153849a09240a9897f13de0d4c1ae83ef11660ddc4238a0d25c627a24bfc157142208f4c2b496b856e00ac3ff982f1425246e0e280d307ce0934124881111565b2c1f787f306ba0d5450f48df8ffe504236cc6d9076227e236cc24d049600ac9a38985148d0afe78a81c485734eb495a82be856f0adc126824b00564d1c4c342b7942e2664116824d049600ac9a389f503321b6446f824d049600ac9a389f5209e0e240e2824920720adc15c891b13de27e42e681c507ce093412487f9275a22cc4558207132a24b248dc97f0389237e50b8999045a237c12490b88b0b16144b548df838a237c1268249118e28444fc89b905020a144c78a1f0a665e6246fc97f13dd1b66126824b00564d1c0e282b5049227e450b89b905a20b4c4c287f9214e1b6412d88ab13de4acc4639047133e481450547839d562882015c9b91346264c46f802b03662684511898b13f227d44c8938504561e0c0cc94c1116615f42d68847115228340e38a1309e61562015ca2311be246c4c989a30056116c46f81c5056a27e44fa82d313321fb4a6f943d0db2282c45586c901ae2674bc3491b923627e24d1c1c5056a0b424c9c9f90056237c0e282b5144626e44fa82d1140a0ecc1249173217241c424682831f46041c7a3402b9346264c46f89f9144626644fa83b3049a09240e289b9134a096c4f788c714220ad4169801b0c3e00ac306861b0c2a2014a1e93b1141a137c7488a13098e45924d2c01b038a0ad430f860d0c36092430a90b705a650f4aff8e909347237c0e282b5049227e451189b913ea285c3f683b3275a22ac4c582d1133a42e24cfc0210c2a10f24ced2b3038a093401082490c2a096c4f788c7133a411c505843d240926761268249038a096c4f78a170b9a0ae4a648729132f05741ad49958e525c7a36cc24d04920fc49d6835d0db227724c9c8df036626845118993132309344fc89f5142e4e140cc859d116622ac42388992b7a2644a0449939446237c0e282b5049a27e44fa9385116622ac42388992812262c16894c10afa4d644c8c13306220ccc4f4498f838a092412d8eab13dd262e0e282b505a523de498847a91bf288c126824b0746068c4cc88df077e27e246fc1c511be23dc4bfc25b137123de1249039049a42ac12590a70746068c256838113f2284c4cc8591045636fc4ab803d061e18d496a8fb291bf27bc126824904960e941d187d12d511b661b2933d1481182e1bb824d04924cf22f2c15f2fb507164dc860b142e23dc124824b13ca071436882cd01a208c44fc87f90db249ec2f297c5123e01cc9d346d98db226642cb8a0c8db315f4124824b0da20b343fc88df0db2288c3fbc59514191b660688215049a1834013861b049600649c589f512fe531c05387f708f61b623fbc60d003221fc3fb497f875a0ebcc3689e892a73e2cbc78f8491ef27940e282cf13051fde013861b0946611c2544263a7160f4a0ffc7fd0dd9071630589e5038a07fc3fb8a17075a186c46f802708f60b6c06e82630d72254c083979712fe07b4ae488f692a7286c4fc93ab0466254c24484951f751fde0e28a0483ff279430d88df004e071423d860d0492006416d81ff288e041c36cd82d140907fe0e2861b13ca237c013847b05b61b641ae80dd04c61f4c3e5860b0cb61edc3fb897f194a23dc54381ff152925fe12490008db30924b8286d90fef) (q (ReplayFast.packedGroup 6 0x1ddc2ea85d91a6634dc2958d3a94ff2aec552812308260dbc180811b1da60c646d28315050e38740f5811b1da617542eb85c50b8605443cf84810062014454c8f791c5a388453f84ef28f9104e180811b1da617542eb8ab715763de45528123063238b470783151c3a07ac559817f0b8605446d284810062014402c8e2115320204277841295672acc55d4aa5860e2a9255bcab715770c6418d8de8956f0d743ed821f04b20d643e68ab70eea535418c830702363b4c7bc83011c5a38547108315024651ac2778e1d169a0e041c78dcb1c2621a471a4ab7a6862ace1ae821f060e046c769830104220c6470a831502462acc70e4ab5809205422a1c8c90a852ace0f581510092064a558c3191c5d2abe21c8db6955b0c449b74aab806e0a34a6e4aa986721bf2553c5d90bb62a82552c3191c292a86326843e953f1424548954129c52a6e54d8dc3088a3ab254ec30f1b512a6e22484411b692a667078da5088a388254bcea5088a36f254ac04312512a4e6e18da71b822a462849278951f3ab47228dc305065312546cc25184e160c6154a618bae17645308f7714c63812268d7df001a1342544c635061e2d3a53ec6f50dee29f47164a878bb2175c7348f771dd52a1618f825110b2215c4a3893f0e4b1c9430092d894ff1bbc37a8f7d1c5929f68478e14922f0c4448b4a758cd219b45904907920e48f252cd4930c6e4fd4b4647d58baa17643338bf28237046c2be87d50f9a1ed208dc11b14ea29645b84a758baa175c2648a750afe16245bb4a758bae17542648b750b2a2dca52cc11b0baa175c52c8f0116dd29662ea85d71ca50b7e0208f0c85731bbc37a86f726363992100c10d05b5046e08d82b90b1208042be87d50f9a17543da8ca8857308042ea85d7193d080608d82df0bae15fc15c8c2514b2080462c4a598bb2175c64b42b987a229c2100c11b0a5615fc16f83ad2c66175c1b58b8e8237175c08d8c8c81af035c36482b8823729f464a85d505be323c1d68a590afa084410c85db190a31543fc811b03e2029c060904915d9046e16f83ad18aa176464583d11842175464787f9079e31143c48233040230d410f87db026629d41ab82dd023529d62ec8c8b18421fe43c48233040230d41ae88b711562264942837b192614cc1878a7494fb17542c18c8e87e739942848e5c85bf175c16f83f314e229ee64a8583191929c62ca857f19450fce1f985d50bb2175c64c8c9f098e323a1f9c57d042208640f98f791d910b7e2be87d50f9a1ee2100c73506be0b7c10083f294b3175452c8a7118f929d6717951f1bd129c62eb8a5918ee15fc63d4a6b808e540c0434a6994d235e46be85891ae129a653485950afe35ea534cd770b0635ba532ca3719d1298e1918e2c94c356e46f4830f1bdd033e0678b650afe2d8a52fc05700b24d9252ec0132a05296e37a86f71d52423c72d4a5994b23b842448ec294b3175c2ed92b7239e296475984951bb1296624784911bc9295629c933694a70dec39e8eab0ef6193c9ed827b032247fc9694a5186b20d6c1bb82fc949f107c20e80130c0a10ea526c59924f5291e2d7939e93533a0c4d44a459c7e3a541428e1a94871fec9354a41813e060cb894a3f8b32212a4bac1e12459133e08b84f1099d203e31984ff091e1e9c4078974947b0bfc17d83271dfd28ee24d9636947306bc3cd8eff074e41bc0fc93ea946f3394673858d19e928d64298d6694671e3cb364a318e761dda517c5911421274e00c89d2945b60fc90a9524937300644dc4a2b91520632510c5b5034a2882514ccd519b214ac6694a2780da578a512c1af0f3652bc26e83a6944727dc0f847bf81f21efca13882a944308dc9a84a1f85fa47d250ec311209d286e073802e94330ddca244a1787a206942db986c942b08d410981ef142702dc05e88a89423066c9c096852d0d283e67d84bf2fa504f6000800b0279283633f85750f2606c2505c2192bb528263c787b6940b21ec4b34a018fe60adc1b387312c851f1604a97288cf7050c3e246798a565e12328c0b9021917de33d85f70cf10b96328979484d7217c1358809056a0b9200dc01b28a527fe00d91e885c7006c17149fd80365fda4fcc01b1d211e4e00d87928e7f006c39f41a9803606a20fdc01b03f527de00d94309137006c44d49f580365f1a4f9c01b2b2127c600d97d493df006c55849ed80364e824f4c01b2ef1029600d80a493cb006cb8349e38036456a4efc01b28c5276e00d94a693b3006ca5449d5803652aa4e7c01b258d273600d93e09397006c94349c380363ed24dac01b28a926ce00d928a9363006c99f49af80364b2a4d1c01b25a1266600d92a892af006c90448a98036481a310c01b241500be00d802e8c3f006c310461b8f4e17e2305c0412a411616020855b8dee156a00cc9a30c1600641b289f8895b1cec2a48776803326bc4d880ed095a27d43058e3f004e0eb40e282b50c1a092430a82d313f200644da89990ffa02a411583ef115e22cc455888b11524acca4a8e811422282c2ec94df13fe16143c787e30e76287c343866f219d161600d845b0c3e183430d861514263a443c493f90b0a285a256c027075a07141e583cd095a26645118a1313f208ac9c28591314a255c0cd88b31156211c45492b3038e4f24740803b246126c63058027075a071415a89e906c2) (ReplayFast.packedGroup 6 0x208612d9372842308442ed84411565198e2ed840b145108462ed84410a5202042ec8cd502363b4c10f85d504221f6c2eb97c906fa17140a5818e8bb73a943318ecf0bb656ac76446639d4a08643e685d50bb21f6c2a694cf03121dd22edcea504324e3475c850909ce60d429487cd0bb21f6c32d875b0ee6361a272c18906690fce930803d2a0d0f6e30886090d090c9666c853319a9088e323892684330f6c2ea85d90a9a1d2c19284e5044608641ae93251ef2370433194d51b6a176c37a83f28cc708641ae87cd0fb61dd2209d3a51db50c9610c835d043e08440c9821906ba1f342ea87db08260c94ad584d70eea5354992441389ca104c6c69839152e36da272c4e507b60864111828d006e0d7404087cd0baa17643ed854d0e961dd499298391ef2535431a825510b2251c331872310422a5c74c4821888a565a331ca5b0dea111475d44e584320d7408d8ed30baa175c27285c10b8640f499244e58432088c146808109023f847528325044608641468037010218d412a885b103a49c475c44138422087c10c835d0315088e10c835d043e0844111819287b708641ae84e4844708641ae821f0422104c1ed874b1b4a02046f48a6104463b6cc1c94d51c46388453e84ef088a3c1a1edc5d50fb60f6c76d98390cc637a47bc84d68cc708641ae958287b708641ae821f0422062c111cda504320a4caa4865b02363b4c09983db1b964f3c5498e2109021d7441042199c56221c1118dbd04324d0c01b80810e961dc476d954905221144a0c4219910e088c3318a5f110e36f410c8ddd1dc2120401b808124c2216c9768827153606cc059800d026d2a6e040848102363b4c2ea85d71536480c2e2879f27861a4c7614a9b8902046c76985d50bae4afc040926110ae24fc318983f2786393434992ef1d390866099852902363b4c2ea82110432175c2e085c303de0f441d6808102361754547cc1b2c6a309a52fcdbd110e046c76993cf044602045478edb14be3a94715804508a20a4493a86649527046c76985d50bae566a547ce2b02363b4c9e78ea530722a3c2228eb8951f18dc0c08e0101023cbc764908f0faa398a543c05900f9221e4438ece94c721544069572910f221c6de43f3808a0fca530ce2d1ef237a2514c4fd09f2139ca868df6910f221c11180810baa1764537837d145125f624e950a910f114c2248edb103f60e475c4223843e084411184138266062a111ce191b5a088c10f85d50bb2084410c84131cfe207c2a64869806e0a0ca1d481f9be23de473e803701021d2c40f983929aa39cc73886f5088a3c5a40fc0370102046c7698edb07b655241488dd528324f3c2288e708fab18cc556466781023804764932f1d49176e6e084ef1b69139610f82110325104e10f82110a52064a1f9c08125f636d2040c8690102060471583231c010c962ec85db2a661814ab7408194c2046c769821f0422199c0c681eb0266298c4be8869060217542eb85c50b861e7c2408081064a0fcc0918b4d02a2004c3ea881f09f2104c71184e51b95207e2ec85db089e2aba209c4130dea370483095988fab376474c84e5954e0f6a209c63514ae22fc4a3871d0eb63b6c5538e071b6e418471d43f394c6199c4be87d51c2a399454e8e5b1c6e139c2279060864b298408d8ed303d604cc3ea830100a24f3c0a881231ba23974c1c83da8103298408d8ed3043e0844333818d03d6298c4be87d506020c94040805102a2048c731432594c2046c76981eb026625f41d687d5082617542ec85d71c5a0c942738509110e360c6c2979116d5020654d84e514c2046c769821f042206340f5813301020fca272c7cd0baa17643ed877314dd0fce21385d70baa046c76985c50f3e29841d687d50bb2399454e8e5b07e60ae42738635200a360c6c28b6b117e066c4a3934d0fe21c72040c5d70baa298408d8ed3043e08440c681eb0b8612042e2879f10d20c040918b4d02a2004c70387d501022a1c6e38eb309ca391a040c6f91536207c0408d9f1bc23764272c28309c9207e6d38e431c720164802850924a222e42fe964481032a6c5478db51d52020440f8a90951f295c55888b90506202c5494a638cce298443487d50602046c76985d50bae399c7178abb1c1207ac09185c3169a05442408de3002601441ed8aa71c0e3af454d8a8e8ccf21a40be8e0112fa176c5318abb0cce58b455b85090646388a55bc97d14c613a42ec85d51b0a29841d684130236212c697466795761f343ed8773156e199a55dc3231c5d2ade3e687db0ee656e44348301156e56a47204ab78f9a1f6c3b98edb050a38bc55b84472b252ade7178ab38baa17645374ab189265312272c4e5089e56c2552c0631c0d29865308e8e810300dc02b82830101298618f8e2a92fb13147bc8a6090d3104c4348e6d063e3862434c4131c320c8c6f8830115620e04209897d1c921f5472a8e19064637c40918aa50bae17647bb8e7d0602046c76994d5169a39c474288691ba92ac608d8ed303d60f4a4bec4131c320c8c6f887d51caa0c0410f87db071e51aca6d83590c2e25f2552c4130faa3954180811b1da638641918df107b6048c5a68dd4953f048cac24a99804a0ac253fc449153d1f561878e2a8ccf17542ec87d50cce2fe45fd486989de21a2209c41306de0dac1ae87cd0fb62aec53f817f1562)))) (q (q (ReplayFast.packedGroup 6 0x10e2769d0a517822f74c298bd69d9f0ad40e281d5017a39a2764c73d06f20552761c7fb15253af61bb93e89d771f3413e4eb9869a1752472c50515a91d0e47287430c3d36b67fc8dad20ad2c267dc8ef895f72c2c57d871516110bd617a83ab0f36136273fc60f1cfd3ace3ae91e49d632a9c757c129261d3ab63d985d49d5307b49164ea5872a07541ec4e9d8b965cac2514e998a0a140c8d24e959e76450422591328e831d143a0861e9d230ad40e283ed054a0e54747c8a9044915e60d485789d0b0ac430b82fe9d071a742ea4e7f8c2e1d22562c235158939f67db8faf08863f2273dc30f1f2139ce4da8bac9ce30e541e94e6f872a0892736c7690ede1752734c3ed11522872733c20d043633d40c5451d804e2664721406d80da1472732c09b01d5393e727875d0ebe45ea731c23503dd39768a991710886457272dd1c323123d542218f589cab3d1c72a91709caf05bc0bd82249cab112c8ae4e53ad663e62727d1230eb6447a726c6b32531392672187d102a9382e0448e0a8e17025c38582aa9c8f02540624a798cae29e222fc45f0b85391612c8e3f044a255c54d4e438ff61eda720d4e1056138ee3e887c70ee938e60f181d7044938de18d8fde9c6b08d490d4e3186463fea717c6411c3138b68ae8f47088a454a715c9f50cc5388e4548abe9c43011431595732ac224da70ed3070422068caf84e198c523aba70ac18302e22ab2709c1831c1f05c41124e0982e606141124e07955a0322702c123005d38060848101044937de6fb8f890c4a3e1a6fbc62b0c623f4a6f8c215043604c26f7c9990f6937a63c98dbc86c70d8c60b8c1b1bcb0d9c614413f827e216a6f1c1a90aed3786a338cb49bbb1f4c384c709138504fe01d92ed104e04fa159c60f0565093ea95824e9bb318d40208f109bab49b430d4823807a208c464c03d2ab514fe464853e9ba31f743e78776864b0c946144dcb8e620da241ed093061e44523c1d1130c5a1bdc6e583fd0f064074879869510791e0e37b862d0d261e0c41e8fec9b9746cc3c190ec9b8f0c8c8044b9da042474c7e291df173a424a6e1c9b505f5283695e8eab0c961a1a010c01f0042007433e8a0c9b8315c46de4dbf8dd25c326dec69d08fd15be2b789a69b6f3aac69986870c962aea6bfd7b107ed0a561b2825b052933ce64e8c73191230546548995187924ae6bf8c1c91af0fa42ba85d48c071bd4ac443f3811a0fca268c62d0d260ffc2a886f51256180c46b88ef09a1142628481170dea550c548432599e60c925cec117173936d66158b271836309cc468b7c99e714f429a8cf29b5b0c8c7fc4da98efa0f726d3cda7062e0c0c7fb4da79ffe0c348824da5a12a06f47c24da19f160a047cc4d9f8b3a160c5ae4d95835636360d3802e9b0f0fa43eb87b507b116162c28e569b0b1ddc39b82fa9aff309c2988c228a3b1474a264d7d814211f26bdd78b2d990b8e0d282e29ad30584098436984b60da49174d678292050c6aec9d5021934ee11b818d142a07b4bbb4d37841a4fc2699c3eb02ba0892689ceff285533d60a2814d11c1287611d80dd044921967588a1d1fb10a5614a886525113396c0895d2999f0ddcbaf4cc5a656128a652c38f25bd17c63ff85af0be1328ea28952f0319325e11e815f2ed5323631b968c988b23841664c07858241ba554c30715512fee035806704492fe609787071b412fce22882912965133e37a84ce97ab189c9084b71821608925b5d33d16cb357c26e4b638c664df25abc3112c292d4653e8b4f839e0892590c35f116d2b5681584eb09fe4042569c09f04492b466378c630d5631ca567c323229d2b3631a830d00825364a7f895b10ba56ba565c74702d24e8cb93802f13aa06ac1124a278c620942040c081144d0b9604082e494830204520479981021e62564c0811ad12b1e04096b8958b0204c274ac381026172560c0811ff92afe04098628037020400d46b781021ada437c08110dd2af60408d7e896702042594abb81024ffa55bc0812fe92ace040984095630204bcd4aaf810257624f9c08113e52ab6040973c954f0204be84a9d81025e8254dc08120a12a5e040939695270204bec4a7d81025812530c081247d297e04095dc94b70204af04a298102580a4e5c08125d51df6040877c936b0204a0e49a38102520a494c081139504a60408128915b02044da48878102507a40fc081263d1f8e04092548fb702048f647cd81024c62333c081259d198e04089a28bb7020494145d9810248aa2ebc0812451047e040811e8bab02043f1422581020892209c22b076250e49ac42bf84560eec45682be85730dc429c8ee4843f27d43bb4219897e513a108c081144e10ea08dd06f276d0206040811b0826176a040c5db0baa380410882190312141431980431cf6020410f87db26861d2c7258ec9211e398c1ab82b92b0e4e2419c8e408bab08440bf821884230844767411b842217542ec811b0a9a3b3a08dc2110432046c0c48ece8237176c20582190f9a1f6c3bb817f0236131470084f10ccd046e10c87db0f9a1ddc0bf874b0bb2175c08d84d90dde38042ed80812e85046e2ed808102363b4c2ea85d71c0a18cc5ea80430a0a1e7cabd89288423198c10885091d92198c2ed84411ef2423c73187d51c01198e40f8edb26ca176c22686631c56176c04082852965) (q (ReplayFast.packedGroup 6 0xb3c6f3903707aa0dfc1f481a313461d1c52d8e0101b207c42e0879b13964cfc1a28c47075540de34088cd030205d40c4852906ba0ddc81b92b1014e4fec0475037847640dc9e6935183aa380281bc23b059e15f40f681d9259e0434788933f29c25454a7c4de7919a153434048cd8d020624294823b06ba0b3c3b8837b06fa0f541f481a31e224cfa340c9b926a2359c466815f04760d744dc8107010602140be935d14461f743408522994708846f346818afa08ec65185c10232023c2af8681206d359e4dc8cb51d964d74466c23b1a7623346b34d3b8476063469d8a132be54d7611d810313b2383a99ccc57267230ba22ecc7d18222e4461c8c8708ba327a9acc23b02be52f452d867aa6a30df41ea89b9269b4c946f552078476040c903534b847e3d3c8298e97021a4f8c9b68f7ca693313c7728c6ca68b31cc6278b2f314a31aa6b4ce97021a014c6b489d4a10b0ffc8425343a88e58fc8da4c4198e631046358c3118d21b94633533fa88e56fa99ccc09132a314a98ccf4f263121de6048c5504b621da997c4f902314c9640086e90ece235a98fcc6318a23204b4e8c7ca63757ac3765319a532318a97dcee525df317c63092eb8e263152938c0c12562030474b977714b649c296ed2750afa4b72971ce97053241bc1d552dd9dca4b566548ca70e26323a915c1ab24554b462c48c9ea51b086c94697769a0f31dc6478c551a0e4cb2967cc7d265a31428e1d6d123854b2e2258f1aa58f2f745eb859d162d4afe11f810ca15f42bc14291229b2b365470441f5804e07d40fb804913ed3d2e83a8f4b052245fa954d49116354a9e33d961ca51b02dc05e8956a51713747f55287a45e395a942c39f02560bfa941c79b2d9d255e1f58957005e0894095835aa4fb28f41994d7d835235f28fdc027010602144ec81fb03ea05f40bf816b23f61dea8a6c333290a0bfa834c59d16b53cfe06097772ebd34ae7dc97772691223679f914d052241a243bd495111e223447e887704be3a04695527581823a5c7864d89aaae2572683d3ad0b3222bc6838d8911f21cca938c23b2616063433d94eca45748ac0175037a06e14146fe4d719a4e5e146b8526b87ba0f6492ac2eb1d7935e62cb859516452db63e2922296cf033c6bc8d710b162d9a067cb6d019d494e3378368a4a3494458c8593163549462cb972e938f1fcc4e3523f802648c4040523d8a524aac85249e993d25dda7e9c27b002648c45fd416587d6004c0b2923106a6296c7e9443f847e3a5c685843ea463594474b522f8f8a3a5a916c46d29bd3b5e2268ed69ee3010c7b8522b93ee069c1ec40d784b6035a914c6d121ad48568fc8d3293eb27d446b521187d20892905c7fd0dda1f4c3db4f2d809a29f203dc03700f5042608481011c02486cafa4d9fa5ea20142a647e183ce3cb41ee461d8c3a367cba48b608f9f1f3c3f086ec96eb15fc5ba4dd38f92374a904c499254d414e02790532981386602286431c31481e0b889a29c330a1470c520380a22752796c32b1e5947e604189d923eb36541ec51f3ae7e4f6a8f6c3d507ba05c455f51e988fe159c25451e7814206a423f51cfa37a467422191e4a3870abc8d9c09f1c113fb67f689eea363421c84984491e35391633e880112924f5472280211525468605f802ea31302fc8c4518da18212148635189817222a28c2c3dd07b20c9c7bb5165887a459421b4aa38c5e13fc3d38aa2a2cb57c48adc49b29bd4546193968888e7453c23989ff93fe1dda8a7c8a9005e047c0c74d01979a34641b28eab1a01451eb2a907aa26b1204a8a4dcb8fe6372a899cf170ba9187e1f5861f0e8226d4b7f50f399ce3b94664509f8d3e17527b4cf69051a427a853cf65051a42623c3d289195e1e1a7c4cbc12f0a2f5a351cbc1080a2f5a066c801009a0cb40f3988f0eee5e5c06686a313fd2086a2c869f29e63e2402690aa88bb11744104f9fa14e3e7a876c24b02da047c028822500e2435604f802e97a72f4c5e8852b17ad42de5f29785178542ae1f4838f0cce0cc2853c48d22a142762e18a090b9505a61f581690e8e08941d085d49e3b42741498f1ca13709e413b86052a8d423e0ac84b3066141feb7d9660a0c3192c3a4505784e200ba828c7fd0f6d413e4ea89a2a09326d419950478e0a0cba81ecc2930b6334a81bcd7124f6349a71bc3191c6d380e6d68ff3089e380a815c74106ad40a63a093e8a03b4f4480740e5841a086c0728193031e0124043501b813e5902808c4a90b5a4b027fec38f05f2185cae54fb5a64e5a8c7da49078a0a241a7bec3dd1efa0f627fdc09f05613fe656085269fef4d04a4f4fed809a06427e9cfb107b93f3e33e88d70cc60f627dcc0bf017227b27dac64f153527960a689e48f8b01343e24fb185d60f62351c0990d453e2604b967529e53e1e83f84ef21353a3eb5f92488a4b19342924e6fa3be3d94227919c820b03fc082804713b202dc7474abd9cde2af27c1c75d225115a61cc856930c13df619383aa899f3ffc89d9129247a4e0c2674f79824e370a7bbc79b2cd13d667758a929eab2ab4066443f810210fa7a1caa7261d3cbe0c3818103e13cb61d583d89e2f01b425c82249e2b020421e4f1197f609da786c23703e13c1e3e8839306b53ab63d88eac9e035a9c26c4eeb8fa20e4c1ab4ee187b202a41e94edb8102) (ReplayFast.packedGroup 6 0xafe0b3835b0a8e0a640c4823b0a52046c08787fd06ba0b3c3c186ed0d9a57241e9857d151e0afc1f48fd3267d0d6e14c8167030205d40c485290236043c1ae86c907a60dfc1f4879106b6196c4e58729069220e460d8c292ea62c9a3cacc4f18e25d4c597435b87a61e441f4823b0ffa0b3c37692f51ba61b3446f97450f2a1534a528a471fa6136cbd5835b2df65a2470093191bf24d0a15fca33057e1cd4b1a8c55165a4d3c62c46c98532059c0c08189021e02a41bb8783248e41843e694c1294a3ab4a8a86c88f9b0a642a681668eff316c6088b911872329c12d8a008d935edc958452f9c7e1f3214cc167031214a408d810f06ba0b3cb8a837d06f61dc43b483d30efa194c99f4167a97e046c087835d13721dfc0b383d306fe0fa43c882990d92196c4e587290e8e4cc42be85b30a5e2a3c39a8c1518b65d4c59d4c15ac6a1c6462a452f8a5e1cd460a82bf98b62cec64f82bf191d305629c853319151cd662f8b3f19260afc650452f984630a42978c208d9305744dc83d30f2208ec3fe82cf0dda4bd446f87950d92063439a91f1104b043490184a88e6b16cc8f88151002a0144b7e42999372043c08d877f02ce0dfc0ae83d30f220fa411d94bf0ffa0d741678825139628a43a3834929c21a1c65a86390f6a15f49a492cf05321cd42a98e1d25c50a660ae89b9020e040cc2889df0532481423b48259372043c08d877f02ce0dfc0ae83d307d208eca5f87fd06ba0b3c37692f51ba61b3446f86c9031a3f4c917933f04223782364c10321ae41fa0b3c9b9021e046c3bf823b0ffa02a419683770f06059c3648a33104a25cc0c691892eed25ce0838e0c904b52fc46694e1248e08ec3fe87b11d5a28a4830868702be52f431c81070206128cbe782248d93059c4dc810f02361dfc3c1835d01520cb41bb94e1060208eca5f87fd0f3e0b3c412933124de1e3c3648cb502be52f42929652904b23342be87b1104923363ee8df51d9658b46f04825a9c2491c11d89b90baa28a4830868702be52f431c81070206277c23b845d2532212c62841679372043c08d877f0f060cb4a70823b0ffa537c902938702ce361c937878f104a48b42548107017e28aa412c23b252e11f496280a102e2575a0b3c9b9021e046c3bf8783240a4e1ca6f80df06ba02a419694e1047652fc3fe857d0f62059c916849b258a276c4128ecb02523fac647963518a9209640890c3265e04a2408cc67192614f46474167ab9a059c765913282cf32d40af921b0fba059c29147839356043a3bfc37d269a0f4a364c4772042424c8ef91db1a9a471a0b3c55f0b85046e087835d13720f440b3837f07d605749ae811b03024d442949721015a08dc3fe82cf279a3a5c086857d0b7e16dc52d80d9259e11e494c95150dda45a499f416782ce15241bd8771021e5c8405682cf0d925c0c0ff46c983020624294823706ba176c36493cd014e04040ea93fb011e21ba364c57d0b6e1a0422e45db989e58cc63642f5918e33ec4514167821e046eb9080ad046e0d744dc811b020e2764042817d26ba07c4765857d0b7e1f3c20f962d02325aac2208eb4823734ec0f381d10cf605b49588a5a821f0bd40ba89b9021e0f641f4816707ba0ddc1be823b059e046ca6088050a8e20942e488cd1442176c3648e01017e0e649158a9d2e9a25249a546c9821e0f641ee837d06ee046c40282f50a8e176ca60857d047605d44128a2113720fa40b385c9119a14a41c08327060253b41ae82cf1d2e043406c80db087225cc9a582af0cb6491c7be84a309b21dfc31c86870c7a31043c18c9d191230546568c3d18c22e5c364825b0fe620423c1c78319e74bac62f47838fda0fc411588af280625843c18ca30e2602d461a4ca3a62a324a620cb3f16821c4c59a45db8c1e185c3a485da944331cc638871318cd25ce8378dbd1ef92336a60915b1a1520961ec83e9059e46149269733055e5384376411b85ea14a408783dd06fa0f641ae82cf25aa4bec2be948b0236461239ac3e90476537c90292c52bae48fc21e81af0c1e4a5a17ac23b021e53b44dc83d907d2059c1ee837d297e52f41678377196a0d741a192d482cf08ec081808523f2383a087c35d059e0bd4a1e8735021e14a40c4818124ea15f40b388251952329c38a8c26904b58d43c0cc5f18361c54630416786ba0ddc96e834318b5043e16782f5287a1cd406081b3047626e49388d6702062764041808502fa4d748f68d33144628843ee8e3f1d960c04a33810f02ce58b421181191dae55ac5c2410f890226e407694df245a125c4ed808f0232043c01f80b1104a209c41d885b026e328a39ac0c104760d744dc837b06fa0f540d1920724e2570c0868529030215247978cf301a228842be93490d02316c6088b91187232646438c9f0fda096c39a878112e51a06b1a933885eb08ec1678681298252fc40297150a8e4ec49cc81eb03b214a40c4817525624b1452d8439119a0dfc1ea92b113720b3c17a841d2a2a107c6fc86050c12005c7e98de685eb043406c92b100a627541788d6909b20bd4b998aa6919b0ddc1e58f11188223347a7841d083e37e430480171bcf4c3c9a148cda48e5384830879d13951e6e1a18c6d18b630445c88c39194e096c3378a00868710146178c4f18be2e0c1a18c088d032334340818102ea0624294823b06ba))) (q (ReplayFast.packedGroup 6 0x65cbc049458fe60fc445789610ec60adc394964b16fd1e0e11d8529297e48f23bfc25919f63a049028b8884bb2e545c189b9059e042c083810327ba1dfc1b38b7f04ba2ee494c84a3170d1dfe16793dd0206041c08589b91a9e2e1c4b984a3181a2e0c5ca87f307e222bc4b0865b16fe1dfc29480b48bc3023c08789b90bc21b26a67951529aa34aa2f0c023011e491c180810f13720b3c3c18481140217843648d2b02de0cac547924906a615349898cfb294a28844a2828d2c912516b248f512f5e3d722f0ca010f061204011808f29c2491c180810f13720b3c36f8c15066e0fac4f4823b0d9234ac0a6832b028a27549249029021a2af42a693130c4653044c4849b0702450c86e85e124ae24ec4a2921f10ba4bdc1109062982b2804047810f10430b3c4104a018f06023c08789b9059e042c083810327ba128c5008c0d84ba2ee669980a113b528060118a01151f3d0462f836518752806011808f0f0625cc08384a3010a020c1678103021e26e43bf852911be1e6c4c4d4a5287a0f6246fc3e91b291dfe2be810b248e26e4a5f868102be063c0a283c513b61484916962c8d030b3c32d8073052a60a465a92050d021dfa3c1c08f021e26e4167823b0f0620841f5815d2d464c2c0a6814513aa4a1a410c9492e091e0e11d8023011e538432d810f13720b3c083810327ba020c0428783267a34cc95e832b13b235f43948a19253214a46288c8116620dc4ba94783810a020c16793dd0206041c11d94e1137210ac5d78d05253235f43c194bf1042486c7658119081a20423c1c17f0f063822410d4bf196a1f3695c91de8857353c606842b1865178682f90db220644ac3188cb924ad11d671f8dab0506385a207ccfb30a908fe833914905223cf2047c08f047e023c4d589b90216040c1a1c085242908fe4d58dd302ba333c935408f8046043c4dc82cf011e08fc1a1840f135608ec79f8d2b07b204cc0a6814507d221fc4ea8e570c0a04340cb81af04f2029c8298f13268a4b545c585e1161d103e0878023011e08fc1a18529059e426c7898b83172a2e145bf847506ce414c6858a4f1d290d0e4dc810300960d0a11fc023021e26e4167840f104208fc11d89ab1e7e0f641f48d2b029a051478989d519f63c440868f4f035e029c9a2423f821e008c2078821059e1f3411f861e90432e0c5ca8b8516fe0d9cbc947cd881e023c294810f059e11d411d861f9e2626a413b8f11002648c22edd635255e2cb223acb91170e5b9c2cc859b172e0f445874343935647e41a1440f811e1f3c0b980850106040c08589b9044a36548fc89d91dc207fa1a1c7cf1c1104e64fb91f4811f008c08789b9011e0d0c36489ab297e26e4167810b0206532c02591f902723cc21a1c08f297e008c08782cf28a2426c0b2cf1302132e445c18b95170a625c5bf408f8046043c4dc808f0d920b3ca658103021626ac24094bf13721b7c4c1808523f204e465a8ecb229e48b47848d7b175e042209cc7cf243504268a490b3225a3864833408f9356023a066c0a90dd9023ea5f8023021e033436781090476260c9559751196a023a084c6cf0d9a1f64a5f961b1bc2023a066d4bf0046043c4dc80cd0476260c98592f303224aac10e977713ca32d404797ef02110336081810b297e008c08789b90f9e260c04291f9229e486c5308025196a023c78484272a4e537c23a861109c23fac683408fa97e35ec5d785da8047043c4dc82cf10020afc374867f0cfa023c1f58a930e7a187c44d96ff1f9e1a7419582370046533cb514023b10608dc39e83eb137203347e9802302ca4a32066d3db1d55023e15f86e90602043c4dc82cf0dbe2524047879f079a226c9e5857d019a12049fc81390a521adc71f96e721fe0d0c79192b10bf225f44a28e27023221741104343a99e05fc08c8e3f0662544460282811a3d04e64dc86c91ba211ca066c08f057e26e444d93cb0afa0f443cf867d0dd2196c3a58301021e0b3c07680cd0a521adca8a8e3f02325c542a492cf02725464958814d22ca3f34713929f0c6e55a45dc413980e6041c08c92cf052a103c206872712b6217411096291c6503364dc889b27960f441e686e9100252fc6e880cd2cfa260c11d8103010a453c01284b3066205ac4ef85c28163542412b408fae2a0afc33f86e910020c0408789b9059e1b7c07683430eca235c1ec81b3027212040a58f3f0206108c4c4808523f241bc704808f023202c44148827128a216c1108e331c2218b492b47839c7e023c08c828105c104e615f88010dd226e41a1876511ae0f6411b810f0296545409c86798316284cbbb413987b2052c0d989b9020602148fc83311c12544404781191dba37f409c8ec486870afc08789b9068619e41ec83e90d9211cea6784728d93260c11d930b03225ddc05c89e488e7260c11d88011372041c081808508e519e64c1823b100226e4060814b1e7e063c0818085299e0874239c47309450a566278b85181631b414a8c308687043c15f80cd100208ec25686e91ba20d0ca8a835b0b96496a066c6e9059e041c41080cd03210d6e6288c7d18f219e463b43438796052c847818e857f043c14cc8012efe1bb20b3c7470a99046ea3c8c50821f046c087829906b60afc374816707a60dfc3a3877c82cf0afc32d816706b6151c14c852906ba0b3c1bb83430efd) (q (ReplayFast.packedGroup 6 0x283414a8103020e19f43748023137244743c18795240a11d439f86b71c12128c0508de88f2b008417998292f7a152432a47839c7e0a0470d473fa0d61b368b98fa30926454a32ac8010eed14966f48a9285e70bcc21fc023004204d2179c8010042008c16780d721ae1bb209ac13505e641dc1468f4c85e70a3c1498f18826b448c82e82911e71035e06b905d20720a2483b40d7a15e0a3c14090be804300841ae8023059e195436688cd00421b34a7086eb0dd2196c11d865506ba008c4dc80d707d605741bb82f30a52060441285252982151c2be8435087e2aec70081ef0e7e38b4a8a93f90b5a31044c48783026a306a3c1c7f3104208ac457966512c21cbc3c18c22887f1f443a090510c7238b456b4435a982193421f84351e2914960ae83eb0a4a15343a388c70a4e272ca15812f24751e0e3b1872f0e2a327239fcc710f2a1cbc634452582ba0fac37586e904761934343854d0e8e231c50589cb01021cfa21ac1d722c90bce0ae83eb047652fc99a8cb528d2282c29295d70421035e010837f0d9a1ba432d865500460b3c3c184350a5206040ba80d71396251490282f30a8e25cc71682cf06ba0084366865b05e653042be951527f250f42d68c41131226a462b8877185d26a611596652eb630da4c4cc5f194232b46518a1092e731c46278c0b1862372c6344945a48e08ec326868706661cfc00f8081073e0bfa39fc23b260e537c96295d72fde15c499d839f2ef5035ea709247004626e4167864b0e92145c39f8547240a18e471680d6886b008c3c1823b13720b3ca5f9335196a057ca5e814d028a2754408810d155a00bcba6843501ae14ec29b8ca68d9b1954010835d00460b3c4a2825919f6481472a86cc928b19540118a80919b096467d9341240a18e471686cc904b3c147f282831fb120863f983f08f3705340a2802e8eff36d46144655804219543bf920503125384a678103020e042c1ae89b9297e05c40be88cd13be0894be7929909464c7a3bfc1890caa008416780653052533c9ee810b004626e4a5f80850efe0dfc1f58aca8eff05f480393dd06ee204487f90ba8cab062432a46cd98e2313c6058c650fe63a0495a83f08cab19540108023059e52fc3669469196a45b2366d4cb24ed19560c494bf059e33ec081810b0042008c4dc8a452dda32d40b8921b13be1b34b0d86110caa46b43a2c12909bd1b36a6f80a113b604b46e991ac8c3f31f4bc28c508043008c167837b2e2a00843b881890e890086b8a837b004626e416786cd0efe1ba43c18021240a19ec06b40218cce19f411d861f086e10ecb9a8211297a008408647839c7e36bc1418e1a8043073c010461f9d164b14bf794df01be19f433f837d0476199c30f95c3017e29f4515477f80460b3c3a2ca8119f6481472a80d68d9b5c541bd837d00460b3c039817d0d9a196c3b382950b0a533c23a45858cfe040c11d80232c5a5f9ca6f81f9299e1d2c80387451c3616146f947458dd220040948ac28d9b0b3ca65802324ed1b26400931a8d03069c4ed467b9e8e45b4224915c81af313c6058c3118da035c632461f8f261a744fc847d252e1c0c00e97772ace10f223ad16d22ba11048a94473a56a3a02215cc1b18565abc59342f3951e1e6a035c529255632d2011c06b05e62e54011835b96fa1c645c543438a5252fc5c8853d17090bce011806b16fa2e0cb8a8b91275a22ac95982751d562dfc1af8b85080a0afe29b8b8a84ef200484186ec84eb0b3c3bf8b7a821f52fc5c8408f820e543c6a7406b8046043c4dc82cf00d6023c154823b04ea34ac1ad82bf04ee043215fc23b020202fc53e42758476043c035808f05520b3c13a815d2d464c2c943827781b64f54b824275821e01ac410808f80d6023c011810f13720b3c08581070206533c9ee8083010a491c13b836304ea25cc2be82bf27f216fc34083d302be0fa446f8a7d031d0afe087810b02060b3c9ee924704ee0d8c042808313720f741ea8139287a0fa490d868084ef34ccb44933c84eb0d8c215406b8046043c4dc82cf047609dc4d48f1304ea01ac695815d057e07fc3ec916906b64fa45fd8ee105e65a2215fc3dd07aa19ec06d8abe84eb3c4c4d4823b13720b3c30f8fd302ba5a8c302860f0c221b343a282750cf640ac6d494da84ef043c13b8103047626e4167815d0686279c0ff42778046023c08782cf06c6532c7cd406b859e09dc329806b03fe0f741ea81a314b5098e13183dc811f008c08782cf057e19f404782a9047611cc7e9970488e719fc3748801137234ac1ad83dd1f9e1d94998930b02b22d34bbb435b847603040f5814310490aa671f8475050e0a046d1408f857e008c087810706b6023c37489b90552226c35b847286b70b3c15f865b27ba043c0118eab00e65c5414a950f0d920fa471f811907aa0f4c05690ff2c5a10342f2835a8d93543c16793dd1d5602140418103021619f433f86e9100226e4154889b1c56198c35b86170e764cc48a780251b862acc98788390bc33fac61042a9859e4f7475580850106040c085867f0dd220044dc91f907aa3824112857513ea453c7bc82a92c21023e1f483d507a616fc7064023821e26e404786c90bc2043c011808f0cb608ec5ca8b830fe626e412e8783128a0d9c5bf815d199e5a8c5878133029a051411589d507ea043469988b3014e) (ReplayFast.packedGroup 6 0x3640818c47288d24ae63695f91676329c3be822b06e21fcc337872927d9233612d82b7140a3a0221fc40f087d20464d5807c886b008c1fcc81107f231b429d8ca687f314dc29c8c7080fb008c01082bf086a01f41a1810f0d1608cc3bf837107ee3b94457896104ba19bc15b87630f561ca45a08c3d1d7a0ec44c4407d80460084167807d07f220861b58371185101f6011823b00420eb44dc82cf0e5a052c50a9223151e10146088ca900fa0ecc62481a30f2b3804a4244358046008421a83430d1614f412e468b967e0efc656445d8762563221ac52900420eb44dc88cd07eb08ec396814b142a0632011c021075a26e4011878300461ba401089b9086a0d0c087845d13b608ec1be894506ca3b941fa948b0a92057c9558ecb0206277a22ec25d100214c429b814f0e76235ca1a443580461ba44008021075a26e4167879502160fe41b5845d18561cf41d988d71831042e396868a8047008c1ae82988047008401183ad021611cc21f840f104210d441083bb166a209629b8b2e9043208460e447386fa3922011c10b100200841d689b910ee1a2c01182f106f60a62178c0ad00420eb416782f1081e11761b58365182d0bc61d68c27075e31247e88a3908b9008e4dc8021075a200443b868b021602b411d82cf0a525b8c011835d06d64aac49540238a520bc441083af004630446478c4900fa14b40d193591931008e29b9289256a008a178cc6d181630c4632928904b611ca085c801004226e416782f106860974412810f021615241fa8365128a276e61589a9877e2c9a4a2c945168230f41d8935f13130bac6264945877e0ecc5958e8716510fd611983f48217042c1ae83650ef61cf4b50410b868608cc3fc83f91dca4a241be88b30ef6248439d810a904b00841a188010a5214c40a7873b0ef60df441242f184760eb443b87950d160fe41ae836b06ca30ac60b83b326be5a8c0ae8c1905e20524827468b86fa052c50a975e87f30eb41fc8ca9192a30ac77296d32c5615f43458a7087f30ef461383f918411e561d685290f2a233641287b890ef08ec083810323f5209641083bd195214dc64a4821984e14dc61047b998e60ef460e47958e5a052cc1247839136414239fc79120a11cce1d687ba8d9310146534585884e4812207cee50afa1ff4207451d966e2c94b888b28887f309c21ac3bb1675103e9f187b887eb1fe49448ee51166248408543dfa40a314a1a1d6c519510bce1d98c48829f2cdc1df8c9c828f0bccbbb8e97021a07bc52d80d9028e053c01742f3816e02f40eb88a91c01033640280cc857f1fcc3f68cac85173cac1459040852b0fa471f811907be103487f4237846e03040864275a972030474b425d98e60efc597410f877a0eec5a0410b8afa0eb4a458a25286a4cdcb588b4080fb0fac71f825b1871008e6078c8521fe3a02010c02300422e0c03e810b04ba2e5413a865b04760d0c5c2810f172252fc2a38b8b171a0a541b38b7f07d65a8c21a94d51c590a5639787f307e232bc753428794aa2e2a13ac02104ba2e5403e802304760d0c5c2810f172252fc2a397b9050e395212ec021170a5c545c882bf021f0084bc28b82821700845c1835d0216196c37486eb04ba2e543f98821115e22ac4b092b304ea08ec5c2810f0ec60adc394872f16fe2aec5c683eb02ba34ccaeb80db260e5a74b268b9084bb042c01080230ee21d9c5c294bf17220afc4dc96e71d9645f43d38799172d042e010810b172a08ec1ae807d00462e14bdc8e55021e45b412e8b910a8e0a1e82992b11d2e4b0c76d425d80424dec5c1410f8a5214f4087410b86fa0dec010971517222e0c5be8b7f164222bc47c807d00462e1472a8427057e45b43998549171901f60108b8300460b3c076810700fa042c1438b95299e53841a1825d16fa0db47358f93224a41746a7911f238618c4b4190d8850f042c0108b851706008cb8a867f0cfa2e449d682331166248428e8b8b172e14dcb58410b804201f45c180231372042c5ca87f3223a0db41b38b7d16fe1cb40ae8b0f04560fd445592b304ea374c1ac410b80fa040c083810b00422e0c011880123f65c545878b9104ee14a49ad8b8a80fb041c08580211706008c4dc818902fa020c04294bf03f62e145c88b0f2b8e4eb44598921050e00845c18189297e2e449d688af111605f4167807d27ba0d744dc8eab06fa1d9c9928b7f16fa16145c085e52e622e3203ec107021600845c18023137206240be8083010a52fc0fd8b8517222c3cae393ad1166248403e8287972a14f4684900d037a3e9203ec021170652fc5c887f9170a0b3c5bd86c9240a17945c488911719008601182cf01da008414a82f30476103c1548795151e0a1cb51815d19f64f54985801300aa036ca6a810d250e38b42408b51060210fc146906d00fa41e221fcf191e4a3d12207c43f05e70a54010802313720b3c08581030106021417986e90dd64f74a678795151e5ed43c1815d1a664cf4207812b08ea05fc46f8335155d0bce04282950042008c1678795151e0574bda840f1cba47cc06b42958042008c4dc82cf10020bcc374829504760aa43ca828712924f547da873d26be004c00e801f01b6235c557814b1c890a1e39f828d050e40e23cac0210046447239fcf1905023c9a14ac2f3299e0b3c03982f30cb65c5401093dd0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc1d88bbe886b2c8c5898b1488570e644d344138b4216946c8440f8fe6104a1fad17b20e63d2403f915e87e71eec50485c287cf130c65f43df873a0cca1dcc3e71a1d0da624683f2868723949ab8ad4852b1774a438294867f2d2c66383bf19b90bc6310851100e10b3e0948ac0852b60f42ca859716d10a1e1de8b96833b1d0c2ea410f821e067213ac89b0ccd097e716825b821e30ac4d48c1a846f58aca50410f821e5bc4630419d8856309a0a7c96f04762fec50e827a828f42e483882831e8d046e1a18c5a821731b42028c4e819b3f742208ff2816b0cc41e682fe815b0dbc4108c5e811f0e4c17c407d814211e2011c393064e2aba010c021075a008c5c1808f00fa2e5c0568b0f07621cfc5c040ad87d60eb44dc83df05e22df40d1970e811f008c5c1802116fe01f45cb87fd011e2e44a6094bf2e2a291c2de85290a8e2e545c58b8f161e2e343f983670456097cb8d83f6811f008c0108b8300fa2e5c5bf83ad011e2c3c1d88b810f22390c5ca83670ff24a244598921050d023e0118021170601f45cb8b7f059e2dec1d680ad1712023c5be83af06be2e049448fd1147222cc5c3819d171d023e4dc814b0e5a0fd450b8a15262e14a45c7835d1dca15f42c08275170d01f611d83ad13720ef41df83b316fa2c3c5c0814b07d2068c50a87948047008cb8a807d18be315404787191835023e01194bf00fa315462780b518c24fe4628840d0a8e315c4028a4718b2131cb8a8529059e302462f866f011e0bbc06684d92a2a465205ac07d00465c54679408f98be1cbc5478c2f04b60da4a4a87e7111e318447e8a4704be316203ec023297e151c29494c12e2a201401083ad137201f405a810b148e023c410811b028e1fcc337814f077608aca098c22829f2cd438c8b26828f1cd4614411b965e0eec60e408f8046042c9fc8805148e26e401083ad298252fc03e80b50a8e5c5416782ef019a1364a8a94e1087e5eb4a1a808f06e2312a047c37702ba0fac11d811b2f3e353c0478b6d1c01046e59b8b391662131c206912a821726e401083ad00465304a5f807d016a151c2949715057e1a2c0a7825d06e21cbc337876312ca259c47e88b507ee07f4115963b0a1e161459940b587d60bc408d81d71d2d01f601194bf0a8e14a4b8a880500420eb44dc82cf151e02d4b90807d0f720dfc08589492e0a046e11d8107010602140bf81fa82170b3c0119715297e14a42a38a8f100a4ec4085866f06fe450203ec023059e008440294bf2e2a14a42a38a8f016a50f4b9094c104760eb44dc872d00fa545432d8147052a25ca05ac0b5148e042c3f9811b04560fdc45788f912c208dc33782b7186e1d8a11bcc67186231a412f8c6a82372c945948b2f166e1cc4929410b9826324c64d8c3b1942096c5a4825e816b0afc345814f04ba1cbc337876312be259c44488b50a3a08ac1fb407d8046530411d8021075a26e439687cf028d008e01083ad0046316c08580b518361e0403e811b165a0ed439f8c3e82370fac3fe82cf181200841d689b9015a0bc494e8c53042a27640d18c59046e046c61f407d859e0084011807d0216316c62f87f1016a1e0460d836f18120eb4617825b067e21d448e8e8118a602b459683b52baa30fc51c8c58867f1cc4445830b067d0bc611d815d1a66296c7008103254d02d6011810b00fa316c01083ad059e0bc463087fd01520ee423980b507d605741bb854d0e8e49246af840f139502d61dc865b00460bc46308c5b0216317c3f8807d059e302461780b504b625944af8921256610d47408b2d015a314a239c65b18be1fc44dc83f5165a10d448e8961016a0ddc4c193d513364af221ac7f1266e3152207c2ed19f61e3c7fc43df82ba1cb466743b980460bc44d58c6085e3008c0858cf2816b317c54780b5185d042e01083ad13720bc43c1802318b6313c40082cf1812042c2a48c57081e26542148c2f216a3aac474825910f63a02085c02318b6042c6278801059e30245299805185e314c12d89951d02315c43c85e511ce109c85a42f18046316c03e810b1836200401083ad13720b3cb158c5505e21ba42ba88d715261cec1dc8c5685e3008c4dc8021075a316c03e810b183631841e08b2d18aa58ac0d183e9100208ec167887705e2152462b83b906f63aacb518d3317f603644e643b9983630246178a391506316444788fd04bd0bc601083ad0046316c03e810b183631841e08b2d100221dcb1581a307d20b3c11d8a531e220a2a085c021075a26e40858c610f0611ca085c9b9189e00841d6810b165a08b41be8801059e30243f583b9187e0fa41ef86e90cfa15d446b86b70e76260c17843df804226e41d6810b165a1fac627822d10020b3c60483df0a92315c448840fa5ea314a1efc9b9189e00841d6810b165a08b41be8801059e30244c1877b0e761ce4178cc57087a22441ef407d8046316c62a8537189d008e0108023086a0bc4410807d081e1e442028c27075e3122207c3ad20a10bc621a82f10dd2196c011823b00420eb44dc82cf29c201f420780ad02961cb49118a8f080a30446538c39119a321a207c3ad1256103c5478371189610fe1759600881f3b942be873285e3008c01083ad00fa10d44088821087e008c4088821086a01f411d8021075a0b3c178840f07d6057461383af189250bc0d189a314b6) (ReplayFast.packedGroup 6 0x14dc5f5420f841e08740c940e592e60fb437480e51d562a0c13882d081cb06440a7877f12e62b7c3748021176203945da84c117222dfc5c68add170a4b345c44bb18cfa32740724adf8dd200844dc867f10021ccc3f1869f0d423374a6984ad15264a644318bcd17c62ec456f8be5259a2f7a3f1c24b009a025ca8088a90fc525ce344877f029e1ba411f82d1059a4d0431c8c6518d23bec4b94c698dd21bac1f68e8f0e8e48d4a348ac3141d31969a08639176a25ce2a98b84847f33fc11f477f841a4da211fc0210dbe06440a7823f23fe4af46af933d0fa2429489e8d2320a231944b98dd70efd08fe0a78b91172a2e0c5c28b7f0a7a0d9c89e414f847e1de4168823f07da4bccb8282590c9e4ccc0a7896f05b619fc541801300de09c482d8c6910fe154a634cc4f18da30c463483652c9e253a541c801311e2a0a072c0e500425ecc66a40e585a20b6c07286e9059934963268f14847f34941fc823e9a4b0b4415a970526820b0431c8d2507f244f4bda8f692cd60a3479a8ef906324b5a692d7050c9e25bc0c98235268218e41f681910d120b4401080e50fc602640658a0f093e154c2be97b52d55348e195908a904320840568c1a8ca319447f647bd8db61ef4074976292e726dc5c889bb15ba2c3c5cb8b810d8f1b1c4b94d218ff62a0c66a4c9f9722327c5c94d1f8aa2204a167c2cf0449343e26080e727a9342e86e92d71f3134260f380ca997f1b6c683423f847e3c741478cbe9a0f03a41664cff85820b42679c49f013236f266ed4d30945308e1538c2299b70b046ce4cd9803a06c45fd4cd794da0b04aef4cd585a20b6c06e82cc999f400c89787d522112d965b295108e4f049c17f47218132127a2fdc7270bf61c82663d1411e760a448324cc5863e447265fc28d1ecd32e615382d0995f025c651c2c52e6532861879064993f2e2c58797dd171132765da967320b5326e77d8c99a46a2ed428f85210cae59ca637c80105b5319618c831520e53166718905c978f049c17e4b75874a0e9c1528d8c96ab13242ca8b7496972d2c69283c116a90fb61f682d1978e0b4262bc4f9115d31367e084be98971e440d845658952128c2b28dbc96c3348c3358d2096970ef41dd8b60945f335c66e8cc719aa2d2c2638a2e989328f4a154a0582a62812623d011094526f64de90d09883371c8384c3d8dda4bd467f4a779a3e29da61dc28504a130de27384fd20592eee1d98bba9847238436a4c19a3323c9484a4b6fa3c2433414290948db31b645b74c1585be409a609cc5524f6323a608c6f720a93036187910e98173c94604c4ef21212f9e7f49025050a3f7a5e4c2d127ae0b6a5e3c02105a52efe1a38391044926be09389ae90cb3f544324bb7992a31541df8b349753047401e829a96f7205425f4b79a1aa08925b6c1e503b208925b4c1a90af52b5618e82208e6b07840ea8224824f049c39a43438686140c56a4a75872207641eb40cd819a36b24fcc9f914e92d365c28c710cd631ba5a4cabd08ed2c8666c8405198d15beb0386171d7d0b3e2b782ce825704ac093921105f12c7e6148b1f174219ac66d4b1f8cde2ea2589cabd08f91a76b648c2a8d331a6434e866704c92b2e83d82e11f0927ceb2f903313e52af634c8e82957733bc7728cca956f157c26d45618ac204c2555d06510f644a4b3c8ffe8c270c2c18f90548837184c315841a95072a4c75d4a25944a41ba505c045141527e633789f91a7d29d64fc8bc694e709746274a55a2de3f1c0dd902294a751fc4724a5185d629ca523c4eb232929169d785d49483183c3038617198928e65dd8bc307662fa2342c60f0c0e1a12512d47f0d65287619a8fb106610f7e34f947307be0ac250bd1a70a0a40c250ac5970b2a2d82508c03f1ee1282e01e80411ee51dce3e887c70ee5281674e84a8911f223c2544a01978a2fd41df8b1a93ff29d45bc866f163d278e4f184c093f319b43348bc893e7140c8d549e9a01a140c8bc49e78c52279a409c96d102654924f3cdb1082d235e40088d693bb0c6455549db82ba29424ebc093156d07ee01381fa93a308d44f949cf89fa3a624e0c21d1ef126ae05b8ece935318c4c1f4989804e2852328c0d90ca11c462828710922f141448b48838d42220a047c705011d25ce11692e092cf0fb450e496582ba333a4afc7ff148d1b0e24d86c2928b1c1494249318abe125c303847d004a182426f452f84b214ba495c3ff231d0f962798e4a82270f94089459b8b3640ea34bc3ff0d2d247609697e288275bdc4e742df8c860b7a14ac29508262dba47bc68b18bd23962408e4c919b46448a148af915e13f480a48afa34a140c809488f9262128a445c09b148122261bb92bc9107028c47b487b9c6e530a43cd1e9094521de614877f184e14f460e4875a28e424a408c31f061641623f3c33d11061bf23dccd3d0fd635023cac027139a398a3c0cff70d0d0dbe3c0836f06da20845f3436f97860dbc694478197462084664476380de4c1a3a1ccbb1bca3322357d24f0d5d1cee8a19129091e44fa39ccbe52c662f0a39ac12b0449130e7f692ab09860712399c80113fd1cb601389d48c432c5c5ee83bf178116f601281ab1f7d161640087748a3b2e8458b8bd727522f0221fcba3077a2fa221ac43f0869130e4ee89c9138227444ca89d688e70a0c8c6443f976e)) (q (ReplayFast.packedGroup 6 0x1b7c1ad8ad325a6539462390652286437437c8695015a2c24b649620988f128c623947f20dd2b4e107835b094601ac11e86e915a636445fbc14d20de3f0467a8e9095a7083c035823d260a1ba46c8873b8946311c8378fc12a9a51fcbab8d2486b7128c03586eb277a16b411e93050dd21b7c9938d372a3234942608ab125823014056420f80d650f43759353047a4c14010921729ca0d6cb51820e86b712040b78d7d1ace0c0408c82a91c4e36acab48fe0841f01ac98286eb277a16b4010943d0276136c3749519180a064c6e188391841064e37586e9066a0cc44da8d2905fd02eeb2c85f8815b450c86e86952e0a2fda035c0bb015a00840358193041e5e8c2a68d5f06c61cec6318c8118fa4dec628420f815a083c035819301761ba41ad854d1abe36444dc8ad3131e4c844f24ad391ca318c6408c7d18a2625c619453381362b4a107c0bb015a0084065806b0a66083cbd1814902de15340648d5f155a0d8c73b4533832247fc0a5836322790d6e05697a2841f008405680bb1b2a032a05dc0ad0dd61ba4035820f2f46052c0a48143017612a4251819303d616fc0b7854d1abe0d8c88e823707d2268c6e188e120de503a05dc02113725e8c0a584810dbe02ec0f48fed093e15346ce8d5f06c65c148a190651e7614cc86e420f86b602b43748d871b4636420c9c20f03264bcc955913d02ba34942a98bae9b47128c4dc954d014641bc35082c3005a5e8c2a689e51cae263c43c4d9d8fc60b0c8374d9582965e8a6c3c0ad0dd2361c6c8c2d11b1b399c1664d8780424ca4bd14bf79a9e41948a1984917ed35f609d91f096f317e49368a2690ef567442b413b802e58ba087d00920e2454c09d916a82131a4c9e140ad846a0834374802d05a2491c294817b059a2de405683d307ba422c1cb877d24de4cf4830857d06c6144c6028839157502b65bc823502120d8c95e87d120a221dc0569864821300b4294810f20a21f4495e8108821f043c88e4b798dd2083416882cd005a05eca708b79075a35f40168529039a3f0425192990c3d35f60e695ca96f305ec19a4109ae0a0422038ccf5028a05340388b790599030e06180bb115135a60b78d67955a51826a6cd4f180535060918aae9a7b21246314d07887a3c5400e81b08f9f4f8c97a87cf153a3d3a56fcd4f0902201401080cb2762080456f88150d9e341c1684d3b866a300a695c079252934a6830839313951b965bf8b9717022e2c5c786e51719348e4008cdd80422f22143cb7d050e2e0a66ccb6d0b951e761ce879c995720044dc88d7155d328682389ba96971a54584433f96960cfa634d501213e572a5fbcef31f2a3e3401c8bf698cb2b9c2028af097ef1a546ef4be3813a11f220ad24f082910fe21f8bc297772f0c5f4948117752f8659680ab15cd2f7e18583211fdd2f4e5c1978517210d6eb82835b172902d605a8334976708540384675a61a19d20b1c2ff2a22058a063caad018d28be5178cd29763598c8a24b098c6255d412b4adf9a9e4adc1004aa7a0c2272a550caa709b1087610e8bd293770cbcaac83348d5f18bc35784168e7712044dd8d4f03d21cea509c013087926ee10086771a9d23363188dd504a514ce34a90d2847f54241294201919a44a2016c23f005a0644299952e805b0b44100802d0ca20b6a3bfc01f19b108fe4dd802d05b605043bf92f3005a08f4699823f04bb2a3c822423f9376080416d877f03224bcc4dc802d2936284cc0697932bf61f1c11f87e1169a313c12e91228a671dfc4dc802d0a66284a443c66d195508064dc820086eb4cac4438fc081e70dd4079825495073a441ea4a13b03a4afc16d479d8d3e1e724ddd81d005925ce0f480ca84030b44979820f005a08f43bf822502b634ccbe68973059a08fc2fa820092e71f2c9a9484385a2194640293d68a6708ec32844c399424412204c05114f9053e5c88405170503965d98bc506be2e92016c0e50ef200b40a782db261605740af8b91172a2e4c5c18b7f171a0d9c29997ca84ef3a441e9423f8efe06443f1809704763fb2016c0e504ee60140c8802d029608d44dc814913de4bcc8ff82770986053c4dd93bb081100b613b80e5300a00840a7823f075a2e445ca8add17062e1429e802c847f08fc072814f25e62e444218b0e847f09dc0729805047d09de4b980e504ed26ee0c8814b029e1dfc10792f31c6a42948ff80e519b60b441b182b51e7a452483390b32296189401b89b78c86015cabf497385a21b443bf823f059a0ad4be9897293072e445ca8b83170a14f4bc24973898603940a7810917222e545c18b8528d25b849bd9089161258fc877836d25ae46fa421c02115ba26ec4db86df27c62f241d487fd1702210c5cb459b8d9e0084bf79460898703943bc81911372053c26191ff046a052c7f680bb08130d8c5c38b91170610245c544c380420644a3080990efe1f8c072814f25e6374c9f182d117921b443fe82cd0fc20ea421a8a0f28ce39548528bd717824b1c99640e581ca130c16d930b02be08ec4b9820f0efe4bccbd9852d9a4a1302261c52d0efe08ec086852d26160644261853783ce009c50944c38a5a260c985815f154208ec4b996e301ca196c0a784c30172542c2a98bcf17ae2f6458b8bcd0d7e166a295cbe517c614ac5f0452d81ca0b6a10ec21d17ee14b45f7421d8a62) (q (ReplayFast.packedGroup 6 0x3812135c24304d5379e0be90ec85e3004c1784de582fe4a1a4fac80113e92ee611d8bb889a313ac2684de1852238825a8c04d16a12a163168a84948716cc52140238fa6008a5aac09b23652a8e0d792828fbb123c55146bd8fba3c5a2c4cf0316aa162235dc6bb0d7a249a6eac59d191d0a8604594f725fe0a826e8cef705223f22127c03d049d295665185d4837f06fc52a42f782460bda60cd0651e4a44a217bd63918320bda523ca4718ed372e0558aec9b8f02ac5c34d97a35245323a1c7430ba92dee5bd8cbe9a7f44ec89b912926e23e62612c0e905ad08461088a770522356a26cca77184a356a094d42b09b2137c46382c702513306b808c1a85970b2cb684c599b2e101469f432199d233241d98cc086370c8418c831506363f62190cc59063e0c847eb4a998f922a62662ccc5062a0c648384dc5a12a3f1c77191d49b735d9c3af9768998b33148324db59f06466a107c20f220136c609382f69b5f36bc18f83211fc536be806832320e536b643184bd0dae10f26d5c50309d6407a6d4c0632fd9368e8b6875b22e136763ad91e081cf12fc67d80e6895f12bc6cac03b00823e12257cfdf007a3dd20dfc1bf095d36467ef84f32121361e8ea84f3204535f68e4909521f2232c8114d79a3b613ac8e949c9803227223a0c74106fd07760ee81d1103d0b3e28a8513059d3546096802e9a9b0d241c985d4981b303483d4d4587d20bda694cd550cd6355a68bd07103823e1268ad51b04a1344e55981ee93fb26e477489fc84f71dfc13d4b5da01e40942288f0a837f06fc0e08f7496b335e45b345878b0e2d646a1858b1a89161e2c38d510b1e2d6a2c3c5870b422d72605c27106fd28be4328a2e979b0ca4c154a458bd229125a9c75b0e3d22166058d588f2b22143ca85ca95bf060419946d9846a2734515451d8a3a2f32067c0cf15be1b623a0c741132d039e25e84bb01ce45a25a3c51109b90f9eba383e7089a114c7a843e7a336113c7b143b987ce2d1c5a983b8943745c47a390711b6645721f3cb5307ce2d1a071c0e31435344609384b2932f265c1bf4cf983be0632309c6132215077e0ef81d304492c864328b20988f41ec86082831ea1310631a951b04ad0fee1fd8401232930964348fe697b7190cabf4b7797b62dda60cc70529010e7e112839f178d30066ac8b5b0b2235425ffc2911e8d2fa66008bfe963313fc60c498d931a168c2d08be8931b2c8c2cf8b18899726342654c1989d6468a1d7d7091a6a0ebc68b498d89ee13fc4c64b67a5522fba36cc0cf0db22d9a605c5831aa12fde6bb8d27076634525edc4f709fe45525d6d46d246a0dfa0cec15f0a461f240ce4b739dfe50ac5b944cb899661d25bbd17909f2455a5b9c3a507461c0cb4b4adf96ce161c2d08b7295a728dc67c458996ee16245b94295852a60f2523cc191816291a0cec7d10fb2067244acbad05f605640c6481190222252565c12d20852a9e01f8f8495331f443ec87dd033904ae09582fa933351fc5da8cbe931b13ac8cf48e59a265442441d42b06652086620831f06423f7a100c82104011f3e4e69316882b105435846e5851a0a4c8504211a6aa40b4277901680d71b940358801005a15243e782108e871a7c1ce8a9909651cee3498b088dcb01ac016867f07da1d942a485290cfa3aac4dc86e90f32272c46b87932e0a1b9238cc6e911ad1be647082d08d3b1534016467580ae190c33a455da25213bc89d452d8b462c72207caf101562cea1a0c5130a99097e1f68e5682cb1a5434990e280d700840358dd317924af4402816484233c4c5c2420f86360c1c7f8420197062e541b68b7c835b26643db41198b2e2cba056c081044a0844071802e814b2f6c5ee871317a101c65ac840f1a2101ae05686eb00d64ef42be802100e202942ae8119273616bc0c98adf15960d8c95e87d120a20c641d68c2915c6306c5938c250eb202ac4c64193983e320438c8c76823302b4375806b277a01c4052855d1a9a0dbc56583190d3a3082052c0ad0dd601ac9de823d260a1ba401089b92a32062c1078193035a4e6c2d780cb00a602941a084770c2e04620d6c07100d608f4b5180ad035a0d8c6a641ad80d608f4b5186eb00e202b49de8021019607b469d836315bd064e37495190dd601ac982823d031605647a196a300e2270410780ad0042064c9cd80cb11ca20e46148cc9197633841b38c0483271ba40359305047a546410786eb277a220c0c596a300e22704056819311ca353441c87428327008406581ed06c6080469d40718dd2364403586eb277a097c2d79305047a4d4c0c9816f0dd202b44dc881507da0b4403884bf03590d6e1ec832b1eed097e374806b260a08f43759353277a064c056814b0b9236441f694e126da395c04f81af0561064ea8c96a3031605640c9420fa64e34dc2964119aa325a8c55340ad80d65294a1e9305015a046496994e515ae0f7412f41198dd201ac9828119015a083c6c842a9a1ea43a2110cc3519260d9c62a420f894608f45fb873a815b02b4035823d260a5464b51818b02b2083a08cc06b287a120437593bd26a608f498280210dbe485c24d94e506b605bc6be8d67060204641548e27044218dc7f088572ad224fc6e2925f1b710d6e0359305004250f409d80ad047a5464b51820f83260d8a056c20f00d65294a1e8481260a) (ReplayFast.packedGroup 6 0x6b43c5839f04e502fe1ee83d30ffe0e641c840199c4208ec05c80bf04ee062c7dc9193003220e44df4277826a152c11d8e21288212042a3810100420d6c01080ed05a20f7412d833f2f72221c13b435b86ba0fb4b0791d1300218242f98eaf0f8e1f2c16883dd0ae6335419f95a90e1228ba09ac23b1c42040409a96ad0bc6060434185490dca1d940b7804d07da0b445b08e57155a0ad419f947f038a2794ba6933304e21adc4a28dc1065e0d6c24f46e587da3cb2341ca430269178e11d85e30316056cb5181350cb60084be682d1197e2f3a2f1c13508270084b3f43918722104a2edcd1b1aa6355c6aa87c31a95104e70f940a85270924037802e845b32a42d18b3a80ff3db485191c100fe47aa09ace210476176c1f6841305a204d40ae96a326be3aac1388682826b104c3f482d11c421524080833f07da176c294823b045a05bc5a881451c9204d4539811b1e9e583ca6998010c1226ec55185e329161b92116c33f264e23941168f4f26025eb46d3422d91ca008415a8999067e07147a78fb915a208b48a18f6505264792472d3fb23a218347dc441387da176c710810104760084bd1854d009a05bc5a881451bca395c55688e51abe1d1cb5e841300de06c4bbe8e4c91cb176c29488e5198e2f4c5698a0091cb1fa471083ed0bb608ecbd1816f02022d440548bb51cb660043dd4135826a39545c247e98bb60eb42948cc717a51a0e556804d1be5176e7108101047606040ba85db0a920dec1be83ed05a2380419f86830e12208460e47099e9e3954c0087bb04b51a0e15a81c50ede1da4718973707ba0f4cc008ead0f6206bcb4087088c3b29cc9a397ac8bb738845eb85db0d060ddc168899913f205d41f68e0103020ccc47289450c3a29cc05487b7176a1fa230ec68306ee38840ba83ed1c02176c0c08333128a2394080823b024e2f5c168899913f22c645da84d70f921c043db8a3d014a18742e28f4a963302a454080a493f300847a797d3110e511c64f46838bb62f5c0c0802106ba0dfc3418c1d10ca0d14ba046838a9a14a47a794b12f7214444fc888718422c645ac45db97ae38840ba83ed04762ab42a6810105a2176c1bb8327133218ec3418f4f0a5238ca341c2b5038a1444be985171bba0b322edc2d1075a0fb4700819706ba040405385290042069c1e98013002e02fc0d786830bb52f5e71091d10c126004b07817507da38040c0852905a20ad40108bd7110e392c81285031af92f5eb4b884f910e32da341c6832342033a2edc84f1a72176a5e7d705193d08b658b8bd9179e2f5c116939c964f33046108c27164e4d6c60d4e5b9e9e331c5c24e4d998e2e4a521c0210d111b7636e970c8f2f027c1ca81b114860f62178c09f04960e5473883d9036227942d982f10f2d2236050847a8dcb1b9444645e3972e2e2c5c88b0f171a178c5c745718ae211f2725d4351c6d2e4e5c58b8917222c3c5c988872fb939166af8eab0a9938fe1b58361185d35c61a18d70815300840548cd49a430fb46904e37991e5e1462a41ab8476089492681ab01421714253848b2f510d6e756835b0b8938ce5d7810a86d300840768368834f0ad40e281a69c630f741e983990f69389e04f812707363a12710c23b1ac1387e1648eb89bf7027c1cd8dfb178d35c62458d708e132ac43844a999532149a543ca8713b1255eb8b895697ff45c45ff907093ff27fc35149f9863a27e48124e1d888a406270dc3e729ca154a70bd7ad262229ca6d3ccc71f110c166d38304969b040c70440a39b5a028c4cc48879c2e2d34b6e8886987f0f4c1688681150f0ad40e2407d8ace01f21dacc3f076a2cb20d3c1a706fd0cfe77d82cd197e5d1217ccf9f1f5509de19f827722c245645438f4c84ef396c19f9182834f0f4c1ca81a703560e4482b940a84c71de4131887b0649098e3bc883d163e477210bc2d104ee098a0f9cabf05f207cc10b819f178e0ddc17f42f9864e075469982f898b301bc21b97450c1e0ac46f0471d8c4e1c725b0c3ed1ea91e5ea578fc105621e5c2b949ff98b210145b049f993f20eec4ff4d638cd2387a65bccb723ad358670d810c96c327e45b04c599ac2358c62c4d618cde19ac6b04e1b81ba0b4270bcb952dba2e12427cc5f167e32044278ca68e3b1d6c38e4e118fae1eda1b4c865163e0da2707cb95172214f45e9468183561a021b4d167230641dc1b48fa88b1b318c635858d18e5358e3368d6297671b84b4c4b69834244e473f8b128b3b2e5c2ce8b908af715ec5d98b68940f49fc1a4982a94071bac55e45e78fd6179a2c1cb8f1722160c5cb45db8bb6316c5a28b3a8d8f320c5988aeb1406281c62186c718f9370e24085ca9a8b3e141918f74826326e40178131018933de6a28dc296b3306c7728c2695ef2bdc7728afe95a72e5c3898b9494cb32fc1684a37af52187a2c0c58115a514b65ac852d17f903d606a80f48b03299451b858119ed13960bf84e49c1b33244258ce69c0b45d4279900c9bfb0a2484b4cc7998e37c47b1828f1e3537c6149828d212d1b963728f6b051e3c7a6f0c2cd1be2311232ec81d0cb936ce8dc8f61212a36cc8f0413193ee04c24fac67f13e9134624484d08887110c6f04a858f522a1262bc52918ad27f6a9a89fc987718ac61d40238f8e008a6fac23d30b10b2e34d82ca9b8302846e04df3849a)))) (q (q (ReplayFast.packedGroup 6 0x86406e823b035206741ae8feb0846182408c980d07b24b944d78332833b05c411d82111562184437f9652832f065c00c814106ba04620cbc0a502e20b444b382b5038a1a0404280dd0032069cbd68c6702e205f411d8021200e108c3048211178e38144328b1f186d043eb0d86051e12586cb04860f0c2208440ce40b98bb62f42052c019005a006411d802106ba02e41be83771ac2029408793fb2c1e12742f787bb05a212fc0cb8b93288e2ed41fc91b6832f09dc5398bfe821f0294013823b01723584053837706fa0c041ae801900420f9c145816d009a05141948aad1eaa27541128197065e6034a4d97d70b5a29cc3e3857d0362043c36283a4865f0b4400c83e7004203b413b94470d8a2ed44cc85db0c3a0fd45bb8a6f123a3262145c01907ce0294013823b017235841be835d004252f40c693df25f246241978a6f0d462ffc14597ad14e61b1487040a5847602e46b0837706fa0d7400c8021075a0cb4a5e818d27be0b4415a81c523124fec1f3832f14de27fc05240b9803208ec1d080270732388402793fb01720f7a1ccc01907ce388411d839f1c420e84013835d003208ec0c692f902b205748c4837f028214745ff8e1704b64d8c1cc43a1803208ec6b083a107ce013c9fd91d1017218341efca2b020210221d0c23b1ac20f4c1ee8791073e0e6600c980d04760d740c692f902ba0dfc3fd8a5f07310e7e0808f2c873718c49df8f528733511c13b439182be0844ab3436ba97a380c75785e0823331b4b55811918cd0d86a5e93df1d5e3fac633432f803208ec0c694bd00422e146338feb1d5e2ac430885f12cae2b447b742e585ca10f2178cd1b24f6354a052ca17014909debe192a2845b41f483d4139814215c44d34127a9a20dac1b08cfc8033006408181270a920064042808300420fb44dc8e0911be04e4a678685305200644dc8107024e152c04280830a520b44a3f91e704ed04e600c8085010626e446f83ed1c12049c2a5817f031204e4116427789464a6451b422d82fe062429484e506362c9a09cc085010604e43fd83ed047630fc77083311d923442093c127004200640b9823b02060fb44dc89df0a8e2ac4443868902fe32da03ec07d253104d61169432824f008400c818902e615340938e45110e1a2412e9140824f040ca6682490106277c093827d176a184432b82110a4d049ea6682490476492409a81271772283a116cd931a5108666268998842308ec4ef8744826b2e6c9244121ad92588c61540bf845a165c2ca8b408033006409080bf00421b14b828b848243006405f80210d8a59fcba0410f95022f0458b87a317b102fe71080192a02040411d810f02de24a405f8cff2e9902fe11d8e2100325404080810f1cae047c04b804d0526060405f8d5f1c4e3cb46f282f1065d02fe710810104760064a80810f023e025c02682931e5a395c6f28181017e3aac7138797065d02fe710810104760064a80810f023e025c02682931e5a395c0c08a430a9a02fc08080971946048475297b92f263c4c21a8dd704b90486b0791d110c6181421b410f9c42006404b8ca32a02092c080823b024204d40c58fb902b2056c0af82111e9e29b452187650ed61adc7a18c6912360f7c3c8887b2e0a096c087421182be056c0ac9501012e3becafa851900da0e6c10c8b7b0c223f0498794af24fe29142a687fb0b9504d67108019012e328c080950110de084409080212cfe3d3c13b85470a2e0e444038135134d0e460908e21004259fc7a782770a22145c00c809719460404a80886f0422200c11d839908d20e449118e2715be0e547568fc11b3606c21cdc09728b2513c307843a8733048471080212cfe3d3c13b85170032025c65181012a0221bc11d83992446389c56f83951d5a51121ccc1211c420084b3f8f4f04ee145c00c809719460404a80886f0422200c11d83919bf6265a13bce210032025c65181012a0221bc1088121004259fc7a7823b0a9a02fca808ea52f72096c9118e2706650846a8087690ede39b409ac3a118d102fea20895f2be2205405f41219c42006404b8ca32a02092c080960f009e4744472886311521814303886f2b965164090901b07420e6c5ba8e6d06665d341bf89970e8e10da00cc021026a152c3448018814b346c6818b5b2f4a355a00cce21020204d42a3823b003205bc0268b61288208442a580a51e9e2882052c0191c4204041f6823b026a05bc0268b6128822ab408f81810a96151c01091d1300218342f9802f0f960b4466a833f04e209dc66380a484ef097474a40bf9b5a10e200cc1350a96151c7108019017e239413b8f4f0476488c1adcbaf066213746028c6684ef151c0808211867e0b4205fc23b0032488c1f681350a96151c7108101014e00840ba886f155a065c168833f042257c423493fb1e9e09dc0528ad11ede09f43088a73017e461493e427787da1ffc4af80a918963aea108c13504763884a20854702020b4419f82771e9e152c05283ed10de065c053823b28823d3c53980bf230a2ffa05fcab10422346c6ab87f3017d09de11d81351c42151c08083ed0a9600848e8860904e73abc42740bf9a362d6c6008b44803304d42a5823b00420064b518363110e450200cc1351c4200649fd979707da152c2a3810102ea21bc11d863b07da0b441bf833f1e9e02fc56b87ff0f6e) (q (ReplayFast.packedGroup 6 0x3666d58d86819b112c7db40c196765e1459640bd868e37ec11240b98d92317a05bd701076a3302054c5151d5d02964da879d0ba90216a8e8c60810731444258c7c80ff190c1364071946636f43da401987da006411d8071017a01fc0a5835a80ff021400c8071016e02f4041807f004e04144f6407f80e200640ea807f01fe382203fc01900e2021403f80b7017a00844d689ec810b01c403f801904760084be08085014a05f40a1853724e62d4401380c0814b0214041c01900e202dc05e823b0106009c0828a2a810b104c03f408380320674038c07f003208ec01089ad07b6040404189d9021a01c406c8a61044a34cc0ac8085290a5ad2042c019020201fc01089ad13b2020c086807101b22984731823b1a664e241ed921b1d5e60a456294cf010a1a24964812b01725ecc7f582cd014a02a406685bf14a6338206cc0190476086c06c89cd031d01c600c802100fe26b408089d9010a1a2411d817d02e25f041bd8e631e1a08944b395d713aa1b74b1686670bca01c2086c019004201fc4d6810113b22d32080c02100fe26b400c823b2eee043474b8a5b01b20304b3f87ce81b707442eb40c18032036406d89cd27bd02a654182d081474eac664409f8a5642da03fc07f020e01fc0428083003208ec04f816b0286084c0fa81d10206298204fc09f00fe02140418019047602a4a42810305a20ad40e289d91cd23824699921b004a028c3bc81a91f5a108a054c07f0476006404f80210152108ca2886090c1a08e44ec81031c1234cc90d812b04c502a603f8103010608ec00c808503f6027c01080a9031e05740af877905a20d8c15a81c5229e028cafa8d7b032d02a603f8085010600640b98e0916da2764171834313a5027e03f8171003208ec08182d1150e089203fc0190232052c03f975f013e3cfc14589e12eed01fe01081190032052c4b28e21017a030405b93fb047601fc139814102ea040471c8e01034a2ed419988831c4e0d0c054810e80ff08ec08c8019029625941be8e2101824fec05b80bd060200840768f4f0282009c4c48a2b0a5204047008e39034a38cc9cd8ad10b1a01fa0a0c019033a388208cc019047606ac08c809f0292050c0a08292813f006498b8191013e185428c41198356006411d82770292050c0b6811905274b0cb048d5c84ef09dc013823b0032388405e81ab016e09cc0ba81011c022afc71c819f034a27dc149854906f6136c1688db104323162149c019017a02dc0cf829301824fec0108821163e27cca238ba484ef08ec00c8e21017a06ac05b827704e506ae00c823b1c4202f406093fb1e9e06ac145835b82860502145c9c9013d06ae00c8e21016e030405e81ab028614dc3e292730302296c01386d8835706ac0ba852906ba388400c80c127f63d3c11d828b06b6152c1bd8101157e36c4590435b8516009c00c8e2102ea02f470089f72e9a0cbe60582d085170064710827782ea4d42139ca2b297a267a10bc53b1851084e0f5872d03bd08464328b588357006411d818d13125ddc0cec9ab05a1050629b811996a249cc396409f803208ec33c4071811e158200cc3ed05a2037411d8119010a020c00c82b5038a06740be914f14c2025453e8301013e01c4010868907b60e44c14947f0d0a479c340816b13be3abc0a094cf2f66623c69083d90b8a06ac251929908ea291a0cec2d100e2046400c80dd056a0714010868907b60e44c14823b1d5e533c042808330ce4e240ce914f031e084c01298672f663fac16682a505fe0cc405282172cce11d20cec0710232006401086890476619c16880dd056a07141ed83911d5e533c0b897c112ce04ac7f5868107a62194610411985a20ad40e280dd00e2006411d8021021a00b41ed86892f825b8c44a8f2d031a4624a8a836b06c1043e63b8b8b192232543559000817360a41ed8eaf0d12533c09597b31fd6339405280cd19da32f46598cef132a33aa052c30519a501c600c823b00420294041808502320b4415a80dd038a453c03884230c121de405c816b158e084425f810f13f6221cb7791dc81730b4406e823b014a006408c80710ef2108c3048021031e057c1394071803204643bc8019014a09dc0b582d101ba08ec041808502320ad40e2914f158e12fc0878d7b13ae298434089df0266067403882ef0252228c00c802101726034c3f97d6817329bc05c8b851f0e2ec414791dc80e335ec5d78f97094601c213bc2d1033a08ec052808301ba021400c8119056a07148a7818f1432057c051877903533c246bd835a833b08ec052808305a20374042801902320ad40e2914f14fa063c0af815d01463c246bd8779003208ec0c7815d00420d8c0cbc18f02be065c9458c6680e334646a4858700e1065e6678b1f026a441c27c8ff28233029400c823b02fa05c408c819706ee0b4415a80dd12ce07143408219021e35ec21186050c0e182498e8ffb059a3e747708332832f0464052817100320b4415a80dd12ce0714340819d06f6065c6bd84230c0a181c98e8557034f3fec166419d814a041c05282d1056a07140b889670d02037408c817d010a020c00c823b032e35eca3f84230c0e18248f38bc707a620e46608368832f0ad40e2817112ce1a0406e8019021e12fc7e08acb175a0cfa08ccc6700320294041808502fa065c0b882d112ce0ad40e283770d02) (ReplayFast.packedGroup 6 0x217449d956d0cda497a2dec48128a1166631c93408b2b280c34c43e980c6021a1e5c6b70cce00b21d3c0472ff5033677b80cd1f910e8e24691ca867f085489c8dac837f06fc06042f79df632fcb85833e8323091caae418f8b2a16647de418d85b60b4436882cc81d70fb445640c394e24b4465440a3846a063c0c880c33145026e0518ce6805308d400c83e90346175c04d82f70052063455f818f103e1d9c0d489b911ae1b3c368924501d500a617b85d7013626e40148191264a06a2014c5d707460bdc04d821b046a619c0d1801902e24e24c4797b3074e0eac166802913810e9e2eb81712f660bdc00c89b905b632e44fa43a381360f2c1be8334818700644dc80470186589a1b1c2c305a10bde00c82db0bae37aa04dc1430292026c0b682a58df22afa04dc1490286175c0d183e9046a00644dc82f7003a0e8c1b1809b1d561cf49ee80290ef5026e1f481a30746298415282350bae050c0a482f7012647dc00c89b9003a0d8c04d942f0296623c2de96110e0200a43bb43a38bae00b204dc23507d2068c2eb814302920bdc152809701362b1401642f7937222b44f742a58296050c2eb81a3137207ac2f183a705ee11a40f481eb0292052c0a181a307d208d44dc88e1054a344c4f742f783460bdc1d145e38292050c2eb81a307d208d400c89b91d5647fc6998bfb11c2038c73293dd25fa52021d3c8010bc636141d345e38aea4bf22f0c58505b5176e0d18235079661b424d94848baf26e40d4880119ba165e3b28718879f0f3c39f458da23a1d748b8452f807a553a0a0c7d10f9214bc0a045878f920d2467b45738dea568a2b8c7f306e24fb21f9c7fb07e515863f8853d00f24fca2abc1e9049102ce930885b104e214c462803d0d26023423393c30166153cabe453790024f5a296c20d27b114aec0e8cb48a3b009400a82a51889031e00c817b02de031a28ac50516c5143e0dd80c08a171a249a0806a8a0300f418c828f073e18049e144e58c6a00dc18c828d04a9136e1bb931c898f0064a4444758c721a1a124c17b08e904c60318249008e041c0be8171030638540988d510449112e315829124d2112c53144b58e7a055223ac0191ad111a600c82d4810f00640434459856a0b4222bc4fb089e2a52081c10316e111567a9984910aa17f4aaf4435808e596c9228923152d0f060f3817902da359a1dec3bd07820efc5cf43bd96220ef458a442986fe228c96f88c6884f1f244cb41278f76077c8fe8e1081cb049c07244139ab629dc1418fe687eb015c14181f4847f18c411f43df9372005c00f955114450ed620e841f0c0a284a1d0c03d2a5a56da1cfc6350632546c12a4399a9ee50a4c1f439195c6307403c8b7c86d7372c63b4369a61e132a178c2f1110a354a0d3c2150346069a1b1c16b13a10d36304860527ed0ade4dc876704ea235c1ea40fb83364e4a060cb3501822cec1b18b3501822cec1b48b3d165e20141a682b70a7603ec599836b166260749de85470b5a2cdc59c872f0852131c28588fb0dda234c32d845686d72cd40608b3b06d22cf4597840d090203ec599853b069a60742a38b370852115446788f52eea37e47a88f09230d03ee1b580fb16610dae59a80c1167608f4a208713168103ee59a80c116760da459e823d0bea151c59b872f165e14ec59682b7069a2cd41b48b3d01822cec4028b2f06d6103411e85f50a8e2cdc00c8ad9045e242407d8b25040a51fc213964708a90dae206882f11a24ecc22c43698dbe06a21b1d2c9167d0d866b18980869b00641b18ad88183209459680c11652006456c823106c22d042f38925116a253c58740c180322b6411883611682179c49288b50bba0da459f873d069a03021b4cb2d00322b6411883611682179c49288b5185a2c3a1b0cb2d06d22c3c4c8840512320dc44818361167d0da65878b29165a0d942024361a6be0adc76187910f1e2cd45958b39285615fc91b946d166d0d36596801915b22d0412d890524aa2caa15bc34d167e2cbc15b853d0a6a2cecbb98b36856f0adc59e86d1164a1b3c599802115b20d3459f8b2f06d22cecbb98b370e5e10a455c88e311d223e441a850f03fa0d849784369856e2cf43678b3300422b641a68b3f165e1fc41b09512856f0d3459f8b2f0d721f64a1089511242239c00c8ad9056e5a54ae78b37084e519cb268529292e2cea1a6c34d25922cea1b1cb2f06c301e4587435b81aa4bc425a882a869b17741a6857d06b61f4c9e5435b817e2cd21a6c01915b22cbc35c835b167a0d3481a435b86b61fe4596435b80322b643678b3301aa1b445928231165e1ae43ec88912bfa2cdc21396d8856f2ccc36d8b2501a60adc1ad8b3a856f1b6c59286cf167a1ae43ec9773165e2cdc29a94210cd221c44a5825912c226841ae92bd16520adc596435b96661b3c59e86b904623fd4597434d8cda2c3a087c10f0ba90c46a398a5485c7282c50842af8c6a3452149c859128e1c8ca6c86f522250a2e42f8a3484ef46748c58489233109ce247987a84db14b45b34263a41a03da11dc501091e2962109c5d506922b220fdc32b110107d601b953e83570c44b0c41a980320b6a0cec32d1799065e00b801f010d056633089e682830d3413c412b8d3e3fea08cc5bf0f75043e34f82ae821b1dcc7214105a04a0c8c84b4101893a1eea07fcd9d23b5))) (q (ReplayFast.packedGroup 6 0x2a61f680a8920b0fb470f48fb87da353247cc3ed16d11d0e1f68742859f0fb4167427b87da09ea47ac3ed148923c61f68cd883bf0fb40ef48e987da3502472c3ed1541238e1f68d0691bf0fb471c48d787da381a056c3ed0159234e1f68f4291a30fb45e348cf87da34923bfc3ed0efd22d61f68b12915b0fb45b6473587da1cd2454c3ed157922561f68b4884eb0fb413a489187da2d52445c3ed1d59221e1f68f14910b0fb4704488387da38d2440c3ed1c5521c61f68e0081030fb4040486f87da222a3ccc3ed0f3121a61f68ac8903f0fb456147db87da2b0235bc3ed0d6d1dd61f6886e89670fb4259473d87da2aca363c3ed15611a061f68aae8ccf0fb4556466387da2a72314c3ed153517861f68a968bb30fb490d45d587da29822e0c3ed145116261f689ca8a670fb44da44c987da207a25ac3ed0fb5129e1f6866689170fb4331440387da176208fc3ed023d0f7e1f685d4844b0fb411242f987da3ac2177c8050b5a4ef2176c0652b4105562c4948f099237346c7402985da0dec39e815513720bb4014878303510bb61bd873d003217841f682ed00520bbc11b985f1d564d7c1bd873d00320be43b58efb07be0b6c99982ad0cfe350400b831b183a21fc71643df87da065c17e8aaf24520f6a17cc37b0e7a006432a82da85df0dec39e80190bc23aac39e801913724ccc46b82da80530bbc0ae8eab06f61cf417c80291dd649ac761933308050be61f682ed02ba4d7c1bd801907aa0f4c3fd85bf046a4f2c3e982f9155e065cb5142ef85da0dec39e840305de1ddc3fd83de88070bb41bd873d096a0f7e935802907a90bbe75582ed02ba4d7c1bd873d00321dac177812305f20ab416482d485f30fb47ac8d4085df1dac755933307da0bb49af873d00322a4c1c983d507a62abc756823507bd0bb6176848b1e423aaa176c3ed0e7a0dec0d488010dbe122c9af82ed24aa0bbc20183011d5600644dc814d02961dd43bb9367136619fc4f894d50a52092472b89b10fb62af44d383eb05f21e4c2e284a70d8d1496226913089170fb49af832b075a1cf492a82ef08060574755837b003226e416d88010caa16143cc89f126ce12b4168852907b22af40338efb28fe13744b28b6d0e6a533c2928d7088bb1a546e443eb8182021622e8084879744fc6d9875d23c10d1e1f68235109641246cb42cb8a961702132c3ed0795064e1f68177115904ae1f68e152ed903861f682d10586092c00c817902da0b6c11280e10cce4c9409540e187da006416d86eb05a20b0c0bc816d0d020b040c0817d017a029413280e1134633e47e084a50916064a132c3ed270e0faa070c37f118e0604c0e817906ba36dca70863901c21cfc12d82651da632d499a4265a5a6386a05ec3ed065a0d8c05e817906fe036c7388d32817b0fb419682b7035102961f681230652161c05e876d04ca043c3a186671a8202941a38f0684cb0b1416840a587da1db419486671a821e441f683290246161c3148d41140e029205ec3290246161c0bc80bd06520dfa05ec3ed068e02f4299936d05860b2c3758264855b0fb43748caa81c30fb415882ad1ff603842ec484f8c562f6a425c23d244520d62478090886b0fb421a46fb8096131a241c31d00821bea139c273239a120c8f14525900219f433f8019248a28340ae86192b3e1494251482fa8fe0b42412c6cf28fe343a292c67f0a49050624c97fa821f0fb453682c1003a050408748038e7e39023f8c77d18d11fa631c929a8e330fb438c47e3803234f22b8c66f0ae10dae1b580c085970fb4165810e8fb3261442c8947062e1d7428187a70bf51f5e42c89470ae5106e01b828308a6106a3e7d4d30c1253a232ec635064619723e2c63110d1109624b84248f871a542828dde897b038c25e4797891a1e5a3cec5110f391e8e2af88148f3b2adc012980e8d5713f401a86aa8f2f1a4c04692d92852612a3c5cbe917b91dee7e0876f976a0b440c689992e691da611787310ae11d1600c9489123a2a5a396c22b2b1d1c963d4862d0e491c8e27e89e88e33385492e47098312060c91246e59c3a3c2a36ec7a90c5a1a54c1f893b0787487c43e86f70785088e1fe82228bcf179c7ef80351e351b6e30882ef04f91b6602583e88ce33dec33846c9893a58da362c947249515be7e484810ade54bc812456f892a0e8c2408cb123c2475c212c931084a005400b856e8d730164a5a443390a621644058947086617fc931442f885e14d421943a38746472c242919b30021ae232ec0411bb253bc32e885a84ff0cdc13f46b9a39612248f046ab822a1bdcac546a78b6e50aa351c12f068a1c1c62446998032032a342c6a73065134e42d80410646134a1d1c3a31f911a0e1f68b508c5323c4739419188020642124c3ed04910f061f683c08aaf0fb42ab458b8c525d5207dc58b01f51a0600c87e28cf31ffcc1745878fb2161a033c06715150b8e20582e280471f5c011466d809a0314330c1db07da2d3a317c88f14090fae0bc8de6872f0e5c855412987d604a220ac62f082918ee3138b528c3b0fb46b341ad804e06b230acba315f232ec4d28ce68c1b014490745f58182371c56e45efa12e4b2c84343bd877a2f2c5d583bb164502fe06080bf1baa32522f3c03700823c2a2f1c031018a3bc204dca8d013515462a884891459175e31588dd118a) (q (ReplayFast.packedGroup 6 0x39e47148ec108c2490c27243478766376cc0083ae81bf0ebc1d98ddb01be600475140df875e3b7c31683b31bb6173c714804508d23b1c06f8419117223141a38ec1093614fa06fc4691d8e1214760855f2a52185c9918dff12d2216c46080df08c6121476095290c2e120441f40df890a3b04a94860f0902157c95b86d301be1e7428d8ecd11be40142168dba88d301142e784cd11fe4f9424086851d8254c46ff4463836607a40f68dff1d1a1ea448b8e610e0e04bc35395ed113a35dc2428ec0885b12042428ec1020e27f21d7cedf1da20ebc2168ea3091e23b448888bf191a38a2216ced1075e3b7c1d98ddb009e107c2408499121a3b021d7cedf0f4e0ecc6ed84ff09ee140c7518ecd1bfe38a41d7952f006e535476c82910902126476086930a4d0ede0f3824887673b7c1d98ed11c5212541db8dff0a0604fe0de8969064604fa1dbc42d1d9a1e9c2318ea30a023b1c1db87cf1d6d10b62808ec709ee121c48a8911122621744a0895924c2262cabc823906023a347288ca51cc10ede3d384631d460edc76684f7085a535476c43b78ba653540bf8ed9097236ea1d9cedf0a023b1c1d98ecd1c5211cc751849308d237fc09283b71d82227455b8e610a220c3c75b84791e490ede31685d30a160eda239c5011d8e109429a8ec088d3140476383b31d9a029c2e785d10b9a102c28284690abe362c6c143b39c5215dc75184f9007e18b4249841911862174053852908e63b042808ec724c20c3c1d945778a023b1c2128ec11c5214d62e9846511ba2174414848d0a023b1c01e896924c2548c29a8dfe8a03140475185771d82169c2ec8ed08b4f12542d345d9892e37e22bbc5d308ca236447784cd0a1638a2280c03f0a0114fe2af8d6e8a6b0c040d9860c8a17119446e885d0c5a2062280c49311fd13663ae85008973206c934442d8ba21734223875b0a7e10b2243c49511d911e622283ae88e7376c7518ecd0c6613e41db44699bb63b0475186330a0a0eda231c5cf0b9a261c24884ff121d0ede243846311aa4daa1d9c89d1cc10ebe0bf8dba868f1214230433f934a316a16cc94b21810aa6ad482c9094d08e63d384f7151107ce0bf850a83e3402427e8e0483431c8c804419f887a12e42ec418b875e332c66183b319e101a60d48843047225842a5806928ae57fc40281f105b24e6c11a80192a2a538423b81f3031606240b981d7115a4a6469d418b92c2152ca7086e90472545440280190316063403581750eea2afc7fd418b92c2152c11c951505b208d44dc864f12de089445688df0316067c0d0834700a60cbc01741f3abfe08e44b0854b00d220140f894e108ee151c37488e52736545436f82d90032034416882c705860aa419f8d3706ba104c633964903e601e44c041f383e62c1219fc18914d64a6463b8c8118a20dc460242a98a96538423b801917160aa45359299170d0aa60ca8a770552565418084d88553356c1549127203a1a5420690d283e74a84239912683e31b3cc3792f5098253845f140d38eba555c4ce406992c2151c9cd823500d216c42f480d303e2233c44386d72ffe258411c82350a8e01a42f4939b0b623bec0698b7b08d107c64b080690a8e3bec2d88239046a4e6c2f480d316f6152c00c821503e2573447c84b70c0e36dcab841f1846a258403485e90a8e4e6c2d882391df6034c5bd8215302a11a20adc7d3275e218a069c95f086e198c0d192e680d325842a38239046a034c0348a4f30d2107c20e821503420694009860708fa36b2069c2d912c2151c11c82350032056c0b980652a4e3c24307833f03e2011c46b4069a8ae0b644b08547047208d41ae806903e25b5c92d82150d8e0d0c23c406992c205d41ae82350be61f2c3e487e50a8e3bec16c854b273608e400c80a70a6a007c0408069034606940ea86c70aee218c5bd91390c2e07cc4ed834306660edc57d8c0f01a626122bbc9610a6a01a42a38235010207540ba85f30f923bec16c854b086e18440f98333132d14d64b08547047210e421e860f067e25842a3843902ea08d4a2b8019184a089223cc5470a96006429a415b846a17cc3e382d912c2151c11c818b1a6e4c9c0ad85192be657d430786111b5a02a42bb929685b325842a5939b0472052ca9782d903a6073c92d8c0285b308e44b0952f0292050c0a5854b273626e412f80e305b216c40f48479139a02744c84479803a11e44c8d29918050b6600c89610286052412f88e128ae0b624c4c0412b4d261611796c093032bb464a989d18a9259e25394e083af011c0eb85e092c30064c0e82da8a6b35b46a18d271aea35cc582853506c10ede1db8cca92bf020421c43b79a6a34bc6988d0d076e33f239bc3db0e6e19522b8c22f0ae1135601784d51bc522561ef878f112925465858b071602177c56d494f96362fbc5e285df17e9084e1c782128a4f18c49df825284570304115822915cd10ee6de801d004a10ec3ed852692973e2c24990d0928b0624498cf9b125324a4140828f219d24a66fe903e812b024c04a88848e8b57bc16643ed87da1d12492c3ed1c251c9e1f687268b2b0fb42ca492387da3852063c3ed018d07761f681dc82070fb408142b787da0ada098c3ed02610c461f6831084270fb410942e587da0b9248ec3ed177d036e1f680da92330fb4713490987da37ea204c3ed0811) (ReplayFast.packedGroup 6 0x1a840c642f1a99e128a0f0c3190985038e0718045007a3eba071caa720f50286071802f0142218a0eacaff15ee14c457e415594163e0401d8fda80db008421a80211476050404c95a508f201b437583e718cd01b601081410132569451d847908b60eb4053806d07ce4bd40aa406d81320084ad28a3b0282075423c97e908b60eb405386e9005a0b440f082f1266201b2178d7fd05a2026418882cd05ee1dbc1a585230e6a04ec40f41e1a8fe154c0aacd4b160612dc68d406d805a0d740a080992b4a28ec23c97fd00da1cd490b930708d605544a8894f05e201e47b041d580420264aa880cb14ba30f40ea81e10dd200b416884550fa229e44b3928f08f61af4512445585a21654188881f08f632fc64d947e86b752ec050c0a104490a262a7952483e331740108ae683b731fc0108aea839f31cc63685df189d06be00b87da82430484b1841a18c62115208fc0272652025c0e781db1be600bc38582c3023d055e8b89071051e447206bc01903420a2406b804b10fe182420f8073004e05c40c181890df6021c0cb85e100be12c419983770e4e068cb4b852103e206bc24b84bd0456319c6458c8515da30d4b77815706b506be0d781a30f765f5c65a815522f112c614481890342035ca6788211b4630a20d0c6fb01ae0a241be837b009621fc304819705f6219420f84810342125c24e92c90bb10686144804b10fe18141bd931d01ae0df4304819705f62194a67837d03121794b6f81a1174a33b467784b119a50a268b9804b0b1a107c353849720e2533c3bc80d7063644748b898010096107c3a580d72012120443f86090c460a3c14485d922d615149c846a781ae402418d8335299e163471d8e430f7e45fc89086a720e91efe3d3850319e11a9e06b90090082012c43f86230b1a1d2c19a831b051e25743ec828910a645dc6d490bd0d4e002c886458d81ae0cd418d94cf0b1a30a206bd4cf003205fc0be8e4f0ef205f46d480d717290a263eb8dd8801721f442f8339051256ec005807e8e0723dc539853d0235121e320863f2b9e239c243461b8c361d3c3ab86910d1e133235bc64d0a22539c21b801f261e1824381924730461ada3cac7710b31146632685188baf02ac060459f997e5cd2284c839066230a225cc6011881081e00f97cc837306e49338691040d12de11780d50f7e531a255c6b7068d120ea9c8dd888cb13f4284412d825a5b6a1c9c3df07261a0221ec1811989107625c890a876b5e9c5fe859f17dd04fe8b791d5212a1bd443b40d9827e03646fc91d8827f14441da40d9a8a2120c6fc841d0c0a107c009843d0a2242449fd8df92a2a293c255841d0c0a107c009843d0a22145c28c80152a5e3bc47e18465238a5ff425b80d911ea175a06ccfc31086036409f91d48baf222c478446588ca123428588dd1a8621742eb89692059120e6fc841d0c0a107c009843d0a2245ac6fc952f083a181420f8013087a144480f93fb1bf254bc20e8605083e004c21e851121221ea44388517002a181c3119515149e3f0c8eb87970376471424197fd096e0e0444391d52b9a23d42a487950eea07fc19a8b1e910f15f424a85030f762fda43bd24b12b6217496d89691e1d21c6191831f201521362a79296827f407c09f90909087475424a8fc2907f0c0450f40c3818629ec64744f789ee139c8ea4141809e050225dd1730f4e45ba1c6d8230975081e0cc8207113e0e323bfc77f04f91c4641f828120aa41ec3888fde907f42b486087111fd120a6c1d9256903718c41d048198c7a1a1a3e9c10708690aae318842c82c30e3cae580971ffa185c15582fd2d12234400b816110e225d23dec3430f7a11e23e5cd3729aa01aa3e3c6f7008a624a3ded4e70a22007c469876b0a991e0e3d491e28e47474c27990208e373924387c9b90f051b5e32180d28da7226c35b46cf973e3b945d346c7841262822eac049020e5694b2d809381261752353c4dd1abe07e2342c75b00820c8c6ec941910b217fc4a38e5e8d071a4c1ff86270c86090c493926510a61c6c61d46638d260ffc12985270e1e214a137c64704dd098e13192e8887f10fc85b44499dee11247db46618c6237643d38876842f085c81e465787be1e4c45a45f3891e42522ecd17320e23e8c05991628ba723ac301434180820d022e8c7a71ec916469de854c8683376442d92ed10a623ac19194dd3066164491c427786820f7a139c27304ed173e2a688830b89032602380c88b9b06c42f045c18c6652322d3c09728ed168e3de82d48aef266c828873f11123282155c2c3055514fe1a8865704fa007c25942d793720b5a29ac2b5038a270a16bc9b105ad146e2df925c8a0305b40b5816f00590ae65c38c771902314415c8c7c89cb05b44e840df81be2eca266c0df2441044e06f81128577037c15d420781be081a25cc0df1099121e06f892e86bf037c49642018402121c0148e3f17060d7c5bf448796fa306c10083650052305a242d52f10fe5bcc252447998ae22bc4e784ff205d11ce2f585ca88d30064578446388c635945af85a31aa5118e50a90691ab111860b681790d05032604a80c8885b00dc14182528833567c4a243b380d24b4a1d7c5470bd90d1e2e0868680c3018402f866081bf0ecc76f8ddb075e037c1a38ea309f214147668dff009a07a40bf8019018e06046dd86c30902))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c39d91ca83c701f46e986cb096a600c37681a506de201492a96250c3d075e7a78d7b0dbe00640c496c702fe46bcaf3831701920554922848110f21a3458491ce834b01f468241a38166472a064c1e300323d3c6bd80c9012a011c0628185032e567c0eb85e1093e068c0d28fc105aa23842d1874483c73d3c6bd817f235e3d3c6bd841903c64204af3804107623d3c6bd841904aa215440686df2336461c32086730e9635ec7a781892b3e05ccb638dd306b209720f1d5e7076201048e790811af600647a78095008e031436f82550476215440683b50b16078c8dc43b5812a011c06291e103c7078c0eb43b19af63d3c18b81892d8d01f603e925a872f0ca40a8438b99f620921b6c92328ed0d8660d8c29184e4dec60e433f818660c2197c0c328c10b8e3028066854b1de45ca4221998e60dcb82420f886e10e430897f2841718ac30541518246030c0a84205a1323e1482690952c16484cabc41fdae6e100a0f0c345011e0aa20efd0991e4a46720ccc4c303c2597209ac2e3041d02ae5c580ab01f2164c9cd8b9081f302ac1da80190afa515c16d40ab890202ac4c68b1b0b4a2fd2055c1df03fa16845f7857d0ffe4e7c2be81fd0b42163c5f6820515c22f445e28bf101565b7c5ca81353016151c2948beb06c21cbc110836706da2e945288bbd03320ec472c8f7f116622ac3e080f911321f9c1c54205b0165b7c2a3839683fb077ca218b1c83bf120492841d383a603045c8857d17064eac93d83b1075a584c1008b810b6629441f9825c83a72e2c2e28b910afa2e0c9d58b8301820eb41dd83b116fa2e043c88e43172a14e4772835d04ba0b44ae282c112d5074600c817902da18720d6c1ad03da37ba07cc8fd1066143410281fd01f1052e849831f22d9052627b8d78824f1d845ca40b986ee0df41ae80690032049c0a780b90292052c5788af30f0e2b920a5c405194e1da461c414995ce30bc19f8c5e824f0df409341439b522ed46bd412780d20fe205cc14f0cde02e2070c3cb0f4e5a4206dcdb91729030e0a181490a020a9428082350286052406186f90449030e0d281d103a6038406d814b00d208dc10080c3224103862808143029208d416888e1044a077c0e887ba81b7052c0a18149003226e416882db11c21394368840301b60cbc0c6820b01c2109c9eb40db8286052416888e101b614040938501046a050c0a482d111c2268c0a5802928d6100c0d281df08c2036c15a8069046e152466d80c323023e9c408907525ae439a2a4c14b0286052416888e100320b6c3688c6f031a03849eb412d825a135a185c30b0db91516998877c8a7f1fe43dc451b8a3651da298c7fd0fe114963ee8601101d148e06a82310ac1002e183800a891b123440d434189d60d02290c7c90a7d1326318925689430a3c292412b820e04aa111c24304450c560a585da85c70c545ef4139915204e210fc015043d0556171815484370854250420b842a082a054c21b015112f63918b9c8167123405944b780864a421f2c03507c9037e37180de896726e43cd44b18a5214aa17cc285109d0b3e16782f8818f013406340db82f2036a250c2091231082e10489088153082c054445599ee0d441c9443f9fbe0a3c81243b3a3ae4244147913a872f1ff42c8438daa4e3bec03543758bae2bca1b4c2c505621e341ef434ba7823c62190cbe50f921ff45e190b7087e28e420292551a090bc6a87802c83ef27ec3a441bf83ee06fa165d3df03190ab69209472852b05cc0c282c3110a268c7fd86070d3e12aa10fc025012e31120eed6ad00d5047e08380ca80c3011c2d395b300c2047a0c9d0c12ee2461a0c5c74f0999027e34d869f094d026e4dc8197248a064a02fc8010032065c04d85490cfe36fc46989b90b2e19f4a93877100be4914a67809f104a3aac259887b06622df43888fff20ca25dc89d409f8cfa19fc3b285890f261e642a4854b1bd2159494c82cb14d20d0c6b591b88137017c00c9245032e533c33f867d1372027c1ae876706fa36fc99285890f320ab4964809b10ca062c3b38801105e0774c14881f28d9062e3c98de90aca4a642c083211c19026e33e867f003226e404f87670b121e4c964837d032e0ab43cc93251b7e05c402f9245299e20041d683d70316195c94c8839013507762509814831712a42b284a11159027e00c805f0a5a00a49c4818d003200a433f8dbf032e200404f8cf72592017ca6789b90eee087c51897bd0d4229041c69299060a334466f8ce719c62be49668cba813f19fc6df80190052062c02f852d032e200404f839709660cc204fc019013d062e0c5805f0d8e533c33f867d100236fc1ba929906360cd42518c1e8317006402f852d013f00a49c4818c80bf006433f8801137201240be817f043e1cdc02f809f010e018c75581971376308c168409f8032533c0cb924502fa05fc0bb80492912021c264816b20b6018c178867f1372200410f805f02961cdc987809f06021d2c964930f0b960da414a8dc4813f0eb4180868d0caa1e7c99883cd036217c42b38d3f2532027c68088751b420a049e190d080bf05f40bf87370caa006417894cf0092021c0318eab00be52240b5905b02ee13240cb92d30e7a0ecc0d181dd285a0da441f8cef19e2332c0728ce1031628fa178c01902fa012404382f100c6017c0bf89b90e66) (ReplayFast.packedGroup 6 0x299c3c783df0f6a15f409a86c708be039423d4135832e05ac55a40b588fa4a6463b8feb2606132a04dc01f010604b4c0e86e9004226e4272803129c218e408c806b032e49143fe84df16d61e3c3da96070ac64a6404d8c7710f602d410b984c825b008400f80830c7201ac0cb86e90ffa04b43ed878f0cf209da096c01f010618e4035817f0dd226e4272803129c20464096925b068631da096c01f010618e403585290dd200844dc84e50062538408c924511161ca4096835305620b44947929918a22bac6408571170d04b637480311116007c041863900d605fc01089b909ca538408c9245025a19e423e929906de301463b412d803e020c31c806b02fe1ba44dc84e50062538408c865b10f61ca40108c290402353c57c966f19cd0466010806b032e49143fe8481294a28cc25484a30afa222c26f847f2ba60124072854d1c8a141c05a82fb060a2df438884ce81cb14b47f584c130a202d417d830501ca40f455d4083803e00c43fe834701061ec425484a50f223f04a6786e90f960b34168408380621ff41a387b10f1e1e443e886e9003e00844dc84e501065454035925b03e6065c9de92bd26c602d443d86150a11020e178802100d6118c9228197009205dc06185cc8063007c37487fd00421c3c50487b713361cfc01894a50232020c096806b094649147e08a650ac904b6a67802c810753844dc854d02be020c31c938726fe06bc54c4083804201ac2519245032e15940d8881f302e221432697fc80631c3ca70899b0ffa1edc504801f004200c4294951500d649140cb817f08fa4af494c9363026a0ccc5d18cbb15f230a466480818e6215c2018c70f29c21cfc4cd87fd1412007c01089b90dd21394a8a806b248a065c41f847d257a60742bb9299174632ec57c8ce7134a30a200fc0312a2a020c39f899b0ffa1edc504808100621ba401089b904ea1394096801f02aa065c8d689db00e24d8c1994155804226e43748275006202043fe80831412266c09694e10dbe1e7c73781552cd6069c94c8311190214ec63b41a7902a2f8c0c6412d8dd226e413a94e109ca05f499185530c9a46b4a9d88731c35020e04080310dd226e413a87fd025a222c3d883470c72069c2db808302fa0cb4969837f0e8e386a041c5af0dd226e413a87fd0f620d1c31c80831fd631dc1fc87cc810716bc37489b904ea1ff43d883470c7215f42af9299075a0d7404141a78dd226e413a87fd0062020409687b1068e18e444584e5034e007c3a3837f303a606a00fc02103aa138400f81971c3507567f584b10f9a31da0d3c6e9137209d43fe87b1068e18e4445864b29c213940be832d2646154c5d681792a765734467412d937209d43fe8545266254542318439065a265a040c0312a2a062401886e9137209d4a7084e50ffa02040ea8a0913361cfc0d38e2d030213dc94c97a900d204b473141a783aa1cfc3fe8a09010200c40c486e9137209d4a708181030e12d42e18e63034e0b4225ac64d27360c8425a94e483ab02040c480310dd226e413a84e50ffa222c0c081d50cf2538419088e520c20ddc1a48839097a4a6427bd5cd17c61dd225ecba3082631da0eac0810302062437489b904ea222c02987b1006207541e88353064e0b442e1854d02ea0ddc28b8513043215ec3598de083ab1ba401089b904ea222c0c0857d031214a41ae837f0e8e0d2441c90f30d9e34ac0ea408180621ff43dd93bd0302496c37480810f7a31da040c3ad031214a41ae964924b61ce4623967b0dc900c63748031010101c696f8996806326e413a87fd0c720d1c3c787d1270e533ca52848109ca1b7c3cf937f29aa005400b80310fb6135c8d8851f0962477c188888b094a01c49ef89e2862318c46d785f924da095a040c6e9004226e413a87fd0952128c2df85b3096611b41888197031205f43ed8081303e12c425e40818042060c0c481970c9a60a40408bad06a606c2188d4a50952128c01086e9137209d42d984b308da20bc27b857d0dd200844dc82750c9a5ff4a70835d0ffa196c0c688030562406c1d68311017a0f341c780810e520dfc7018227118e30a40ea82172cca59bc66644f78dd200844dc82750c9a5ff42a68519131e145c0c081870efa014c4ab877a8967538423f97cf003a027492293070eea154a1f6c16711150d4e1e6873e83ef1d1c77d416ba48a12cc0b5804902ee07ec03283ed06a607da272c6110c2e182444092468987141437244b5803e238a23cc0c3262d118e23c925b18ed118647d81f888730ca44744437a0e23d1c85c9171006e015c17c442782f2102220cc0c303f5100e061860c841f144410743f38482091c82a43bb9cf63e121dac4f93099074606181d08763423414891ca85cb27148ee425b80ca0b9205bc0b70f22096a1d7c68126120094a39818c835b26e469187fb0f3219f433f87650ece06b402f802c86cf17447b04359a8fe3bec1d7944b0d110c8611e85472979067e23196aa810302040cf429998aa324c1b88b8a84d33d4c93491e484771ba42ba826483c70d9c13441d7819239f20d2c6bf0fea51c20b9c01905b620bc7a78d7b1ba600640c281892d8e05cc2f088852e7214dc16392bd04b905ce7a78d7b03120a640eb8f4f1af614a406481892d8e078c446807d0dbe05fc8d795e7062e05540b981a50c321bb440291cf0642)) (q (ReplayFast.packedGroup 6 0x5548ca92df06ee54420aad07b12d221644a3885b25da0c8c02086311d260d0491c857322a6271c1938c1a827341ec8878139201e0104318830d04ae215c49f8859128e01b47d7838322a60e0437b9263233207b41ec879f1352120434c413980da3ebc1c1915320f604e401b85d51ea104e60368faf0706454c0f3838120f60f641e9879f06020cb489486f7188209243af919680df1aec092406d870241ec0aa900f00da443c091806f0652161c17e946b0e0a0cdc1a290c102fa3d44155885310be373c8cd858907b501be036910f02aa403c83d803d014e0e0434a86311d3e44a418c825725ae214c42c8857056a23144a38897127e55e48cc806f22a60e143d496a50d820494a9b8139232904963a887590eba1332037c12306560bf4a3586110c121c0438292bd066e44a483d93db1ea20a340378589306d01be83d9129063236d41b9406d82aa403c045907b007a0e0434a863104820c3c18483890dee095c96b915310a6215c42e82b510fa24fcabc919900de44a403683fb232a21440c88aa90dfa18f402a827f218101be0f5907b0c62095c42c89471d3e0cb40c083d7232e1e7c31d807d0e3e1b043f7818a80db41ec187830922a60554807803d0c62095c42b893f2af246640f580c1024a216c41392d7056a0e1c16e80a7070244a403781c7044e08a429784812532157c5658ebf156e17242e1861124921ecc912862902fe1e74036406f807a18c4187825710ae24fcabc885b104e214c96b86f70612029c34a8841108a211c959894d12e201bc3cf815b0d621204a82929882b71b043d788db2a9e002c4bd406f8c62095c42c894700fa1c7c3ae806e82ab41ec191845925ad04e644e942b23164a64144413592ee4652096c08b28b6582a094c337068a2d5c887411980f231ca01dd1431f3243747ff803b0d2a06ec1504095812a51da07dc38f16c9039e3bc8db9033230a2072d84d076a13f480740cf9e8e3c2c2878ef6816f42e47c590d11fd224cc86440b5a26e3e648a180b320c902c6117823315e1026e0ae878080fb18c40584071a4023d92036c06d233901be36087ef0dcd01b6be28f5120f64304887803706720c0c1458192806300c4327806f00ce25bc036406f806226e444d806f0dd20992037d59f00bd01b603880310ffa008492393410c7201bcacf813b019628cc036899b0f7616e424d84df141e135c2a9406d80620084038806f242e4f543fe80cb0c9e09f49a086390dd2567c1d6807d104a12fc2cd849b00da0d6429487bd1c6d01f651997d30aa601f467987b480fb16e41f6406f8ffa00c49a086390dd25384327802100fa529425484a31466301c037888b01365f4c23f801d248a09f40b3855281370e2c41281f7133101be01887fd268218e437484a3180e12a42be8a33294a491c327802113721edc4cd873f07f2026c05a882508da266477d806f016e326475f93231d1e3c846d7835d16b102de1fc80b706ba37b41bb8181042102de92480b70f3623a205bcf21063608045ac40b589461594259843b248a1a7204dd3d5071600742b2407d80fa089411380b50f761ff4504899b0f6e00c49a086390dd201c403e809b016e20940728895253102de9a08639248e0964010865b1df62ed4be9815b248a033c36680b71e424c8c64c85472139033e5758c81170e3144bd4807906961fcc6bf40b580621ff49a086390dd201c416880b507be222c3c7925b01ca5f4c1ac80cf05710396010882515d631d46408b8718a201e406a8371102d02d60188071268218e437487fd00fa026c1e982d1075a1f442909331016a24143a383312dde08f430f825f0f9902d69a08639248e538432793892f9a2ed410c87490aa6007428985eb08f6117a04dc7fd0f221df41a9873f19fe0eac1a8820708a901f63fe8031268218e437494e100e20084104807d0efa1cfc2a283950e52573405a9299013648945758c81170e3144294857080fb08243fe8031268218e4374924729c201c432780211ff602d4be9807d111a026c06090df18862bac63a8b8704521dfc13d8c7b18ee04a403c92f111461e244158c79120603ea05ac38b104a12fc4cc8efb0e8e04e204dc07d01822bac63a8c81170e31f411480d50ac101c6018864f004206b49cd94e12682019c31c946500e208d4112809b276a44e40738aeb18ea32045c3852318f9026e2409139253101c639a88df0f7500c6018802100e2062400f86e913721b4ca7087fd05a2087c1978083013604ec065973b0bc628cc3ed854d01ca145c29880b481cb008406584810dbe228cb24837f06020d4cae590eb1696449a04dc021003e00c437489b90da653840388083079e02e4ae580b508521532041d39b294a032a038c01f0042020c0ee801e80631ba400f809b03ba1ff408c83df0136007c01080310f76246c1e082ca80631ff408c83df0f1e1df404d8031248e538400f897d1116154c3268071304e54ea038d1ad00e24c8c44480e48233026c00f80210c964cc44cd897d03da01b42a982d1242e12fc98340e582c60cca05ac64d00420b442cf818c8137007c0108083a48a10d428d87ba8063007c0108083006210d438740838cfe36fa018c9b91136099200fc9b90dd2007c44d805f04c9007e3748031003e00844dc84e50ffa538404186050c7201ac9228197023204b4c0e809b016a) (q (ReplayFast.packedGroup 6 0x16409e908709d2036417240af9f0a582c90f893b10da209c04582450c4a38942409257015e53dc32f80f100ea03bc0da81bd1b4a125c84683ff10261a5c00887850222045c20e8558819f413484c90970c4a4fec2408499211a25b490f893b2b5a497a015c2d1000600ac00c80cf288e0b0415a815b0bce02dca2382c1027e0ad414881050c62095c96b88531ba2487c0a0896d0761033e7858291204902de9e291e48057000c1688163023e179c05b874b0ee21db43b3972d00560b1425380dd050625a427e84d30ab63d740678f3681bb1d2c31a8f2906460f9427e90c90ab642b4067c743025e0e741bc86808057400415a8cbf0056051c14180cf0646232c06e92d7218e1b549048f8a828f32fc15a832302b6232caf280dd1eb61b5490440b780060b440b19001023e0ad40d48021016e00ac067828302b5033e19188cb25ae431c0a08f8a816f0ad40b181a900421bac3689387023e18d431c82410bce0b0c0678f29218a351c1fe832312d2214c05b8147215a20640b340b7ad5a02da0a3c533064e0e3c1d78212816f3e2c800811f028e06fc05b8797084a431a067d3870c6a09041418f57064625a41fe864700ba214c42f826f066e0dfcb5681671e6e0c9c10d8e63019d059e08a86f71c1620220b1c1a90f2a519432782c90c720ad40e285990ece08ec245835d067e0dec1be92c907720f645da867b033d056e1918f332bca232c0a08f5a82ab43ec14290a8827f43ec1488f3282731ba43758392826b0c9c1a295a9129204a6329980305a5047e7858fdf05063fa2087d0970e764792063d425223902f68539142814b3f7c31685e7212236442768933027e60047c240a38d2a04d204fcfdf0d564152037d4cf0db224c2036d097104253d2017d119050a42b2001c1a905a241ec017919b00da3d4414880372102000c87482b5058226dc860406d805e374c01086df000643a40378fc1013e01b46578097008e587c298849f1f423aa48a9409f805e466c00190e920f60a3c68e912905824f6c43782b280df01cc0178021000643a412582d1056a14dc16082c5058614748608d1d172a01bc0238e230b4d01be017919b0c86467483d8faf01c63d4c5c18add05f2214c02d885f03c6205a036d19d23161a4c83d8faf25326122017c1a9005e01bc00190e9011201b403540898dd22004010805f0fa6169c03082d1052a028a037c02f000643a4125809f19ae06a499295cb1f82017c2519299188e2e1a017c06f017a44a40448689018e00ba044c00321d241ec1918c0d014a403a017c02f011201bc8cb80bd2252000c87486eb0dd221bca70818326a64db4158837f02d20c92063c6eb005e000c874806f0112465c05e912910de53840c1817126a64db4158822513460d4c80d870322a502f600190e920f60a0467f90c0811301bc017800321d241ec0c4912929c20a0466b90c080df00bc5ca800321d201bc894875f232e05fca70889105620734100406f805e00648ce800321d221bc03791530f522e5c40182da80df000c874886f194606248cb907b0c6a02f41b19473201e03940d489251bb20c8c26994ef0b12465408a86ff22a2443a017d07b1ea200dc8ce800321d21a2436f86e90dd600bc03690c100d6015c16882b500de454c05e900f1bb20c8c429885f10fa099c19b837f064e443c3e281ab006202e477a406f8c6a1ea4abf85fd047d01b60018cff21d100be7a8800321d241ec1468c47021e44a2001c0032339008e96481d2800741ec017806d00463d440379153018e041c094912906261a5431887a9023e487c15180030112095c42c8857114a24fc1e392d9036612049f3411f8f52228449d83c725b206cc240811e826b1bdc43583c3281904a60118f5102fa01b2063c06f22a600bc83d8faf01c63ecc90f885324b101be0118f5100da00bc83d806f1f5e3ecc90f885324c205f418c912880df008c7a885d500d9008e036802f0d2a41ec318803700463ebc0379129051a094c429885b243e207415180090112031c8a98ee72b49031e83d802f006e18c40379129051a094c429921f25ee462c34a82a3001201b40118faf225241ec18980370c620a341298857127e216445287a925b20f1c24081b30cee03b403d406f80da008c0e88fae804741ec01b806d005e18c47d9921f10a649a4216825324c2466c860828d0602193c8948c0d12c6048c1a2915300460aa413c406da01e00bc34a907b12d2214c90f8459053d00be83d838100da3ebc09c8129225200bc037919525be544419a80c7051a1f4c7a840c7866e41ec807896910b2225c894831906e60cd41d691290ebe1f4c4258bd280df41ec4bb900e805f41ec0949129063204e41c086950c62090474f8123005e51aca8882ff06560fec3779153070a1ea40638a27055e214c42b893f00de5a92063d07b051a0a041478f5121824e248cd402f8272048c0368faf009a04a4894824d20f6031c14682811ea243040318177069e199c01740c7866e41ec09491290632289c42b893f10b2225c09c806d1f5e1a5409a832b22a64b6424080ab2332031c8cb875f06e5031e0f480c6826b41ec094912906322df2094c13900da3ebc094804d072d04a609c838120f6403c4b48155026a214c43e907b0252311c0c48377232e4b7c2699194826b41eca88813482ab403c09c838100da) (ReplayFast.packedGroup 6 0x5f47af94d710a6249c6fc8693092e471a025d1d308021bdc8ed81490f4e134454494dd238e255401e88eb124e3f1419e868d09322132015c32d000f01440a840018006014420c800329aa00041db913d219636e488a90930096224c0db400180060044a6a80010806066400383f3223242b488290551f22444c313875d0c8600f420086f5073e034c12a8853124e1a9488d4007a9aa066420183ad048e1bdc0038e75216241947cc91412276190c31a803d0802047412a829b10a6215ca69952f067621f4493893f0c0e12048a182e90d2a1a4c1c090dd226e09ac24b800900b644fc0dc824e800f53540738403060e01bc3ae802b18520d540038f8b007a01b2037d097219e3f248eb8339175100ae183875d18520d5481f8007860e070a000c00300225354180800120ca425c81f90550eba002c19c921880030c04a6a802b000200f47cc8f8b1f223f2419c800710c201fa015c63507e60c04a6a806f223242b48828f910c861d74a69952f0c12120488d84d90f4e445c24b91110166198c2d69323005501be180863504aa214ca6a804b0dee0c0431a825510ae24fca6a952f090201b48588f992282450c3219085226e125c89f88cd0f4e55e415790dd0cd23f041e68c7280db54bc31a825510a621f442f806d219e0ce4554977123ae1f3c8dd406d89021bdc31a825510b2251c42d882710a61d740059581073e38f47c590d10f4e1e943d081a1219a1b8424b90c7210a142c24388c880974774865800b227900ae31a829304a90046008800329aa012c0be802a809700aca23804b17fe0cb4036806f02520dfa037c02b288e01b40258bff00ba0cb420182f5003206041bd82d50a560b92036c02b288e0b1c0258bff065a030c213405d865a04d41a282c703f9012e015944700960ca41a694d280970eb4309804b1e363d8c7b28f370c5601740518f3280bb33fca23404b875a184ca23804b212e479488c92db10a6017467f813e80bb1a541e1404b875a184ca2382910c4e426482a8c110f5233fc8268695078624ec4aa96a50cd61c7a015d4d500a200ac663402f9eca1ea47a340118006004402583e900060b44008806f299e00bc498903f0312424c02e806d0666533c49890970312424ca7a8537035101b6017818921261beca6790871fbe026c84b86fb210e062484984471fbe01b43a5837b03f2424454884e90a85026ea679097088e0df427e875b1aad017600194cf212e1bec84384471fbe012c0c1809b20aa0c9c02e409b8006533c84b86fb210e111c84c86250c823f7c0d486df0eb619c4a9e406fa99e00bc84b86fb210e3f7c02583010db224c481f81892126111c4108183107201762329091025e4b7c0fc88e1123900bea678019005e36a41918be6805f533c037805d0db22f9c5b78041299e26f4318825710b64bb40c4971d056a00bc27e80050366026c4a9849d0255026e0d994cf137a4b5c0dd80d7064e422c0aa402fa99e0624b8e802f022a13f40209517041620ec8f288590c62095a02ec019299e01746d48be680bb0c8c00c8da900de18d437d8189299e26f4b8e85030f4e010412b885310b2202c4a392630bf618042ff872b0de61d6c3ab807d1daa46ec86784cd00ba1afc217408f887e3ffa03ad1e1051e44fa015c3e91261004616882b50006179c0089705198e0b0405e887b005601d404790dd051a3cca047c62d0c720ad412b8853243e25b4047828d23de3d6a047d807226d01d605e95e5051a342a015ccc72e0a02f431682c1056a4134b568f852c16487c49d802b0dbe44d492b402b998e18e4110401185a2000c015801100ea424404d809f03521b4437582b7011e118496f409f8136004478d8fdf1042027c27e90932cfe00841c8409f80ea424404d90712cce2dcc1608f1b002201d4848809b213241c43d488210c5a18e415a81c5054e029404f87410ee2424a052c12f073a161c2c481a8813701d4848801121323f7c2f396ad1f0a026c8388797211a10940df409b860242643168f1b064e4154608811501361d2c3b89093250213f4a7d409b864e415408a83f32d5a3e1418090990c5a18e478d82b5270e421c1fe8059025a413467f82c5035240fc375864702ce20dc94080ce80eb004431c8f1b21323f7c2f382b5098a100408b84f3015e026c9c3908700b2029403a83272d5a0fcc82a8f85025a413467f82c5035240fc3758a7f019f424c15684aa814b029483840759e36026c03a808e81374264316874b07c9023e31c809b06fd01d684c862d03c201d404786d10dd623ec1e983d503661e7ca0d40af80221bd47ef8401213218b415a8301107220840f0903f048601d419b8349011e1b443758139056e23ec012938707aa0da4843904d0c8e1174137408fa07e59fc3f4972d210e46c4232407586fe023c00c87670b120b6a008cf1b0bce0ad4a2382c1209a01d400880af21220c0441c834d0842120424e8499212a347c8464011a09a091484c8fdf1f0a582c045886d015e424420081170022016484392bb107102be1808bf9107101d6a2382c1209a091484b8f1b21323f7c2f382b50032033c7c2960b011621b497680af01ba42440828075022a1a8c82a4075904e4bb403a8010820b511c1fe83ff210e423495d842520aa369414e40759f0a01d409b88f31b4a109484640dda5da3c6c20081170022)))) (q (q (ReplayFast.packedGroup 6 0x263b885368003000400180110032534ca97862309020184004805b093a125c3d494d50302450c759805c8013000c008800100c2006421e952f0902534c304862329aa002424e8497001e008c7c29097211a1a4c04692d912762504462894708ce153c99190912a6e1d740c090648047000c0088001003210f4004952f001e120424b94d30c4653545138857127e1ad43008693055e472c3ae8181226d003ea97849d0902534c304862329aa42648f2825110a6202c0bf8f65001e1f3c98991bd0a0e53c2007d4d500563acc0c091428013018400c843d2a5e1204a6986090c0e188ca6a8067094a01b401191e3213247944c581c1007a214c42c824f114a0024006800f01160f1c87e83812a9609ac16090d08047006403387bb00c210f4a97848129a6182431194d5004e008c84a90971a2e00cc1c083c7114a229c4a0895b0d6a1c9430084eb0e3e42443ae84032646067483240338032009c21e80610f76019c01190951a2e54bca6986230c1201b425284811f8241341cc803302fe3c6a011d52f29a6188c304806d094a3d4c42c88a5128e216c4898853101654bc2408b790dbe4f0c348868f0c0217f4a69860929aa0abc3a580510f16008a028c48129aa14a402887cf26264c8c283854f0ad611c426a805500de47848dc8669086101be0e083c7079216a41f18125080901b624094d51f8e3e147e48fcb150a289c275885310ae3f0c405893f0f9e4c4c35a8fb70a0e1804a7882af1dee0624729406780c2006421e952f0902534c30486230932019c84c91e3239a01b487e825110a6216446289472a4a604c2a7932323b101b600c91e32a5e426424c8061087a534c30486070c46094442c8947302660248ec4067803254bc24c87bb00c210f424094d30c12181c31194d500ce126484690950902489c4a0894700da4134037909109d62d0a037c499301101b6028830b0aa228b482a90910a9e0604173815080cf289c5bc8857127e1ad4300869300da472a030c019087a54bc24094d30c46535406b8f4722e241c48b9866510ae24fc03080670f7645bc0378fa30932489c8b1406fa2e245cc9e1860116f201b615786df0e961e2a033c481093a125c7d1810922c5018600c9071087a035c7a394d522e2199442b893f10b6209c42988c5006e45cc744952f0902534c304862302661e9c8b7849d092e17647d191630b5a1234479808d2fbe497c991822922d6155437a81c7210a210431f80de80bb33148a18fcb239a42641d0803d077e03ca015c2af0dea3f0c157803d0c021bd429391d880330064015404b820e0182011d1e13026475a00cc01900a2008c0258b9529aa107cbdf8da30902052c865909323ba477c54287a90e1a2de434186df238e1e2c24b87ba809701449bf804a80b71eac3c1404b8e96006402580d71e8e41c48b69171083642e2025c7731c86030c1be83bc804701449bf92c9172a368cbeb952f0b761204a5283bd0c422804180853b212647748ef87130cd22de200cc01900a221fc302802300ba3bec20f94d5021a1d2c240817d1436012c061849d1b6617b4136404b8e96012c02d405dacae559c64e83790805016e0a58f5f2126477c7e280370f5212e41cd402380a2107c24094d504b22e546d1802300b65efc0a5909323ba477c7e287550e9a1ea41cd8b790d2a1a4433490f705760b045cc405baec25294b09402380a2535420f8b950186127408080ff2fae09b200cc02300b50006001801100320002011c74b00d900660118019005753540154023876e006402880c303f606640b7817b02fe534c30486230c0a54bca6a8cff00ce097c03f8bb504fa09e402a801d056a0b24a3f95e500ba008c0378b9480bb014424084a507961214102856d03ea017474a80e109d62772037c49700de17a42a385ad0e9210ac3bf407f86ae374c0d4405da122475c89d8fc323b247543d384d880330604028937f00320cb4201817d065a326402e8efb107a46dc5d0406f816a394c759875d0346425a00cc0c300321d2c29480510b3236e4196817910fe0b8c204406d8b3236e200cc52900320cb4201816d172a559c025d2c90439006600c8b950a521de4bd9988f04c900660be8529299e0a92000c0110006535400085290032433c3ad82a529aa0064867875b207e0cb486884032192139c37a817d1e5200dc0e88f8b1ea621642ad8947215a171c02590cc803314a4a6a8019065a00aa00cc0190c4e190c12184030eb601b484890990802139c37a806f17aa517449a8693128e42342e3871d212a1aa424b8c7680df01b400c844708a6421c37d8f1a80db00643ad841b080614a402d81d102fa3bdc7ae8f65007a3d4c27386f50ab6216479b89470096171c7b0405ba9aa0a92015c77901b50066a6a91e51daa425c294801922320cac201802b23ae074427386f51f923d4c42c8857128e24fc2b7804b23c2171c30d926680970cac0288a9e8033479484b8635061e094442c8947047247840258fc900321b22025d1e5212e18d4187825110b2251c11c91e11daa029c01e856f00b6472c025810e80b7109424b91d709ce31da025c635061e094442986f704860ffc34990850d76149c32287a50f421332015d1410ef236e4aaa400180060044000818100560fcc196840329aa477486591152126474c8ef883d0c4e190c37b84010096) (q (ReplayFast.packedGroup 6 0x2bac6318b8718a20204640400d8602002c071800300d600b432782c112de5d7c0068017228634b4009401784e2193c4b782c70dd61b444dc807f0062111450e814d02f6051416780a105321d8c01c40138dbe450c8328b4b21b9003612e8bb5228634b4b458c18801700844dc805f0cfa200416882b50da208ec132889b001601ac160807d2bca0e44014896f19425d7c1ec400b80522004368837d004221a411b83d51e8e184c1c8400780061b943e190ea800b06a40028f850816038c0058ef7000e0c0418c831f1a8a0eec7cc8fa30246161c00688c310ba04e46e8802a801b3e1400383191f3235140058ef7000a40140c08fc4800f002c77b81a9000a3e1431b840b002600345f98fc9002e216c42c88c1128e40140118c8d1f8a11140188481254a496c7db879d0a32193400397fd0e9622b4a7095cd08e6089200bc0051f0a18dc20580e304ad00360058ef703523e14002840b09f2141415e8fc51eea06047cc806b001a1c5c7db401383523f2c36f80050816038c7c28fa324b21ea402a801710ae1a4c34a84ff057a24fc7dd8f8f1f8e17e424087a2801706a47e586df000a102c0718f8500163f1427c80131f460c7c00b401380163f140d486df000a102c0718f8500263e640be8f751a8a01647e4807b1f222a94045801f159d022e0098f9900f63e4419381a9000a3e1420580e30dbe002c7e2817d1a8a01647e4805f1eea023453a89772cf624947e18481254a0274a70960680f706a40028f850816038c36f800b1f8a004c7cc817d1a8a01647e4805f1eea607425b87d5022a0cdc018890706fe120492d80b90b95016627c875b089a0562009c00b1f8a3e14002831900b2004c7e4405980b23dd4024800b1f8a1d7c7c28319000a13e40d4805f098e30a47db832b08821f1c7c8405980163f143af8f8506320d7400284f9035212840458acd1f923e4402f8b95185236849ee938924520d44163834f05d6222c45683d8801706a401080051f0a18dc20580e303123e64005831900be05fc0cb92471eea022c02c883b10b2095a02ccf85000a102c2829517022e3f0c75f9299094631da00bd25900aa216430086c480270a3caa9400b9f323e147e48e530015003622286b88017001431980450632267414794eb10a621647db8947000e1c5c2888f8b001613747c84007800a102c7e182bd09c500167c280071f8a00047ba84fd00223ebc002874b0eb63f24a6793871dee112432e40059f9600047ba80111f0a376442d92ed1a8a001c7e284fd2a2e04547c880050366003442c89471202214c46284d31f863ebc2fd879f0f4e3f1c2128fbb09ba50ac283854f0a825f7c2ee8dc2800f3e140088faf00263f0c00394d51eea12bc6a28eed1bb1001e7d78fc9002e016418080071a8901667e4809f00b1005e04f83bb00b1004e7d780131f92027c00b8059813600047ba40178602100c6a240139f5e0044a6a9515299e4dfc7ba8d451dee004c00b8dd929ce214c42c8fb71016217c4a380a509ba50ac38385070a2601642cc84751f1618f4324947524f20cdc05182ff0a0649fc7e385e90b661bac40340599f5e53540088f751bb2214c9bf80171a8a21644a380a509ba144c383942b299e3bdc00994e71f6e016444b86390c6a1d2c3b587711f3201ec1b980ed066e0bfc93f853505ad02969bf801329ce3edc43e94d51eea18d47c886f716ae3f2c93183371f8e10947dd869304465f347c540a380023dd47d7809f1f924dfc00b80111bb2365442d92ed064618d442c894726f23f0c05184dd261e3e4430894d90e9611d2051c0011eea004419186350a0e028c7c8811529dd028e00880011eea37644298faf1b2a216c97683230c6a21644a393791f86027c7e4951509023f2ca678ef726fe004ca738fb700b218e4489881d118a14a4a15854f01463eec24b846f1f8e5ba43d3848308665fc42d5864f0bf61804378963d1f1619840d28ea08147153c7e584812fbe0034a77409f802200047ba8dd91b2a216c976832326f23f0c04f80a50a22028c7e540a589ba48cc7c840a3813e196c00880011eea37644298faf1b2a216c976832310b2251c9bc8fc31f6e03341fe864128a212045428fa301463eec24b8fc70f4e120c2fd86010cd21982051c4230c1202a4a288481118a18d4120845b0d26129449386f703123e44a15854f0ac654940818f8f1b5203ea04fc65b002200047ba8dd910a63ebc6ca885b25da0c8c31a93791f8609042818fc7084a3eec7e583ff0d26028c06685bd013d028e38b85111f16137432194151f21027e0008f751f5e140c7e38fcb002237646ca885b25da0c8c31a93791f8610947dd82411f6e1904331409b80221a147e2809f09e63f0c04d8fca813f00445e8409b80223ebc6ca895d10a618ac12085031f8e10947dd83ff0d26027c7db87171f16190c04d82de813f2574429862b04821904b4d809b8e1a249a046cfc709523f2c92d87a719d1022e7c28fc70a0620d47e5407faf6a2e1203ec30110f60664662812308a901be1ef851704b501b63158d8880cf102c0004061846a220c467405d8312039202ac7a900f901460c4841300a21adc26140518a0a2d7201ec497239900e627791b4806741c47ef9099209a1ea434a85050d5d00ae12982691bed009e2058194804700e420b40198eba2e52007c2f31951) (ReplayFast.packedGroup 6 0x374c00f835d051e00e4777812723bd00e600f803f06ba002c205803905da01aa01cc00b00721144acf8f648073007c01d803e803f450c01c801f009100e600580450c56196c36f91df089a014486889bd308a24dc460841709f600e2028c00b2b3e196c8ef844d016e2e1201cc1d1204d007e8a190990cb6189c0288039003d014622881891ec9007e868800b0dbe3864240871903a23d9400f9026809342648de803f22861b7c0c484431ec900fe8de840b2132002c053865b03ae189c36f828f2ae624e442e89928077196c00a8039a13214a48a1818919f602dc328814e806b426432d86df006a112c8de40358a525f4c00a97e502150096039865b016e5a44228871700064764c00834123c5008e039865b016e00d436f8643003e5a4422880033002478c191834100da47643a5820f0a22367a00fc0730cb602dc01a86df0ce900768ec8b472235006e5679026802b5f4cc02807e8027585c4c4400da13256bc813400b800e0b42004c02d0a522f4c12e815d08f2584a003c6d1004226e4009800700be19f4400867f0016102c11d82650022226c3c98fa1001a0d740048add17062e5c5c7822f12f222cc490949d26a62e42006c0070da2004c02f82650fa21954294800b081600444dc823b11363e849648bd2800f0054009801d172a001c32d86d10dd62e140188b970e2a2df400686390b3211d4a6a8331141a36343258742802b007400a8b870026007400d80311709006e00994cf09520084922801d29c2008c00d947f003d006e009981d000e533c00e89b90c9a0e34032815f0036074a011c013299e128c25486eb0042491400e94e10da205fc0c2801f28fe11ac07495d30c9a01bc6fa88850d0e4b942b493770b89007e254888f02a6074a00ec0130042007492280110816001c00a8023155601fc1008a8f004a00c450e8069003d009625494e100fe08045478031066a057450e815301d222b2011c021032e4914008840b29c21b444dc804902fe05dc07584c719ca607443c801e803b004420580070026491c32d86d100425c14375807d001a0e4400e4007804a00442058023095215f4003835d007205f402e8c1280730094008840b004612a42be800706ba004c32d96ab001a00c4090402b80f2113c6324023800e009400a801e800f009401188050e120014008803f0816005436f935300d2151c0c087e318ee01441608efb000e449a011c80500261c2401280110816538436894a5277212a425185ad26a608f401581750a8e06045db835b11ca014c23f802328fe03a41ec8e9105ed00ae9a9823d02ea151c0c0835b11ca11fc5748412804b2e14009803115a62e2a011d071201225dc8b540138a6e19440098b9500460d745c28b8326f62e42011c53700262e5436881ff0ca2374c9f18023170a2e0c5c889830a7a10147d082872e460972011c537002619441d6898280271b440ff86510a6e374c00a82b500420014008840b007e007c25480231262331c16382c1032e018c0438049004a00ac1ee926b06020974009402b8b6a07940ec83f90b9e34cc0a18e32804b023c4988cc700c6004420584a9000a055c01d81bb0402030436d95ed053213c41d940238022102c00a85370ca2007c25186d103fe008c0128c071f8249dca23818902fa060cb8e93770e05009601180110816005429b8651003e12a42be835d2d561b440ff93e3004200140129277031a511c10a820d02fa0ea40f783ea804b0044205817306ba4f8c32c92bb074a00940be84db10ca0d82012c011004e00fc20586df17fe5aeca5880b7010a20a2011c0110816005429b8651003e12a42be835d2d5605cc36881ff1ba64f8c0118025176a4aec75e9610804b004420580150a6e194400f84a90afa0d74b5581730042008c17b84a30da207fc6e9818d197e511ca5d97fd031246b4307862e804700442058cff05862904a23901b1249007e6318c511902629c63e40158da2001400a801f0a6e07fc01180ab09220042011cdd327c600945c280231c1e0d74100825d075a5c8c7d04025800a004420582e1092627ac05b828f22865aac0c4844d0f99007e2409515003d008e5c18b91149a2e5a00fd2990902002ca70925b2b9a0014001849325260054010801f00462f8c23b806128fd008e2af91d909de0a64609401f890221241ba801f0be9005624086512a2a194424086d1004226e4002800300164a6492d849329c25734015847d102a11dc0118015004a4914947947f0402193ca328efb015a450c0bc8320805700842af85b123b213bc1b5402380064a94240865b00165384010847d248a003200fcbe1314e103a006c3010016491c006801d81c6000c36f92951eca3c6c58480912cf61a4c27784ff1e163d6c7ae83c51ec1003637586d1001653840ca8003004200341ae8377003a007c01184a9094615f401582191f820634a5d8cf502a611fc447855f1826104c0e9402b80420d4c18a822b018200ac0e78c4f14e630c463893530a8e12c4bad402b81820084115844f005601e45c18b7f172a584cbad402b80421b7c57a81f115e65d74572402395d6318c03c8b86803f000c0028481254a496c170849305b24a3cae683f505861dd4737401da9c2000c5da82c72f9a51fc00e801f090211ec952401f86ba007cc0e855318c659dcb55401f804214a43ba88791866))) (q (ReplayFast.packedGroup 6 0x1ba43fe879f00421b7c0e9813b01960044519849d004e1f6c00c88bd127e17e484c91430632077a00cca5718121042006c031000a17741ae96aa800b00143fe802105a22f240038083006231b2002c2d1000e00140068019001e2e441b88365194e00a461c400f8dd600840074019801a001437580070042316c007c069242e0d74964981d277a08f4ad0825d0aae5a8a006c0050dd6001c368800d18b600640348c6100b60eb45c1801108161b7c0f88021019604ec00785ad005e2edc3ed836d0ab900665c180110dbe07c400380a70002008403480cb018212041018867001e03dc14b882d255a59ec0e5400f80f2313a006c007014e0084006800f172232a400887ed006600acb55400f800e029c01080690196030411583ef1166211c10181c903360bbc577400d800a001c0068b912c265ab4a1e8003170e2e2c2068b84801b0eb400289b9003200349648ca90236003c01793250aea0224a404019801a005615f83ad000e029c010801500d232a400f802f05da51fa00ac0c10d161cb41df88b32b822bd2006c021001a2bc457a83bf00d20302006c0792d5601a45394005800e029c000802127c6478429b93d70ca21f946538c5b17222bc40588371130a0fdc06a88b3190e20cc25f80f71476126cbdd917101960b04a40800e8003008436f865b27c6000416886d1000e14dc9eb865103fe029c3f2800d000a005400c8c5b17222bc405883f705223a6a00cd27b00450056147820104ba584cb7c8fa0802707c400e8c60800b003432d82d1000e029c36881ff0ca214dc000800500421b7c3d68cad172e32a457a80110522098c022848f09ea02ea006c0150cb60b449eb87e5000e029c36881ff0ca214dc15a800100421b7c01c8035002601cc1489269086e006407c88570582000c49f800c80271b7c32d800105a21b440ff8007014e008429b865127ae1f9401c8035002600548048041000a3d1c06b800300320a3c0124039994e316c5c88371052200ca01ad3ab00472e0c0f88c610522007607b8231241a501a00ac65b05a24f5c3f28007014e1b440ff86510a6e000400293e300421b7c1d680150006011400c8291051e008c51d8033004a00745b780751ec251fc07492bb026100ce62d8af11d360fc2012c48f25de008436f83e1116e5e1445988ab089a20cc20a80f70d221a3c579875306bd008e000865b05a2194436881ff075a00849f18007002a000c00c828f05224f5c3f280a7000a1b7c25f801f003a15f4247849f18a2076c3ef8c74803f316c57887df190d00769d581f101ea314a00ccb8317222e5c0c793aa802b0eb4205804f02821b24008801517062e442c193aa8027196c16886d103fe001c000800527c600840338003008a004c061804d00421b7c99480cb018a391c24080990fc20ea420a83eb02c9004e00c801307cd003632d920b0002001431393e300421b7c00684c912fe12645dd90e48033011ca4480c8802b26e42bc93d3242d003692f84c921e1000600580050c4e1b7c00e80151fbe0064025904d0d2a0004006841524ae24ec90f84592439006632d80151fbe0744663865b002a3f7c0e890651ba6161400c4015803a001436f801f3002000c02180150902126c8468693082900560108133003e0054c0080030086007436f871914ba58dc01180fd0065008e32d8f1b003e60040018043003a189c36f903f288e19d200ac01f002a60040014015802a419400e86270dbe010c012848129fa22ec406959f004500962058047003a001401086df074e589c116904b08290056012801500050096c00801e802b196c6638f1b0dbe007409985e70c4e419433a903f003e4f8c010840b002a120411680cb2c6e026461e8c0720e252043fe8fa0802b196c78d86df003a04cc2f386270cea40fc7178015210d007e00f90948047196c81f89293089007e00e80050c4e008436f87a70046000c0a0908d0d26122400f86ad2122174c49d40238266010c3ee85250d2a0c04410883902c2413200fc7a70d2612243ee86ad002224f44069573308a17dc843903f0eb61c5c849401d800a196c31393e300421b7c00e801f1e3652c4228845302820004849908d1fbe0364c008693090242543d386ad127623ac30190910a2247443048f00803f0bb400ec0a7000a196c6e993e30042075c2f79087028201cc223986f212606249fd9801012a41942c2909524de50f43d3875d1b022c346cc853f2a2500362058005004208b436185f2800b4264002800d0069004e0618248801b00140129143003e000c32d80211b520004759887b182a4342002c0252286007c00880030c56008436f8001204e01040028f651b521b5c8684005804a450c00f80110c560004006885b104e409c18b80390006196c0399691003a004c002401d803e000481380230071004e06c84810082004c0de91e3092e47344118077007a045c08a801c804b00e400f8011000618ac32d86df06ba06247b2803700765a4400080d9204e0094002800719f655b4868885310b62154321805710be209c40694750ce6292407880ef02260c8c01ec481002606f48f1892b0079009600f803b0002409c01c81891eca008e31580250046434201dc039031200d67b280370072007c008862b0dbe55b442a880d308a00d48684039a3be007c008865b1bd61d6c5ca401f8cb6) (q (ReplayFast.packedGroup 5 0x3c00b835d00221eec00580a700422bd407b883111620b44630822f25120fbc65492c90029004600b835d0016029c0078021075a004457a8c6101ee08bc20340118002000c008840b0016004c01887d31e362b3c785401780060044005800f0816008400c8013002e21ec065801b19060f4460f401b8816008413983a700e10066000800b014e003c37580210f76331457a8c2b18c203dc19a822f1062247c9de80c3195202fc130401780060044205801310f612043e98f1b1ec258347854013804256943908d08801f004c00783670fa6002a007c00f0bba000c008802105a2001c00b835d03a200ac00c87a70036426200cd095159e408a00bc073017a1e9ca1f913e8027016c25d400f8002001400180110dd64ef427f8c8e80134ef4234807918d9000e004800300020b44b5680068013102c010800115ba1bac1688b83000e029c004867d170a00c45cb87ed00260d740078b91005212b45bf8b8d071a4b34a3f8b8880272e1456e8b83045e0fdc459883301ee113c964814e8013000437482d1000e008456e8b83014e2e543f98009130a03545c497ef0816034411783f7116620cc07b8013065e005c1da8b8a802f2e0c2948187029e1014a02857d0009004e03980010dd20b4400397ef28fe0084016806b0a52146477d814f0cda325a004cb83172a1fcc1688007014e008456e835d040209740ae800901ee20c445896cb075a0cd4061824919ea19b4922802c8013000412e820106ba0b442058073005a01ac4b280168003000401091e5212e18c416886d1000e14dc32881ff0032478400984810746032c4b983a72c6e05040d990251ec645c4001831d08ae00740a7835d0011007600c82d1000200848f280130746001c24083a71ec647844b990250282000c84b963722e22b5442d88c10ca237c4015851480270064002800123c20b4400380a70da207fc29b909723ca1b7c00e835d24f62e0c6308c5f18a2004c008849b006e1c4c77e91ca80330b4436881ff0ca2001c15a8001212e4f8c2be8019003a007c87d82c10586008c5c88b970b3a160c5c3818f01825b0c24c80028047025c01089b90022511c20580470e320db424f8e231f81007e000909723ca1b7c264893b12861fdc90f88c1002248742e0401d85a214dc000909723ca374c36f91410402097418092bd058243ec34a8b4b2aee01140084019800247941d1800123ca008424a848f1f920504001400d8ffa00845e482d10dd226e4003800d00321c6c36987d3005900660068031003201fc89f4019801a001c018802100321204b1b8973198a0cd460e4019801a001c00285dd003216fc15c40198062) (ReplayFast.packedGroup 3 0x1a90042000c00080070012002c053800f000a33140068ae3008e0cd40f497f91c8e024a002c00b014e003c000857d000a00841ae927b15cd003e000857d001200141189407123e20c4003800301ee01cc03c800d06ba00042be80050bba5aaa006c0c70f5202f2004c007000215f4006800500422bd400580a718c21fe493d8a4b06ba080406a8335191207a42cd4007800215f400283ad2756003401086df05a231840f880070fd6029c51d8a4b097e03546294001800600043758011001e003493780310f1e0024635857f18cd003e008800f0006008408c8af48023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38330 : (runProg 6 (evenMask 217) (s38330,get4 s38330 0) p38330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h58 h76 h82 h84 h86 h88 h96 h100 h104 h106 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),Z7112,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3557,(R Z7254 u82 82),(R Z165 u12 12)⟩,⟨Z972,(R Z4582 u100 100),Z972,Z972⟩,⟨Z1924,(R (R Z5388 u22 22) u86 86),Z1924,Z1924⟩,⟨(R Z2694 u100 100),Z6476,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u88 Z382 88),Z3730,Z7567,(R u88 Z382 88)⟩,⟨Z1288,(R (R Z4852 u96 96) u106 106),Z1288,Z1288⟩,⟨Z2154,(R Z5608 u100 100),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6735,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z607 76),Z3950,(R Z7728 u118 118),(R u76 Z607 76)⟩,⟨Z1447,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1447,Z1447⟩,⟨Z2350,Z5837,Z2350,Z2350⟩,⟨(R u63 Z3127 63),(R Z6907 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7153 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R (R Z4308 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1761 u100 100),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6196 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3598,(R Z7287 u82 82),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z4648,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1972 u104 104),(R (R Z5410 u22 22) u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2745 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,Z7639,(R u65 Z437 65)⟩,⟨(R u58 Z1307 58),(R Z5071 u84 84),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2237,(R (R Z5714 u96 96) u100 100),Z2237,Z2237⟩,⟨(R u58 Z2988 58),(R Z6761 u82 82),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4142,Z7755,(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5225 u84 84) u100 100),Z1493,Z1493⟩,⟨Z2366,Z5958,Z2366,Z2366⟩,⟨(R u58 Z3182 58),Z6984,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z7183 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4454,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1820,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1820,Z1820⟩,⟨(R u49 Z2597 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z288,Z3639,(R (R Z7355 u40 40) u104 104),Z288⟩,⟨(R u88 Z1156 88),Z4694,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z5523,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6603 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3814,(R (R Z7670 u40 40) u104 104),(R Z485 u12 12)⟩,⟨Z1364,(R (R Z5087 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2265 u12 12),(R Z5752 u96 96),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,(R Z4202 u84 84),(R Z7792 u118 118),Z691⟩,⟨Z1519,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1519,Z1519⟩,⟨(R Z2395 u106 106),Z6008,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3238 63),(R Z7014 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z7229 u82 82),(R u65 Z116 65)⟩,⟨Z926,(R Z4534 u96 96),Z926,Z926⟩,⟨Z1892,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1892,Z1892⟩,⟨Z2655,(R (R Z6423 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u79 Z340 79),Z3682,(R Z7432 u118 118),(R u79 Z340 79)⟩,⟨Z1247,(R (R Z4777 u84 84) u106 106),Z1247,Z1247⟩,⟨Z2135,(R Z5552 u106 106),Z2135,Z2135⟩,⟨Z2860,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z550 79),Z3860,Z7702,(R u79 Z550 79)⟩,⟨Z1396,(R Z5156 u100 100),Z1396,Z1396⟩,⟨Z2327,(R Z5783 u100 100),Z2327,Z2327⟩,⟨Z3091,(R (R Z6865 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z711,(R Z4246 u84 84),(R (R Z7827 u40 40) u104 104),Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5278 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u40 40),Z6080,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3261 127),(R Z7047 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R (R Z7121 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R (R Z4280 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6152,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z194,Z3572,(R Z7260 u82 82),Z194⟩,⟨Z979,Z4592,Z979,Z979⟩,⟨Z1932,(R (R Z5396 u22 22) u86 86),Z1932,Z1932⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6505 u40 40) u104 104),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z393 88),Z3739,Z7575,(R u88 Z393 88)⟩,⟨Z1293,(R Z4887 u106 106),Z1293,Z1293⟩,⟨Z2191,Z5640,Z2191,Z2191⟩,⟨(R Z2961 u122 122),Z6740,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4012 u100 100),(R Z7739 u118 118),(R u76 Z611 76)⟩,⟨Z1465,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1465,Z1465⟩,⟨Z2354,(R Z5842 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z7158,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4336,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R (R Z5338 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z256,Z3613,(R (R Z7300 u40 40) u104 104),Z256⟩,⟨Z1069,(R Z4656 u106 106),Z1069,Z1069⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5414 u22 22) u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2761,Z6548,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R (R Z7645 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1317,(R (R Z5075 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2242,(R Z5723 u96 96),Z2242,Z2242⟩,⟨Z3018,(R (R Z6772 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R Z4164 u106 106),(R Z7761 u118 118),(R u79 Z657 79)⟩,⟨Z1497,(R Z5232 u84 84),Z1497,Z1497⟩,⟨Z2372,Z5980,Z2372,Z2372⟩,⟨(R u58 Z3195 58),Z6989,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R Z7193 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4474 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1827,(R (R Z5359 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2621 113),Z6304,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3647,(R (R Z7377 u40 40) u104 104),(R Z296 u86 86)⟩,⟨(R u88 Z1162 88),Z4706,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2087,(R Z5533 u96 96),Z2087,Z2087⟩,⟨(R u63 Z2826 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3826,Z7679,(R u76 Z496 76)⟩,⟨Z1371,(R Z5104 u96 96),Z1371,Z1371⟩,⟨(R u76 Z2278 76),(R Z5759 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3068,Z6834,Z3068,Z3068⟩⟩,⟨⟨Z695,(R (R Z4214 u84 84) u100 100),(R (R Z7799 u40 40) u104 104),Z695⟩,⟨(R Z1526 u22 22),(R (R Z5266 u84 84) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2399 u106 106),Z6030,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z7234 u82 82),(R u65 Z127 65)⟩,⟨Z939,(R Z4556 u100 100),Z939,Z939⟩,⟨Z1897,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1897,Z1897⟩,⟨Z2664,(R Z6444 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z346 79),Z3688,(R (R Z7446 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1260,(R (R (R Z4789 u22 22) u86 86) u100 100),Z1260,Z1260⟩,⟨Z2140,Z5558,Z2140,Z2140⟩,⟨(R u88 Z2892 88),(R Z6666 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R Z7710 u118 118),(R u79 Z557 79)⟩,⟨Z1403,Z5164,Z1403,Z1403⟩,⟨Z2331,(R Z5788 u100 100),Z2331,Z2331⟩,⟨Z3107,(R Z6876 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z715,(R (R Z4258 u22 22) u86 86),(R Z7846 u118 118),Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5284 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,(R Z6104 u82 82),Z2492,Z2492⟩,⟨(R u63 Z3266 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7131,(R u1 Z18 1)⟩,⟨(R u79 Z746 79),(R (R Z4290 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1733,(R (R Z5323 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u113 Z2531 113),(R Z6174 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z213 1)⟩,⟨Z986,Z4604,Z986,Z986⟩,⟨Z1942,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1942,Z1942⟩,⟨(R u49 Z2705 49),Z6510,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R (R Z7605 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R u58 Z1298 58),(R Z5059 u84 84),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2217,(R Z5663 u100 100),Z2217,Z2217⟩,⟨(R u58 Z2976 58),(R Z6746 u118 118),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u76 Z615 76),Z4028,Z7744,(R u76 Z615 76)⟩,⟨Z1479,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1479,Z1479⟩,⟨Z2358,(R Z5849 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z7164,Z35⟩,⟨(R u15 Z767 15),Z4356,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3617,(R (R Z7336 u40 40) u104 104),(R Z271 u22 22)⟩,⟨(R Z1074 u86 86),(R Z4666 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1999 u40 40),(R Z5420 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2776 u22 22),(R Z6562 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z455,Z3774,(R Z7650 u118 118),Z455⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5079 u22 22) u86 86),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2247,(R (R Z5733 u96 96) u106 106),Z2247,Z2247⟩,⟨(R u63 Z3025 63),(R Z6777 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4176,(R (R Z7769 u40 40) u104 104),Z669⟩,⟨Z1503,(R Z5238 u84 84),Z1503,Z1503⟩,⟨Z2378,Z5988,Z2378,Z2378⟩,⟨Z3213,Z6996,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7217 u82 82),(R u65 Z70 65)⟩,⟨(R Z886 u22 22),(R Z4488 u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1834,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2632 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3654,(R (R (R Z7381 u40 40) u104 104) u118 118),Z300⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4720,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2108,(R Z5542 u100 100),Z2108,Z2108⟩,⟨(R u127 Z2841 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z510 u106 106),Z3831,Z7689,(R Z510 u106 106)⟩,⟨Z1382,(R Z5127 u96 96),Z1382,Z1382⟩,⟨Z2300,(R (R Z5769 u100 100) u106 106),Z2300,Z2300⟩,⟨(R u58 Z3075 58),(R (R Z6841 u40 40) u104 104),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨Z703,(R Z4222 u84 84),(R Z7813 u118 118),Z703⟩,⟨Z1545,(R (R (R Z5270 u84 84) u100 100) u106 106),Z1545,Z1545⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6052,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7032 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R (R (R Z7241 u40 40) u82 82) u104 104),Z139⟩,⟨Z960,(R (R Z4564 u100 100) u106 106),Z960,Z960⟩,⟨Z1906,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1906,Z1906⟩,⟨Z2668,Z6456,Z2668,Z2668⟩⟩,⟨⟨Z364,Z3704,(R (R Z7461 u40 40) u104 104),Z364⟩,⟨Z1273,(R (R Z4795 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2145,(R Z5571 u106 106),Z2145,Z2145⟩,⟨(R u58 (R u49 Z2914 49) 58),(R Z6714 u82 82),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u76 Z599 76),Z3878,(R (R Z7715 u40 40) u104 104),(R u76 Z599 76)⟩,⟨Z1412,(R Z5177 u106 106),Z1412,Z1412⟩,⟨Z2341,(R Z5798 u106 106),Z2341,Z2341⟩,⟨Z3117,(R Z6884 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z719,(R (R Z4263 u22 22) u86 86),Z719,Z719⟩,⟨(R Z1628 u24 24),(R (R Z5295 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2503,Z6124,Z2503,Z2503⟩,⟨(R u63 Z3270 63),Z7096,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R (R Z7138 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R (R Z4300 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1737,(R (R Z5328 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R Z6188 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u65 Z227 65)⟩,⟨Z1037,(R Z4624 u106 106),Z1037,Z1037⟩,⟨Z1957,(R (R Z5404 u22 22) u86 86),Z1957,Z1957⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3758,(R (R Z7615 u40 40) u104 104),(R u1 Z420 1)⟩,⟨(R u58 Z1303 58),(R Z5064 u84 84),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2224,(R (R Z5708 u96 96) u100 100),Z2224,Z2224⟩,⟨(R u58 Z2981 58),(R Z6753 u82 82),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4126 u22 22) u86 86),(R (R Z7750 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1483,(R (R Z5212 u84 84) u100 100),Z1483,Z1483⟩,⟨Z2362,Z5871,Z2362,Z2362⟩,⟨(R u127 Z3165 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z7177 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4436,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R (R Z5348 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2570 113),Z6256,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z277,Z3632,(R (R Z7346 u40 40) u104 104),Z277⟩,⟨Z1142,Z4680,Z1142,Z1142⟩,⟨Z2016,(R Z5510 u96 96),Z2016,Z2016⟩,⟨Z2806,(R (R Z6576 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z481 u12 12),Z3800,(R Z7665 u118 118),(R Z481 u12 12)⟩,⟨Z1343,(R (R Z5083 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2254,(R Z5747 u96 96),Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6818,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z686,(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z7778 u40 40) u104 104),Z686⟩,⟨Z1510,(R (R Z5248 u84 84) u100 100),Z1510,Z1510⟩,⟨Z2388,Z5998,Z2388,Z2388⟩,⟨(R Z3227 u118 118),Z7004,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R Z7223 u82 82),(R u1 Z92 1)⟩,⟨Z917,Z4512,Z917,Z917⟩,⟨(R Z1844 u40 40),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2636 113),Z6410,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3666,Z7423,(R u79 Z328 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4752 u22 22) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2130 u106 106),(R Z5547 u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2850 127),(R (R Z6643 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3848,Z7694,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R Z5148 u100 100),Z1392,Z1392⟩,⟨Z2318,(R (R Z5773 u100 100) u106 106),Z2318,Z2318⟩,⟨(R u58 Z3084 58),(R Z6854 u118 118),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨Z707,(R Z4232 u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),Z707⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5274 u84 84) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6064,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7042 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z160,Z3542,(R (R Z7246 u82 82) u118 118),Z160⟩,⟨(R Z965 u84 84),(R Z4572 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,(R (R Z5384 u22 22) u86 86),Z1919,Z1919⟩,⟨Z2672,(R (R Z6467 u40 40) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3719,(R (R Z7470 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,Z4817,Z1283,Z1283⟩,⟨(R u58 Z2150 58),Z5583,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u49 Z2927 49),Z6726,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z603 76),Z3884,Z7723,(R u76 Z603 76)⟩,⟨Z1424,Z5190,Z1424,Z1424⟩,⟨Z2345,Z5807,Z2345,Z2345⟩,⟨(R Z3121 u122 122),(R Z6902 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z723,(R (R (R Z4270 u22 22) u86 86) u96 96),Z723,Z723⟩,⟨Z1659,(R Z5301 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2510 49),Z6134,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z7102,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),Z7115,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R (R Z4277 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5313 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3560,(R (R Z7255 u82 82) u118 118),(R u76 Z172 76)⟩,⟨Z973,(R Z4584 u100 100),Z973,Z973⟩,⟨Z1929,(R (R Z5389 u22 22) u86 86),Z1929,Z1929⟩,⟨(R Z2695 u84 84),Z6482,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3733,Z7568,(R u88 Z385 88)⟩,⟨Z1290,(R (R Z4861 u100 100) u106 106),Z1290,Z1290⟩,⟨(R u58 Z2155 58),(R (R Z5610 u100 100) u106 106),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u113 Z2955 113),Z6736,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z3986 u22 22) u86 86),(R Z7730 u118 118),(R u76 Z608 76)⟩,⟨Z1452,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1452,Z1452⟩,⟨Z2351,(R Z5838 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R Z6908 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z7154 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R (R Z4310 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5334 u22 22) u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2541,(R Z6200 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3601,(R (R Z7288 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R Z4650 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5411 u22 22) u86 86),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2750 u118 118),(R (R Z6543 u40 40) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7640,(R u65 Z440 65)⟩,⟨(R u58 Z1308 58),(R Z5072 u84 84),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2238,(R (R Z5715 u96 96) u100 100),Z2238,Z2238⟩,⟨(R u58 Z2989 58),(R (R Z6762 u82 82) u118 118),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4146 u96 96),Z7756,(R u79 Z647 79)⟩,⟨Z1494,(R Z5226 u84 84),Z1494,Z1494⟩,⟨Z2367,(R Z5962 u82 82),Z2367,Z2367⟩,⟨Z3186,(R (R Z6985 u40 40) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7184 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4456,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,(R (R Z5354 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z291,Z3641,Z7356,Z291⟩,⟨(R u88 Z1158 88),Z4696,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R Z5525 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2820 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3816,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u76 Z486 76)⟩,⟨Z1366,(R Z5092 u100 100),Z1366,Z1366⟩,⟨(R Z2266 u12 12),(R (R Z5754 u100 100) u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3061 127),(R Z6827 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,(R Z4204 u84 84),(R Z7794 u118 118),Z692⟩,⟨(R Z1521 u22 22),(R (R Z5259 u84 84) u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2396 u106 106),Z6012,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R Z7230 u82 82),(R u65 Z117 65)⟩,⟨Z934,(R Z4538 u96 96),Z934,Z934⟩,⟨Z1893,(R (R (R Z5373 u22 22) u86 86) u100 100),Z1893,Z1893⟩,⟨Z2656,(R (R Z6424 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u79 Z341 79),Z3683,Z7436,(R u79 Z341 79)⟩,⟨Z1248,(R (R Z4785 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2137,Z5553,Z2137,Z2137⟩,⟨Z2870,Z6654,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z551 79),Z3861,(R (R Z7705 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1398,(R Z5158 u106 106),Z1398,Z1398⟩,⟨Z2328,(R Z5784 u100 100),Z2328,Z2328⟩,⟨Z3096,(R (R Z6866 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z712,(R Z4250 u84 84),(R (R (R Z7828 u40 40) u104 104) u118 118),Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5279 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6084,Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z7048 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z7122,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z4282 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z6154,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R (R Z7263 u82 82) u118 118),(R u1 Z200 1)⟩,⟨Z980,(R Z4593 u106 106),Z980,Z980⟩,⟨Z1933,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1933,Z1933⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6506 u40 40) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z396 88),Z3741,(R (R Z7581 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u58 Z1295 58),(R Z4888 u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2210,(R (R Z5653 u96 96) u100 100),Z2210,Z2210⟩,⟨(R u58 Z2966 58),(R (R Z6741 u40 40) u104 104),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u76 Z612 76),Z4016,(R (R Z7741 u40 40) u104 104),(R u76 Z612 76)⟩,⟨Z1470,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1470,Z1470⟩,⟨Z2355,(R Z5843 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3151 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z7159,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4344 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,(R (R Z5339 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u49 Z2545 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z262,Z3614,Z7321,Z262⟩,⟨(R Z1070 u86 86),(R Z4658 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R (R Z5415 u22 22) u86 86),Z1977,Z1977⟩,⟨Z2767,Z6550,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z449 65),Z3769,Z7646,(R u65 Z449 65)⟩,⟨Z1320,(R (R Z5076 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2243,(R Z5727 u96 96),Z2243,Z2243⟩,⟨(R u63 Z3019 63),Z6774,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4168,Z7763,(R u79 Z658 79)⟩,⟨Z1499,(R Z5234 u84 84),Z1499,Z1499⟩,⟨Z2373,Z5982,Z2373,Z2373⟩,⟨(R u58 Z3196 58),(R Z6990 u118 118),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z7194 u82 82),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4476 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R Z5361 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3649,(R (R Z7378 u40 40) u104 104),(R Z297 u86 86)⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨Z2089,(R (R Z5535 u96 96) u106 106),Z2089,Z2089⟩,⟨(R u127 Z2834 127),(R (R Z6634 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z497 76),Z3828,(R Z7680 u118 118),(R u76 Z497 76)⟩,⟨Z1375,(R Z5105 u100 100),Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R (R Z5761 u100 100) u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨Z696,(R (R Z4216 u84 84) u100 100),(R (R Z7800 u40 40) u104 104),Z696⟩,⟨Z1532,(R (R Z5267 u84 84) u96 96),Z1532,Z1532⟩,⟨(R Z2400 u106 106),(R Z6036 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R (R Z7236 u82 82) u118 118),(R u65 Z128 65)⟩,⟨Z940,(R Z4560 u100 100),Z940,Z940⟩,⟨Z1899,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1899,Z1899⟩,⟨Z2665,Z6450,Z2665,Z2665⟩⟩,⟨⟨Z349,Z3697,(R (R Z7454 u40 40) u104 104),Z349⟩,⟨Z1262,(R (R Z4790 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u58 Z2142 58),(R Z5559 u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u88 Z2903 88),(R Z6668 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z593 76),Z3868,(R (R Z7712 u40 40) u104 104),(R u76 Z593 76)⟩,⟨Z1405,(R Z5172 u106 106),Z1405,Z1405⟩,⟨Z2338,(R Z5789 u106 106),Z2338,Z2338⟩,⟨Z3114,Z6878,Z3114,Z3114⟩⟩,⟨⟨Z716,(R (R Z4259 u22 22) u86 86),(R Z7849 u118 118),Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5292 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,Z6110,Z2493,Z2493⟩,⟨(R u63 Z3267 63),Z7062,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z7132,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R (R Z4294 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1734,(R (R Z5325 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2532 113),(R Z6176 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z990,Z4608,Z990,Z990⟩,⟨Z1943,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1943,Z1943⟩,⟨(R u49 Z2706 49),Z6514,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R (R Z7612 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1299,(R Z5061 u84 84),Z1299,Z1299⟩,⟨Z2218,(R Z5669 u100 100),Z2218,Z2218⟩,⟨(R u58 Z2977 58),(R Z6748 u82 82),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u76 Z616 76),Z4032,(R Z7746 u118 118),(R u76 Z616 76)⟩,⟨Z1480,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1480,Z1480⟩,⟨Z2359,(R Z5850 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,Z7167,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4378 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R (R Z5343 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u58 (R u49 Z2549 49) 58),(R (R Z6226 u82 82) u118 118),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R Z272 u22 22),Z3618,Z7338,(R Z272 u22 22)⟩,⟨Z1075,(R Z4668 u106 106),Z1075,Z1075⟩,⟨(R Z2001 u40 40),(R Z5424 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2777 u22 22),(R Z6564 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z459,Z3794,(R (R Z7653 u40 40) u104 104),Z459⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z5080 u22 22) u86 86),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2248,(R (R Z5736 u96 96) u106 106),Z2248,Z2248⟩,⟨(R u63 Z3036 63),(R (R Z6786 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,Z4178,Z7770,Z671⟩,⟨Z1504,(R (R Z5240 u84 84) u106 106),Z1504,Z1504⟩,⟨Z2382,Z5990,Z2382,Z2382⟩,⟨Z3219,Z6997,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3488,(R Z7218 u82 82),(R Z87 u82 82)⟩,⟨(R Z887 u22 22),Z4496,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1838,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2633 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3656,Z7389,(R u15 Z308 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4724,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,(R (R Z5544 u100 100) u106 106),Z2121,Z2121⟩,⟨(R u127 Z2846 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z3832,(R (R Z7690 u40 40) u104 104),Z512⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨Z2312,(R (R Z5770 u100 100) u106 106),Z2312,Z2312⟩,⟨Z3079,Z6842,Z3079,Z3079⟩⟩,⟨⟨Z704,(R (R Z4226 u84 84) u106 106),(R (R Z7818 u40 40) u104 104),Z704⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5271 u84 84) u100 100),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7034 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3538,(R Z7243 u82 82),Z141⟩,⟨Z961,(R Z4566 u100 100),Z961,Z961⟩,⟨Z1907,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1907,Z1907⟩,⟨Z2669,Z6460,Z2669,Z2669⟩⟩,⟨⟨(R Z374 u24 24),Z3706,Z7462,(R Z374 u24 24)⟩,⟨Z1274,(R (R Z4797 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u58 Z2146 58),Z5573,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6719,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u76 Z600 76),Z3880,(R (R (R Z7716 u40 40) u104 104) u118 118),(R u76 Z600 76)⟩,⟨(R Z1418 u12 12),Z5183,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2342,(R Z5799 u106 106),Z2342,Z2342⟩,⟨(R Z3118 u122 122),Z6891,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z720,(R (R Z4264 u22 22) u86 86),Z720,Z720⟩,⟨Z1629,(R (R Z5296 u84 84) u106 106),Z1629,Z1629⟩,⟨(R Z2504 u104 104),Z6126,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),Z7097,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7145 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R (R Z4302 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1757,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1757,Z1757⟩,⟨(R u113 Z2536 113),(R Z6190 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7278 u82 82),(R u65 Z232 65)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨Z1959,(R (R Z5406 u22 22) u86 86),Z1959,Z1959⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3759,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u1 Z424 1)⟩,⟨(R u58 Z1304 58),(R (R Z5066 u84 84) u106 106),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2230,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2230,Z2230⟩,⟨(R u58 Z2984 58),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4127 u22 22) u86 86),(R (R Z7751 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1490,(R Z5222 u84 84),Z1490,Z1490⟩,⟨Z2363,Z5883,Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R Z7179 u82 82),(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4440,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z5350 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6260,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z282,Z3633,Z7348,Z282⟩,⟨(R Z1151 u24 24),Z4684,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),Z5512,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2808 63),Z6580,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3810,(R (R Z7667 u40 40) u104 104),(R Z482 u12 12)⟩,⟨Z1355,(R (R Z5084 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2256,(R Z5748 u96 96),Z2256,Z2256⟩,⟨(R u127 Z3050 127),(R (R Z6822 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z7779 u40 40) u104 104),Z688⟩,⟨Z1512,(R Z5249 u84 84),Z1512,Z1512⟩,⟨Z2389,(R (R Z6003 u40 40) u104 104),Z2389,Z2389⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7009 u40 40) u104 104),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R (R Z7225 u82 82) u118 118),(R u1 Z100 1)⟩,⟨Z922,(R Z4518 u96 96),Z922,Z922⟩,⟨Z1871,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1871,Z1871⟩,⟨Z2647,Z6412,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3668,Z7424,(R u79 Z331 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4761 u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R Z5548 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z6644 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3849,(R Z7695 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R (R Z5150 u100 100) u106 106),Z1393,Z1393⟩,⟨Z2319,(R Z5775 u100 100),Z2319,Z2319⟩,⟨(R u58 Z3085 58),(R (R Z6856 u40 40) u104 104),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z708,(R Z4234 u84 84),(R (R Z7823 u40 40) u104 104),Z708⟩,⟨(R Z1551 u86 86),(R (R Z5275 u84 84) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6075 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7043 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3543,(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),(R Z4574 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R (R Z5385 u22 22) u86 86),Z1920,Z1920⟩,⟨Z2673,(R (R Z6468 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3721,(R (R Z7471 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R Z4819 u106 106),Z1285,Z1285⟩,⟨Z2151,(R (R Z5598 u96 96) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2930 49),(R Z6731 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z604 76),Z3885,Z7724,(R u76 Z604 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,Z5810,Z2347,Z2347⟩,⟨Z3122,(R Z6904 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6138,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7107,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3298 127),(R Z7116 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R Z4278 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5314 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3561,(R Z7257 u82 82),(R u76 Z178 76)⟩,⟨Z974,(R Z4588 u100 100),Z974,Z974⟩,⟨Z1930,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1930,Z1930⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6488 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z390,Z3735,(R (R Z7571 u40 40) u104 104),Z390⟩,⟨Z1291,(R Z4869 u106 106),Z1291,Z1291⟩,⟨(R u58 Z2156 58),(R Z5615 u100 100),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u113 Z2956 113),Z6737,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z609 76),Z3992,Z7733,(R u76 Z609 76)⟩,⟨Z1456,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1456,Z1456⟩,⟨Z2352,(R Z5839 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3136 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,(R (R Z7155 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z4312 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1763 u106 106),(R (R Z5335 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3602,(R (R Z7290 u82 82) u118 118),Z244⟩,⟨Z1063,(R Z4652 u106 106),Z1063,Z1063⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5412 u22 22) u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2755,(R (R Z6544 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R Z7641 u118 118),(R u65 Z441 65)⟩,⟨Z1309,(R (R Z5073 u22 22) u86 86),Z1309,Z1309⟩,⟨Z2240,(R (R Z5716 u96 96) u100 100),Z2240,Z2240⟩,⟨(R u58 Z2990 58),Z6767,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4152 u100 100),Z7759,(R u79 Z648 79)⟩,⟨Z1495,(R (R Z5228 u84 84) u106 106),Z1495,Z1495⟩,⟨Z2368,(R Z5964 u82 82),Z2368,Z2368⟩,⟨(R u58 Z3188 58),Z6987,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,(R (R Z7186 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4468,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2609 49),Z6276,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3642,(R (R Z7363 u40 40) u104 104),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),Z4698,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨(R u63 Z2823 63),(R (R Z6630 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z488 76),Z3817,Z7673,(R u76 Z488 76)⟩,⟨Z1369,Z5102,Z1369,Z1369⟩,⟨Z2274,(R Z5756 u100 100),Z2274,Z2274⟩,⟨(R u127 Z3062 127),Z6829,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,(R Z4206 u84 84),(R (R Z7797 u40 40) u104 104),Z693⟩,⟨(R Z1522 u22 22),(R (R (R Z5261 u84 84) u96 96) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2397 u106 106),(R Z6022 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u65 Z118 65)⟩,⟨Z935,(R Z4542 u96 96),Z935,Z935⟩,⟨Z1894,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1894,Z1894⟩,⟨Z2657,Z6428,Z2657,Z2657⟩⟩,⟨⟨(R u79 Z343 79),Z3684,(R (R Z7437 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1256,(R (R Z4786 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2138,Z5554,Z2138,Z2138⟩,⟨(R (R Z2883 u24 24) u40 40),Z6656,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z555 79),Z3863,Z7706,(R u79 Z555 79)⟩,⟨Z1399,Z5160,Z1399,Z1399⟩,⟨Z2329,(R Z5785 u100 100),Z2329,Z2329⟩,⟨Z3105,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z713,(R (R Z4254 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u118 118),Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5281 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),(R Z6096 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7123,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1723,(R (R Z5318 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u113 Z2529 113),(R Z6162 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3577,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z201 1)⟩,⟨Z984,(R Z4596 u106 106),Z984,Z984⟩,⟨Z1934,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1934,Z1934⟩,⟨Z2700,(R (R Z6507 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z401 u104 104),Z3742,Z7584,(R Z401 u104 104)⟩,⟨Z1296,Z4903,Z1296,Z1296⟩,⟨Z2212,(R (R Z5656 u96 96) u106 106),Z2212,Z2212⟩,⟨(R u58 Z2968 58),Z6742,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u76 Z613 76),Z4020,Z7742,(R u76 Z613 76)⟩,⟨Z1471,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1471,Z1471⟩,⟨Z2356,(R Z5845 u106 106),Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z7160,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4348,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,(R (R Z5340 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6212 u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R Z268 u22 22),Z3615,(R (R Z7325 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R Z1071 u86 86),(R Z4660 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1989,(R (R Z5417 u22 22) u86 86),Z1989,Z1989⟩,⟨Z2774,Z6552,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z450 65),Z3771,Z7647,(R u65 Z450 65)⟩,⟨Z1326,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1326,Z1326⟩,⟨Z2244,(R Z5730 u96 96),Z2244,Z2244⟩,⟨(R u63 Z3023 63),Z6775,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4170,(R Z7764 u118 118),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5236 u84 84) u96 96),Z1500,Z1500⟩,⟨Z2376,Z5984,Z2376,Z2376⟩,⟨Z3197,Z6993,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4480,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1832,(R (R Z5362 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u113 Z2623 113),Z6312,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3651,(R (R Z7379 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1181,Z4712,Z1181,Z1181⟩,⟨Z2104,(R Z5538 u96 96),Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R (R Z6635 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z499 76),Z3829,Z7682,(R u76 Z499 76)⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5765 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u58 Z3073 58),Z6836,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z697,(R Z4218 u84 84),(R (R (R Z7801 u40 40) u104 104) u118 118),Z697⟩,⟨Z1533,(R (R Z5268 u84 84) u100 100),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z7028,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R Z7238 u82 82),(R u65 Z129 65)⟩,⟨Z941,(R (R Z4561 u100 100) u106 106),Z941,Z941⟩,⟨Z1901,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1901,Z1901⟩,⟨Z2666,Z6452,Z2666,Z2666⟩⟩,⟨⟨Z353,Z3701,Z7455,Z353⟩,⟨Z1264,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1264,Z1264⟩,⟨Z2143,(R Z5566 u106 106),Z2143,Z2143⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6702 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z594 76),Z3874,(R (R Z7713 u40 40) u104 104),(R u76 Z594 76)⟩,⟨Z1407,(R Z5173 u106 106),Z1407,Z1407⟩,⟨Z2339,(R Z5796 u106 106),Z2339,Z2339⟩,⟨Z3115,(R Z6879 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z717,(R (R Z4260 u22 22) u86 86),Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5293 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u104 104),Z6118,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3268 63),Z7076,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7133,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R (R Z4296 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R (R Z5326 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6184 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3582,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R Z995 u24 24),Z4610,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1944,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1944,Z1944⟩,⟨(R u49 Z2707 49),Z6522,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3749,(R (R Z7613 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u58 Z1301 58),(R (R Z5062 u84 84) u96 96),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2219,(R Z5673 u106 106),Z2219,Z2219⟩,⟨(R u58 Z2978 58),(R Z6751 u82 82),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4122 u84 84),(R (R Z7748 u40 40) u104 104),(R u76 Z617 76)⟩,⟨Z1481,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1481,Z1481⟩,⟨Z2360,Z5865,Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z7173 u82 82),(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4396 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1809,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1809,Z1809⟩,⟨(R u58 (R u49 Z2550 49) 58),(R (R Z6228 u82 82) u118 118),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R Z273 u22 22),Z3619,(R Z7341 u118 118),(R Z273 u22 22)⟩,⟨Z1129,(R Z4672 u106 106),Z1129,Z1129⟩,⟨(R Z2002 u40 40),(R Z5462 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2778 u22 22),(R (R Z6574 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z478,Z3797,(R Z7658 u118 118),Z478⟩,⟨(R (R Z1340 u82 82) u122 122),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z2250,(R (R Z5737 u96 96) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3037 63),Z6788,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,Z4186,(R (R Z7776 u40 40) u104 104),Z676⟩,⟨Z1506,(R Z5245 u84 84),Z1506,Z1506⟩,⟨Z2383,Z5992,Z2383,Z2383⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6999 u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R (R (R Z7220 u40 40) u82 82) u104 104),Z88⟩,⟨Z888,Z4500,Z888,Z888⟩,⟨(R Z1840 u40 40),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2634 113),Z6404,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3661,Z7392,(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4726,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,(R Z5545 u100 100),Z2122,Z2122⟩,⟨(R u127 Z2847 127),(R (R Z6641 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3842,Z7692,(R u15 Z525 15)⟩,⟨Z1389,(R (R Z5138 u96 96) u100 100),Z1389,Z1389⟩,⟨Z2313,(R (R Z5771 u100 100) u106 106),Z2313,Z2313⟩,⟨(R u58 Z3082 58),(R Z6846 u118 118),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z705,(R (R Z4228 u84 84) u106 106),(R (R Z7819 u40 40) u104 104),Z705⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5272 u84 84) u100 100),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6056,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7040 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z147,Z3539,(R Z7244 u82 82),Z147⟩,⟨Z963,(R Z4568 u100 100),Z963,Z963⟩,⟨Z1912,(R (R Z5382 u22 22) u86 86),Z1912,Z1912⟩,⟨Z2670,(R (R Z6465 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z375 u40 40),Z3716,(R (R Z7468 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1280,(R (R Z4798 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2147,Z5577,Z2147,Z2147⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6721,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u76 Z601 76),Z3881,Z7718,(R u76 Z601 76)⟩,⟨(R Z1420 u12 12),Z5186,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2343,(R Z5800 u106 106),Z2343,Z2343⟩,⟨(R Z3119 u122 122),(R (R Z6894 u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z721,(R (R Z4266 u22 22) u86 86),Z721,Z721⟩,⟨(R Z1630 u24 24),(R (R Z5297 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2505 u104 104),Z6130,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3272 63),Z7098,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7146,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R (R Z4304 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5330 u22 22) u86 86) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2537 113),(R Z6192 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3593,(R Z7284 u82 82),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),Z4632,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1968,(R (R Z5407 u22 22) u86 86),Z1968,Z1968⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3760,(R (R Z7636 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1305,(R Z5069 u84 84),Z1305,Z1305⟩,⟨Z2235,(R (R Z5711 u96 96) u100 100),Z2235,Z2235⟩,⟨(R u58 Z2986 58),(R Z6759 u82 82),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4128 u22 22) u86 86),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u15 Z634 15)⟩,⟨Z1491,(R Z5223 u84 84),Z1491,Z1491⟩,⟨Z2364,Z5915,Z2364,Z2364⟩,⟨Z3175,(R Z6980 u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R Z7180 u82 82),(R u1 Z41 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4444 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5351 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R (R Z6265 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z284,Z3635,Z7349,Z284⟩,⟨(R Z1153 u24 24),Z4688,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5514 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2811 63),Z6584,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3811,(R (R Z7668 u40 40) u104 104),(R Z483 u12 12)⟩,⟨Z1356,(R (R Z5085 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2259,(R Z5749 u96 96),Z2259,Z2259⟩,⟨(R u127 Z3051 127),Z6824,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,(R (R (R Z4192 u22 22) u84 84) u86 86),(R (R (R Z7780 u40 40) u104 104) u118 118),Z689⟩,⟨Z1513,(R (R Z5251 u84 84) u106 106),Z1513,Z1513⟩,⟨Z2390,(R (R Z6004 u40 40) u104 104),Z2390,Z2390⟩,⟨(R (R Z3229 u118 118) u122 122),Z7011,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7227 u82 82),(R u1 Z104 1)⟩,⟨Z923,(R Z4522 u96 96),Z923,Z923⟩,⟨Z1873,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1873,Z1873⟩,⟨Z2653,Z6416,Z2653,Z2653⟩⟩,⟨⟨(R u79 Z334 79),Z3670,(R (R Z7427 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1235,(R (R (R Z4768 u22 22) u84 84) u86 86),Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R Z5550 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2855,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3854,(R (R Z7698 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5152 u100 100),Z1394,Z1394⟩,⟨Z2321,(R Z5779 u100 100),Z2321,Z2321⟩,⟨(R u58 Z3086 58),(R (R Z6863 u40 40) u104 104),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z709,(R Z4238 u84 84),(R (R Z7824 u40 40) u104 104),Z709⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5276 u84 84) u100 100),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2454,(R (R Z6076 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z7044 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3553,(R Z7251 u82 82),(R Z163 u12 12)⟩,⟨(R Z967 u84 84),(R Z4576 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R (R Z5386 u22 22) u86 86),Z1922,Z1922⟩,⟨Z2678,Z6472,Z2678,Z2678⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3722,(R (R (R Z7472 u40 40) u104 104) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,Z4820,Z1286,Z1286⟩,⟨(R u58 Z2152 58),(R (R Z5601 u96 96) u106 106),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z605 76),Z3886,(R Z7725 u118 118),(R u76 Z605 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2348,Z5813,Z2348,Z2348⟩,⟨(R Z3123 u122 122),(R Z6905 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z7108,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u96 96),Z7118,(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R (R Z4279 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5315 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z6150,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3569,(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z978,Z4590,Z978,Z978⟩,⟨Z1931,(R (R Z5393 u22 22) u86 86),Z1931,Z1931⟩,⟨(R (R Z2697 u84 84) u100 100),Z6494,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z391 88),Z3738,Z7573,(R u88 Z391 88)⟩,⟨(R u58 Z1292 58),(R Z4885 u106 106),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2189,(R Z5637 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z610 76),Z4000,(R (R Z7734 u40 40) u104 104),(R u76 Z610 76)⟩,⟨Z1464,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1464,Z1464⟩,⟨Z2353,(R Z5841 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3137 63),(R Z6914 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R (R (R Z7156 u40 40) u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z758,Z4320,Z758,Z758⟩,⟨Z1765,(R (R Z5336 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u58 (R u49 Z2543 49) 58),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨Z247,Z3604,Z7296,Z247⟩,⟨Z1064,(R Z4654 u106 106),Z1064,Z1064⟩,⟨(R Z1975 u118 118),(R (R Z5413 u22 22) u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2756,Z6546,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7644,(R u65 Z446 65)⟩,⟨Z1315,(R (R Z5074 u22 22) u86 86),Z1315,Z1315⟩,⟨Z2241,(R (R Z5718 u96 96) u106 106),Z2241,Z2241⟩,⟨(R u58 Z2991 58),Z6768,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4162 u106 106),Z7760,(R u79 Z656 79)⟩,⟨Z1496,(R Z5231 u84 84),Z1496,Z1496⟩,⟨Z2369,Z5968,Z2369,Z2369⟩,⟨(R u58 Z3194 58),Z6988,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R Z7190 u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,(R (R Z5358 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u49 Z2610 49),(R Z6288 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z295,Z3644,(R (R Z7370 u40 40) u104 104),Z295⟩,⟨(R u88 Z1161 88),Z4700,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,(R (R Z5532 u96 96) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2824 63),(R (R Z6631 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z491,Z3823,(R Z7676 u118 118),Z491⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨(R u76 Z2275 76),(R Z5758 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3063 127),(R (R Z6832 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R (R Z4210 u84 84) u96 96),(R (R Z7798 u40 40) u104 104),Z694⟩,⟨(R Z1525 u22 22),(R (R Z5265 u84 84) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2398,(R Z6024 u118 118),Z2398,Z2398⟩,⟨(R u127 Z3248 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3514,(R Z7233 u82 82),(R u65 Z126 65)⟩,⟨Z938,(R Z4550 u96 96),Z938,Z938⟩,⟨Z1896,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1896,Z1896⟩,⟨Z2658,Z6432,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z344 79),Z3686,Z7440,(R u79 Z344 79)⟩,⟨Z1259,(R (R (R Z4788 u22 22) u86 86) u96 96),Z1259,Z1259⟩,⟨(R u58 Z2139 58),Z5555,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6662,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3864,Z7709,(R u79 Z556 79)⟩,⟨Z1401,Z5161,Z1401,Z1401⟩,⟨Z2330,(R Z5786 u100 100),Z2330,Z2330⟩,⟨Z3106,Z6875,Z3106,Z3106⟩⟩,⟨⟨Z714,(R (R Z4255 u22 22) u86 86),Z7833,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u40 40),(R Z6102 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3265 63),Z7058,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3324,(R (R Z7130 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1724,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1724,Z1724⟩,⟨(R u113 Z2530 113),(R Z6172 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3578,(R (R Z7270 u82 82) u118 118),(R u1 Z211 1)⟩,⟨Z985,Z4600,Z985,Z985⟩,⟨Z1941,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1941,Z1941⟩,⟨(R u49 Z2701 49),(R (R Z6508 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z406,Z3745,(R (R Z7590 u40 40) u104 104),Z406⟩,⟨(R u58 Z1297 58),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2214,(R Z5662 u96 96),Z2214,Z2214⟩,⟨(R u58 Z2971 58),Z6744,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4024 u106 106),Z7743,(R u76 Z614 76)⟩,⟨Z1478,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1478,Z1478⟩,⟨Z2357,(R Z5846 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3153 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,Z7163,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4352,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R Z6216 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3616,Z7332,(R Z270 u22 22)⟩,⟨(R Z1072 u86 86),(R Z4664 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1993,Z5419,Z1993,Z1993⟩,⟨(R Z2775 u22 22),Z6554,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,Z7649,(R u65 Z452 65)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R (R Z5078 u22 22) u86 86) u100 100),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2245,(R (R Z5732 u96 96) u106 106),Z2245,Z2245⟩,⟨(R u63 Z3024 63),Z6776,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4174,(R Z7766 u118 118),(R u79 Z660 79)⟩,⟨Z1501,(R (R Z5237 u84 84) u100 100),Z1501,Z1501⟩,⟨Z2377,Z5986,Z2377,Z2377⟩,⟨Z3201,(R (R Z6994 u40 40) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7216 u82 82),(R u65 Z68 65)⟩,⟨(R Z885 u22 22),Z4484,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1833,(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),Z1833,Z1833⟩,⟨(R u113 Z2624 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3652,(R (R Z7380 u40 40) u104 104),(R Z299 u86 86)⟩,⟨(R u88 Z1218 88),Z4716,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,(R Z5541 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R (R Z6636 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z502,Z3830,(R Z7685 u118 118),Z502⟩,⟨Z1381,(R Z5117 u100 100),Z1381,Z1381⟩,⟨Z2295,(R (R Z5768 u100 100) u106 106),Z2295,Z2295⟩,⟨(R u58 Z3074 58),Z6839,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨Z702,(R Z4220 u84 84),(R Z7810 u118 118),Z702⟩,⟨Z1536,(R (R Z5269 u84 84) u100 100),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6050,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7029 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R Z7239 u82 82),(R u65 Z130 65)⟩,⟨Z943,(R (R Z4562 u100 100) u106 106),Z943,Z943⟩,⟨Z1905,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1905,Z1905⟩,⟨Z2667,Z6454,Z2667,Z2667⟩⟩,⟨⟨Z354,Z3703,Z7456,Z354⟩,⟨Z1265,(R (R Z4794 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u58 Z2144 58),(R Z5568 u106 106),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z2912,Z6713,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z595 76),Z3875,(R (R Z7714 u40 40) u104 104),(R u76 Z595 76)⟩,⟨Z1409,(R Z5174 u106 106),Z1409,Z1409⟩,⟨Z2340,(R Z5797 u106 106),Z2340,Z2340⟩,⟨Z3116,(R Z6881 u118 118),Z3116,Z3116⟩⟩,⟨⟨Z718,(R (R Z4262 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1627 u24 24),(R (R Z5294 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2502 u104 104),Z6120,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3269 63),Z7095,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,Z7134,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R (R Z4298 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1736,(R (R Z5327 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z6186 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨(R Z996 u24 24),Z4612,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1955,(R (R Z5403 u22 22) u86 86),Z1955,Z1955⟩,⟨(R u49 Z2719 49),Z6534,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R (R Z7614 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z5063 u84 84) u100 100),Z1302,Z1302⟩,⟨Z2223,(R Z5692 u106 106),Z2223,Z2223⟩,⟨(R u58 Z2979 58),(R Z6752 u82 82),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨Z618,(R Z4124 u84 84),(R (R Z7749 u40 40) u104 104),Z618⟩,⟨Z1482,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1482,Z1482⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z7176 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4420,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R (R Z5346 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2551 49),Z6244,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z275,Z3620,Z7345,Z275⟩,⟨Z1141,Z4676,Z1141,Z1141⟩,⟨Z2015,Z5509,Z2015,Z2015⟩,⟨(R Z2779 u22 22),(R (R Z6575 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z480 u12 12),Z3799,(R (R Z7660 u40 40) u104 104),(R Z480 u12 12)⟩,⟨Z1341,(R (R Z5082 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2253,(R Z5741 u96 96),Z2253,Z2253⟩,⟨(R u127 Z3045 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,(R (R (R Z4189 u22 22) u84 84) u86 86),(R (R Z7777 u40 40) u104 104),Z683⟩,⟨Z1507,(R (R Z5247 u84 84) u96 96),Z1507,Z1507⟩,⟨Z2384,Z5996,Z2384,Z2384⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7002 u40 40) u104 104),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7222 u82 82),(R u1 Z91 1)⟩,⟨(R Z889 u22 22),Z4510,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1843 u40 40),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2635 113),Z6406,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3665,(R Z7395 u118 118),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4732,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2125,(R Z5546 u100 100),Z2125,Z2125⟩,⟨(R u127 Z2849 127),(R (R Z6642 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,Z7693,(R u15 Z531 15)⟩,⟨Z1390,(R Z5147 u96 96),Z1390,Z1390⟩,⟨Z2316,(R (R Z5772 u100 100) u106 106),Z2316,Z2316⟩,⟨(R u58 Z3083 58),(R (R Z6849 u40 40) u104 104),(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨Z706,(R Z4230 u84 84),(R (R Z7820 u40 40) u104 104),Z706⟩,⟨(R Z1549 u96 96),(R (R Z5273 u84 84) u100 100),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7041 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z148,Z3540,(R Z7245 u82 82),Z148⟩,⟨(R Z964 u84 84),(R Z4570 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1918,Z1918⟩,⟨Z2671,(R (R Z6466 u40 40) u104 104),Z2671,Z2671⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3718,(R (R Z7469 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R Z4815 u96 96),Z1282,Z1282⟩,⟨(R u58 Z2148 58),Z5580,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R (R Z6724 u40 40) u104 104),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u76 Z602 76),Z3882,Z7719,(R u76 Z602 76)⟩,⟨(R u76 Z1423 76),Z5189,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2344,(R Z5801 u106 106),Z2344,Z2344⟩,⟨(R Z3120 u122 122),(R Z6901 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z722,(R (R Z4268 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1631 u24 24),(R Z5299 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z6132,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7152 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R (R Z4306 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5331 u22 22) u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2538 113),(R Z6194 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R (R Z7285 u82 82) u118 118),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),Z4636,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5408 u22 22) u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2744 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,Z7638,(R u65 Z434 65)⟩,⟨(R u58 Z1306 58),(R Z5070 u84 84),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2236,(R (R Z5712 u96 96) u100 100),Z2236,Z2236⟩,⟨(R u58 Z2987 58),(R Z6760 u82 82),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4140,Z7754,(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5224 u84 84) u96 96),Z1492,Z1492⟩,⟨Z2365,Z5956,Z2365,Z2365⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4452,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1817,Z1817⟩,⟨(R u49 Z2596 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z286,Z3637,Z7350,Z286⟩,⟨(R Z1154 u24 24),Z4692,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5521 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6602 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z484,Z3813,(R (R Z7669 u40 40) u104 104),Z484⟩,⟨Z1363,(R (R Z5086 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2263,(R Z5750 u96 96),Z2263,Z2263⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,(R Z4198 u84 84),(R Z7789 u118 118),Z690⟩,⟨Z1516,(R Z5257 u84 84),Z1516,Z1516⟩,⟨Z2394,Z6006,Z2394,Z2394⟩,⟨(R u63 Z3234 63),Z7012,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7228 u82 82),(R u65 Z115 65)⟩,⟨Z925,(R (R Z4526 u96 96) u106 106),Z925,Z925⟩,⟨Z1885,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1885,Z1885⟩,⟨Z2654,(R (R Z6422 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z335 79),Z3680,Z7431,(R u79 Z335 79)⟩,⟨Z1236,(R Z4775 u84 84),Z1236,Z1236⟩,⟨(R Z2134 u106 106),Z5551,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2859,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3858,Z7700,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R Z5153 u100 100),Z1395,Z1395⟩,⟨Z2326,(R Z5780 u100 100),Z2326,Z2326⟩,⟨(R u58 Z3087 58),(R (R Z6864 u40 40) u104 104),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z710,(R Z4242 u84 84),(R (R (R Z7825 u40 40) u104 104) u118 118),Z710⟩,⟨Z1553,(R Z5277 u84 84),Z1553,Z1553⟩,⟨(R Z2475 u40 40),Z6078,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z164,Z3555,(R Z7252 u82 82),Z164⟩,⟨Z969,(R Z4580 u100 100),Z969,Z969⟩,⟨Z1923,(R (R Z5387 u22 22) u86 86),Z1923,Z1923⟩,⟨Z2684,Z6474,Z2684,Z2684⟩⟩,⟨⟨Z380,Z3729,Z7480,Z380⟩,⟨Z1287,Z4822,Z1287,Z1287⟩,⟨(R u58 Z2153 58),(R Z5606 u96 96),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u113 Z2952 113),Z6733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z606 76),(R Z3946 u106 106),Z7727,(R u76 Z606 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5195 u22 22) u84 84) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2349,Z5816,Z2349,Z2349⟩,⟨Z3124,(R Z6906 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38330 ok38330)
