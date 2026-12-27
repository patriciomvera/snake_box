import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 801722101559345172) (lf 57349)) (node (lf 1035927981531652258) (lf 79169669234704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 8265123225404600696878) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 1044957721042681906) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 810727101253836816) (lf 945863679390810148) (lf 13624500363)) (node (lf 11745468561) (lf 783712100156669976) (lf 11745468561) (lf 11745468561)) (node (lf 9076798002144061571270) (lf 8855446063959214129210) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 1044957722653294666) (lf 2023639) (lf 2023639))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 990899676335603772) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1008926169741606936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 122608700948548) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 118756383326244) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 1008906383028650038) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910847266882) (lf 810742495758942252) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040927463) (lf 1004423673115541524) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 1062958372838277190) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3539297) (lf 8707745989688981749780) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 9297861653864642740240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 63228026216531) (lf 1008905279020531764) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723048) (lf 107758515421244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11611119757) (lf 1080953530431176720) (lf 1062977062656868388) (lf 11611119757)) (node (lf 100617462112403) (lf 1008900880973791256) (lf 100617462112403) (lf 100617462112403)) (node (lf 12691792317210438565960) (lf 1135030259721961544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 15638143161) (lf 1062972122102333528) (lf 15638143161) (lf 15638143161))) (node (node (lf 3691192343) (lf 927836092177694764) (lf 9002983993249698086980) (lf 3691192343)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450662432) (lf 134155384979572) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227907) (lf 801734201287524394) (lf 3227907) (lf 3227907))) (node (node (lf 778263) (lf 1080971125435793466) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 8264979109117012951084) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 108858027065380) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 1099005861554978920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 91263491948580) (lf 13221568645)) (node (lf 33538124898317) (lf 7600869285471334072336) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327403610195) (lf 9298140896832749518900) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896947) (lf 1004411581708681284) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784716) (lf 113262784528408) (lf 9003001991155533185062) (lf 1224996691971784716)) (node (lf 64325524299827) (lf 963869282075574296) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 1080983764853276756) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 76974941241356) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330573028833030774806) (lf 819750800632234030) (lf 9003002018643323879512) (lf 10330573028833030774806)) (node (lf 137451504222362) (lf 8855256896282189807644) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1098976174741028914) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1008919577168183374) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 1135001672419541036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 9002758782482003574796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 3506557) (lf 990889780730806308) (lf 79174032212100)) (node (lf 61026049810471) (lf 1080943082922901520) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 8855419040162426601526) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724904574675183108148) (lf 1004418178912763974) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570224147) (lf 878300893853155356) (lf 972875381952970802) (lf 5570224147)) (node (lf 134702591025331) (lf 123151745351704) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057693) (lf 81372988039188) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 891794099207192596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 927848737702264884) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 981870486714220572) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004396185324437524) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 120955406614588) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 15906463885) (lf 8855256906177794457646) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 882798991828877354) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244363) (lf 801722100888141844) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3178845) (lf 9002812830075578630164) (lf 90119)) (node (lf 3825524773) (lf 981863889643962384) (lf 3825524773) (lf 3825524773)) (node (lf 16040714383) (lf 819754093865517108) (lf 16040714383) (lf 16040714383)) (node (lf 16040943791) (lf 882806688410271800) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 878301992559493136) (lf 1098986069003108388) (lf 24740957921293)) (node (lf 1974445) (lf 85767544340504) (lf 1974445) (lf 1974445)) (node (lf 9076798001593970114710) (lf 1008919572671742024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 972892974609006674) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1135014318951071772) (lf 1062968266563715132) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1135039055815114776) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 122609103601738) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 134149546344484) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 1135007172595253302) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 8043591158634331406380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1062972117538930708) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 972892977360470098) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3342691) (lf 8117513229723985657876) (lf 1335443)) (node (lf 102816082665643) (lf 774698306382430224) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 7896134304032744914996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194345) (lf 111057050353724) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 89620666875928) (lf 9002776811174164250662) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 819750793317302296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 1008919572671791182) (lf 51133398278219) (lf 51133398278219)) (node (lf 135255501242552) (lf 1062970465587028060) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12282159251) (lf 94563637682220) (lf 9003056050843736145988) (lf 12282159251)) (node (lf 33539064487979) (lf 8264925057125391384604) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 122604942032908) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 891806193835098154) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 13086916680) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 963864884029227052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 115455096930340) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 765688905285795852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 882786900221427845) (lf 3539313) (lf 828755793682972708) (lf 882786900221427845)) (node (lf 59927477723173) (lf 8264952072126085890064) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995624981) (lf 837769591886659638) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 149535729000460) (lf 117660831105048) (lf 891806189405831210) (lf 149535729000460)) (node (lf 33538930286629) (lf 1135006070465789976) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 1135039055815114836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 972854494453497868) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 95668451049518) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 9297996768450533867548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 909828288926007352) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 1135020366734786638) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 8855419034664868462636) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 1004410480183771174) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 8117333081340843999244) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9664798854) (lf 3473791) (lf 891813885987192868) (lf 9664798854)) (node (lf 11142328850567594819598) (lf 963849490866536464) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 102260219117626) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1044943972181205062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 89620667236380) (lf 8117540267814424346674) (lf 10403094675)) (node (lf 134152768102578) (lf 981897974504865816) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861148) (lf 91268592689190) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105000128748) (lf 1044916486538067988) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 51129505521677) (lf 1008913530995081268) (lf 51129505521677) (lf 51129505521677)) (node (lf 1507488) (lf 8265105201110486532124) (lf 1507488) (lf 1507488)) (node (lf 6778560549) (lf 122605479100436) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 891820487486259268) (lf 3522847) (lf 3522847))) (node (node (lf 6778363941) (lf 1008926176385433690) (lf 6778363941) (lf 6778363941)) (node (lf 1941725) (lf 8264979110216524578862) (lf 1941725) (lf 1941725)) (node (lf 16980484325) (lf 990885382885965866) (lf 16980484325) (lf 16980484325)) (node (lf 3359055) (lf 945837291111481364) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 882786895388966932) (lf 1106053)) (node (lf 1333122668064718884) (lf 6346382602065745772560) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1695889) (lf 837768491569725492) (lf 1695889) (lf 1695889)) (node (lf 8855513644349823500462) (lf 1004413779926663224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 107212047974416) (lf 1062964968028782628) (lf 95118293049483)) (node (lf 1466419) (lf 1080949679992307736) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 131948912214088) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896665) (lf 1044957723190165586) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516339626117) (lf 878300894926897196) (lf 8560181070686570725444) (lf 99516339626117)) (node (lf 1107986675685179542) (lf 6862963500321660567580) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 122610043125848) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 91268592402470) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 927843788759089210) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 819749695013699628) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 93464864047140) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 1098993766927073362) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 8560262109091584475156) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 783705504831881232) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953375891) (lf 981883680853753908) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 118753631862844) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723143) (lf 95668450738200) (lf 909818389160493094) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 95663149137944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 8265105228598277226574) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 1062977070374420584) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1008900885470511148) (lf 8560280150977884684358) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 810733699665920028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 1062942979675488298) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 123156241842248) (lf 1269903) (lf 1269903)) (node (lf 57730333745221) (lf 1135001672419442732) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 120952655151140) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440955) (lf 882782497342259212) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 945849385739436068) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 819734302656217104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51133264076869) (lf 1080963973643829302) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 131952334995480) (lf 1062942977796046890) (lf 9731940489)) (node (lf 64325255864357) (lf 1008906378532012056) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817045) (lf 9298167937122211463254) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 1098955284020101132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 981870486714122268) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 1004423672578670604) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 1044936277747367992) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 119857706909780) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 9298239971626505338924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 1004418176765280294) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227975) (lf 972854491232043020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033517067) (lf 13086818339) (lf 107756703416356) (lf 5033517067)) (node (lf 11745419407) (lf 1134986279256752144) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 8265069188806141919290) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1099000917913403462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 89620667334684) (lf 972878680487854136) (lf 14161207443)) (node (lf 1499191) (lf 119852807913496) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 122607492988978) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 93467615510564) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 1135006070465912884) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1004411578487455764) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 990899679288590404) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 1080959575597318190) (lf 14832672909) (lf 14832672909)) (node (lf 9298240007368016167084) (lf 882803389875388466) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162451) (lf 1098959680723779604) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 7748515297854340235284) (lf 1597573)) (node (lf 32438747504683) (lf 702640712344371216) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974417) (lf 9297996781644673400884) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 1044957721445335096) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279629) (lf 963877532305375248) (lf 1062968266563715108) (lf 10537279629)) (node (lf 63225878470707) (lf 94562832187416) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287332425) (lf 1135024762163740744) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577667257) (lf 990910671653404760) (lf 16577667257) (lf 16577667257))) (node (node (lf 98966046916740) (lf 94562832187427) (lf 8560235113882099269700) (lf 98966046916740)) (node (lf 31339772813337) (lf 7895981168451274506268) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695256) (lf 127558315212904) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657969249) (lf 990883186614173734) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 963872585778118714) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 8855256905078282829868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 6375833636) (lf 7584161895) (lf 7584161895)) (node (lf 3227955) (lf 1098997065461956696) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 9003001981259928535060) (lf 4630683653)) (node (lf 1417261) (lf 8855220860888101011472) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 8265105214304626065460) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255348851) (lf 127558314950716) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 107214597963800) (lf 8117450189224807006246) (lf 13892706439)) (node (lf 31339638579221) (lf 1135002771930857496) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 1008923970718318676) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 76974941044748) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598996) (lf 1135001675037114412) (lf 8560280157574954451026) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 8264952078723155656732) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 122604942229516) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 882803392626851890) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 138551552344136) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 963864884029325356) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 129749620613156) (lf 15906726059) (lf 15906726059)) (node (lf 3309885) (lf 1098955282677268492) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 828760191729549348) (lf 13355835527)) (node (lf 15906218125) (lf 8264979093723850162192) (lf 15906218125) (lf 15906218125)) (node (lf 48933972254741) (lf 1008906378532257846) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 774708756574732316) (lf 8707854088174666743850) (lf 1319057)) (node (lf 64325524299797) (lf 102260219002904) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 9298240000213807661152) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 801722106659618836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 878301994975412276) (lf 12550627467) (lf 12550627467)) (node (lf 11658617006051033448476) (lf 927827290783072284) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7852597349) (lf 1099000914021089292) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 108860778528828) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 123158389325908) (lf 319523) (lf 319523)) (node (lf 1663117) (lf 8264952088618760306734) (lf 1663117) (lf 1663117)) (node (lf 16175177963) (lf 1044926379995160614) (lf 16175177963) (lf 16175177963)) (node (lf 3490121) (lf 8707836057283482812428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13624254603) (lf 878287698908119056) (lf 120952453562404) (lf 13624254603)) (node (lf 131403384971431) (lf 8855446040869469945872) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 1135009369000935482) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 1004421477716131914) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 8117450199120411656248) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 981902372551442456) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 9127321660) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056831) (lf 107761266884644) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736280076) (lf 107214598111286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 783720897994670124) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1004418175557320724) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 909835985507401798) (lf 3457321) (lf 3457321))) (node (node (lf 100617059360903) (lf 702640708586242064) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 963865983540953134) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 1004413779524010034) (lf 7449960527) (lf 7449960527)) (node (lf 3391829) (lf 7748380189865518874644) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 7231925398996240449556) (lf 90117)) (node (lf 1035923583015338118) (lf 927820693310210064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 9298167915131978907694) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 1062972119552196658) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 810737552788455440) (lf 990899676335603748) (lf 1155085)) (node (lf 1433745) (lf 810733698323546136) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 113255335444552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 1062960569982378058) (lf 2023607) (lf 2023607))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 1044942872669356092) (lf 46731190542357)) (node (lf 101717107957927) (lf 1135026961187029016) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 108860778733638) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 120955406614564) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868501719538221060) (lf 7600869300864496861228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 1098987169857306694) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3162467) (lf 9002893894868871446548) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 6641602564839673528336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 1080962874132201524) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200706664) (lf 122608700391484) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 6346382602072256233604) (lf 1080971122617221136) (lf 1099005860212703268) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 1080958476085461016) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101272279) (lf 1135039055815114824) (lf 15101272279) (lf 15101272279)) (node (lf 135256306680024) (lf 1099000919121363032) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5838675991) (lf 927848737165393964) (lf 8560280149878373056580) (lf 5838675991)) (node (lf 1515703) (lf 6641611578635998052380) (lf 1515703) (lf 1515703)) (node (lf 15101305049) (lf 666609717040283660) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 828755799051796522) (lf 3260675) (lf 3260675))) (node (node (lf 778255) (lf 1135009371618508858) (lf 778255) (lf 778255)) (node (lf 963883583311200390) (lf 8855274919476792344620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145189) (lf 122608834625572) (lf 16175145189) (lf 16175145189)) (node (lf 3359031) (lf 1099008060578234476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 972868784883023908) (lf 10000375941)) (node (lf 59927477723179) (lf 810727103401459728) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369429) (lf 8855446060660679245876) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332403) (lf 909834883244310596) (lf 8255332403) (lf 8255332403))) (node (node (lf 149534722342924) (lf 10939432984) (lf 8707908129171172032550) (lf 149534722342924)) (node (lf 29140480991253) (lf 981883680853491736) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 1135026961187029076) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 882782501905924108) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028833030774804) (lf 878301994572759086) (lf 9003074076237361938520) (lf 10330573028833030774804)) (node (lf 1126002723126591642) (lf 837755297430192156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 101164197052472) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 8265105209906579554348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1004403883113906214) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 6789167508031340363788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 1044932977064558628) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 1134986279256653840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 8855446061760190873654) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 1004421477447696454) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 990889780730888242) (lf 5570256915)) (node (lf 134702322573461) (lf 131948912115736) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718556701) (lf 122605479723028) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 945837294735736852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025421) (lf 107214463991860) (lf 33537051025421) (lf 33537051025421)) (node (lf 516151) (lf 1008892084881096732) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004400583371014164) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 127552476479548) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 1135024764781297750) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 9297978763947629002798) (lf 1810629) (lf 1810629)) (node (lf 16175177957) (lf 1004410480452206634) (lf 16175177957) (lf 16175177957)) (node (lf 3260747) (lf 828743699055018004) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 828743699323617300) (lf 155655)) (node (lf 7046750245) (lf 1008885487810838544) (lf 7046750245) (lf 7046750245)) (node (lf 8781650092016033906830) (lf 7896026217641687826484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004410481391730744) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 1062958370958917668) (lf 9887580933094851559428)) (node (lf 16174653585) (lf 963856087935844376) (lf 16174653585) (lf 16174653585)) (node (lf 1777753) (lf 117653516222536) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1004421478253002834) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 783720904101576748) (lf 1098997064119550012) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 6420241642551826022428) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 115457848500306) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 765703205245239334) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084556) (lf 1135014320695902262) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 8264952087519248678956) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 990907375869984850) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3211625) (lf 8560235087493820203028) (lf 1597587)) (node (lf 129205167038635) (lf 8855211853688846254096) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 8265069185507607035956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194345) (lf 122609103093820) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 107212852920344) (lf 801731997163995174) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 837765192095219736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978131) (lf 1080977167783460942) (lf 67626206978131) (lf 67626206978131)) (node (lf 134155989614776) (lf 1062972122370768988) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14429642899) (lf 107213927120940) (lf 9003074065242245660740) (lf 14429642899)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 909820592344612906) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 117658683621448) (lf 1319055) (lf 1319055)) (node (lf 48933166964805) (lf 981879282807144492) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 122609640030244) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 801717702841630732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3178869) (lf 93462515236900) (lf 1105927)) (node (lf 59926403915789) (lf 8855247882485865283600) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 100061195862070) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 972885278027612228) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 119857706909720) (lf 972870983906459690) (lf 9731956877)) (node (lf 33538930286613) (lf 100060390408216) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 8265123247394833252438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 990868892963012620) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 107214061338670) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 927827290380369948) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 972854491702034444) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 945857085945036856) (lf 3408153) (lf 3408153))) (node (node (lf 10805813393) (lf 1135020368882270286) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 9298140892434703007788) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 1004411579695415334) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 8707628891700623392780) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9664798852) (lf 3506559) (lf 945857082320945188) (lf 9664798852)) (node (lf 11745452199) (lf 981863889644453904) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 1008908577555415098) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 1044957722384859206) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 107212853280796) (lf 9002983983354093436978) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1008919572671741976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492372788973043740) (lf 122606687682598) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105000128732) (lf 1062930885047582740) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 8265123215508996046876) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 882786897200971796) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 909834885995774020) (lf 3178789) (lf 3178789))) (node (node (lf 3557072901) (lf 1080983768276009050) (lf 3557072901) (lf 3557072901)) (node (lf 1810573) (lf 8855274920576303972398) (lf 1810573) (lf 1810573)) (node (lf 139104127590573) (lf 1062972119015325738) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440975) (lf 972858889278357524) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 972858889278554132) (lf 1138821)) (node (lf 162734700691494) (lf 6420169578360718196752) (lf 162734700691494) (lf 162734700691494)) (node (lf 15101190289) (lf 837768492375031860) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 1004418177973239864) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 927848735286345744) (lf 1098993765584617508) (lf 10537246859)) (node (lf 32439284441139) (lf 1134992876326060056) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348809) (lf 138546787287112) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896633) (lf 1062964968028889170) (lf 16577896633) (lf 16577896633))) (node (node (lf 810733704834072708) (lf 819749701120606252) (lf 8560199085085080240196) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 774704902646890524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 120955406639196) (lf 1827031) (lf 1827031)) (node (lf 137455464202462) (lf 882796795557085222) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 819749695819005996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 122606955348004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 990910674404868184) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 8707836061681529323540) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 783705505637187600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970954113218) (lf 1008905279020630068) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974509) (lf 122610042732604) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 107214061027352) (lf 1044926379994873894) (lf 5301985295)) (node (lf 1482805) (lf 981880382318559256) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 8265123242996786741326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1099005867393450088) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 1008913530458210348) (lf 8117540285406610391122) (lf 963870385950048390)) (node (lf 102816351084699) (lf 810733700471226396) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 828739303625916428) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 1098971776694517802) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 123158389325896) (lf 1826971) (lf 1826971)) (node (lf 1477229061188665412) (lf 927836086876094508) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16040960235) (lf 122610311200804) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 972854491231846412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 972870983906312228) (lf 11208302727)) (node (lf 11611234445) (lf 8855256889685120040976) (lf 11611234445) (lf 11611234445)) (node (lf 64327672078421) (lf 1135007169977581622) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 131954482479128) (lf 7969939289228668715050) (lf 10805715085)) (node (lf 64325255864341) (lf 1080963973643681816) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 8855446081551400173658) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 81372987555860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1008892084880998428) (lf 68723570810925) (lf 68723570810925)) (node (lf 1597603) (lf 1044912086343999500) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 1062950676256882744) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 119859854393428) (lf 15100813457) (lf 15100813457)) (node (lf 1663173) (lf 6715425586424339398702) (lf 1663173) (lf 1663173)) (node (lf 13429788191944845590572) (lf 972868785353195558) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293511) (lf 990868890009960460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597722763) (lf 89619861536784) (lf 111055640952868) (lf 9597722763)) (node (lf 16040452263) (lf 8855401004873196158992) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 981886979388637242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 945866978798223434) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013756563) (lf 85767544659996) (lf 1044936275599523896) (lf 12013756563)) (node (lf 31339772796967) (lf 123151745450008) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 101164197077048) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 97865662087204) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 1135014320561684532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 909808494965243924) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 1044942874817134660) (lf 3326245) (lf 3326245))) (node (node (lf 3691372583) (lf 1135030264486920288) (lf 3691372583) (lf 3691372583)) (node (lf 15906611341) (lf 1135002771931070510) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 1004410480989077554) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 6567788569145960087572) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 7969876226739257507860) (lf 1138823)) (node (lf 32438613270539) (lf 8043483056850111528976) (lf 32438613270539) (lf 32438613270539)) (node (lf 131956429406352) (lf 98961684234292) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 1062950674377728056) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049477) (lf 981874338628845584) (lf 1098997064119549988) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 94563637493784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332377) (lf 1008926169741606984) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580633) (lf 1004423677678944344) (lf 16443580633) (lf 16443580633))) (node (node (lf 810733704834072708) (lf 94568939323436) (lf 9002956971651933814852) (lf 810733704834072708)) (node (lf 3825655833) (lf 8043555121041219354652) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517664) (lf 129751499767903) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 1044926382142717990) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 981886984287633466) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 9297978762848117375020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 14965768228) (lf 7584161893) (lf 7584161893)) (node (lf 3277107) (lf 1044956068956667996) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 9003056024455457079316) (lf 4630814725)) (node (lf 33538124898341) (lf 9297942718657935556624) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 8855401024664405458996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 129757338239036) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 102265520603160) (lf 9002893904764476096550) (lf 13892968591)) (node (lf 64325255864371) (lf 837768490630152216) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 1080981565829988436) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 747674513084563468) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573015638421454868) (lf 1135014320024813612) (lf 9003002015344788996178) (lf 10330573015638421454868)) (node (lf 102816283967642) (lf 8855247889082935050268) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990885) (lf 882782499154460684) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 891810591881609266) (lf 3457297) (lf 3457297))) (node (node (lf 999887088542466190) (lf 113262784577614) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 58829979639883) (lf 981879282807242796) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 129757338239012) (lf 16040943819) (lf 16040943819)) (node (lf 3326269) (lf 6272640659568023879692) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 97860561813540) (lf 11208417415)) (node (lf 129753983303820) (lf 8855274904083629555728) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327403610133) (lf 1080963973643927606) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 909835982755938374) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 878296495806578716) (lf 9003056036550084984874) (lf 1204243)) (node (lf 64324987297813) (lf 1008908577555300376) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 14965792828) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 828743704423890964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 837768497676632116) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227950124) (lf 8043708243428550230044) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7047258181) (lf 81370236092436) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 111059801817148) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 131954482479188) (lf 352291) (lf 352291)) (node (lf 14832722117) (lf 8855247898978539700270) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 1062940778773078054) (lf 16980484331) (lf 16980484331)) (node (lf 3539273) (lf 8707854071681992327180) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11476787339) (lf 774708755769425936) (lf 127550328635428) (lf 11476787339)) (node (lf 131403384971407) (lf 9298167898639304491024) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 8265105217603160948794) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 990902975072010314) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 981891931620196380) (lf 8117513249515194957880) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1008923970718318616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386013) (lf 9127583804) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 108860778528804) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 927848737836482614) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 783720898799976492) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 972858889748545556) (lf 7047274567) (lf 7047274567)) (node (lf 3506473) (lf 972886380290703430) (lf 3506473) (lf 3506473))) (node (node (lf 127005875364007) (lf 774698303697911824) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 1008901980485746734) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 972875382422962226) (lf 7449927727) (lf 7449927727)) (node (lf 3424597) (lf 7969741118750436147220) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7969795161945964691476) (lf 155653)) (node (lf 1035927981061849222) (lf 79170474541072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9298239972726016966702) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 1099000916571226162) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559941) (lf 878300893047848976) (lf 1044942872669356068) (lf 15944059559941)) (node (lf 1974447) (lf 819740897712504856) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 963883575726948424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 1062972121162809418) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 1080971123422527516) (lf 1098986069003108412) (lf 46732801155093)) (node (lf 101717107957911) (lf 1080987063388209176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 122608835166278) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 127552476479524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 1080963977066709046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 810742496564248620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 972888579313958986) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3260771) (lf 7969885233938512265236) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 6715389541134645952528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026183699) (lf 1135006070465953844) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107241) (lf 108858027065404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 1099008059235991588) (lf 1171471)) (node (lf 133603213615283) (lf 1135001672419213336) (lf 133603213615283) (lf 133603213615283)) (node (lf 15034163414) (lf 963883575726997582) (lf 15034163414) (lf 15034163414)) (node (lf 135256306679992) (lf 1044956066809110620) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5838659603) (lf 94563637493795) (lf 9003002007648207601732) (lf 5838659603)) (node (lf 1515701) (lf 6715398554930970476572) (lf 1515701) (lf 1515701)) (node (lf 15101304993) (lf 1004384090159480844) (lf 15101304993) (lf 15101304993)) (node (lf 3285391) (lf 93467615658026) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 927836086473392172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 111057050353700) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 7231790286609372577804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1062940778772611108) (lf 13221601413)) (node (lf 59926403964941) (lf 7896017190651223769104) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 9298167918430513791028) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 1004413780731969604) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 13086916632) (lf 828755793951522858) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 1008905279020367896) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 1080987063388209236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 891789701160681484) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 837765199141748782) (lf 9003056064037875679324) (lf 1269787)) (node (lf 33539064504365) (lf 837755298235498524) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 882806691161735224) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 8855401020266358947884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 122606687060006) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 765688906493804556) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 1098976173398310948) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 927820693713305616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 9298167919530025418806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 990900776048754758) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 1098976173398392882) (lf 5570453523)) (node (lf 134702591025301) (lf 138546787188760) (lf 134702591025301) (lf 134702591025301)) (node (lf 12839492374438441861204) (lf 9127583780) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 972858892500008980) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237069837) (lf 981891933230809140) (lf 51129237069837) (lf 51129237069837)) (node (lf 516143) (lf 1080949679992766492) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1004403881905946644) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 129751499767868) (lf 3473695) (lf 3473695))) (node (node (lf 3557138469) (lf 1135024766928781398) (lf 3557138469) (lf 3557138469)) (node (lf 1941701) (lf 837765193034842158) (lf 1941701) (lf 1941701)) (node (lf 16980517101) (lf 891806191083634730) (lf 16980517101) (lf 16980517101)) (node (lf 3293515) (lf 81367887282196) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 8117396136133673811988) (lf 155659)) (node (lf 7046897703) (lf 1080943082922508304) (lf 7046897703) (lf 7046897703)) (node (lf 1843407) (lf 8264961099116549947444) (lf 1843407) (lf 1843407)) (node (lf 16040911023) (lf 891813887665029176) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 878304191582781456) (lf 972892974139195428) (lf 9887652990688889487364)) (node (lf 1974417) (lf 981870486713761816) (lf 1974417) (lf 1974417)) (node (lf 53332287348821) (lf 119852807913544) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 990907373118521426) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 878297596391964716) (lf 1098999263142838332) (lf 83418980840616371454885892)) (node (lf 1107986675685277862) (lf 6641602571436743295004) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 122609640472658) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 801732002264268838) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 102265520717882) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 91265840758820) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 1044950571398529106) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9297933711458680799248) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 9298086853637220974644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974511) (lf 115455096930364) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 94568939094040) (lf 828753594928267302) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 95662343831576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 67626206978123) (lf 1135020364117213262) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1099000919389798492) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 8560199086184591867974) (lf 12282159239)) (node (lf 67623924949035) (lf 6715425576528734748700) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 765688908842614796) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 972870987127914538) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 117660831105096) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 1008900880974020652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 118753631862820) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 828739301008506892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 882798990016725028) (lf 4765048839)) (node (lf 59927477723149) (lf 9297969740255699828752) (lf 59927477723149) (lf 59927477723149)) (node (lf 46734814781461) (lf 963870381587365942) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1004421477313478724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187983) (lf 119859854393368) (lf 990885382684377130) (lf 1187983)) (node (lf 64325524332597) (lf 100061195714584) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 1044912088491556876) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 85767544700956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 1004421473555382284) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 972878683709308984) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 117658683621460) (lf 1319069) (lf 1319069)) (node (lf 14698504331) (lf 8855446056262632734764) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 909818390569893926) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 828739301277106188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 972878680487821348) (lf 2885787659)) (node (lf 11745452175) (lf 1008885487811330064) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254295) (lf 1080966172667084858) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 1062958370959122502) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 9003001997752602951730) (lf 14161191059)) (node (lf 134152566751380) (lf 1080977167783411736) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492374438441811996) (lf 122606956118058) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105000063196) (lf 1098959682066612244) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 51129237020685) (lf 1080971125033140276) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1004410478975811604) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 945863683014803524) (lf 3227941) (lf 3227941))) (node (node (lf 6778429477) (lf 1080983770423492698) (lf 6778429477) (lf 6778429477)) (node (lf 1941645) (lf 95663149350958) (lf 1941645) (lf 1941645)) (node (lf 15906676909) (lf 1004403883919212594) (lf 15906676909) (lf 15906676909)) (node (lf 3457359) (lf 990873288056274964) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 990873288056471572) (lf 1204357)) (node (lf 162734700691492) (lf 6641530507245635469328) (lf 162734700691492) (lf 162734700691492)) (node (lf 1974497) (lf 8043618184630142189620) (lf 1974497) (lf 1974497)) (node (lf 62129856946281) (lf 1004421476508172344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988683) (lf 89619862028304) (lf 990910671452045348) (lf 11610988683)) (node (lf 63225878454323) (lf 810742494416699416) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287348761) (lf 1008923970718318664) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798361) (lf 1062972121699680338) (lf 16577798361) (lf 16577798361))) (node (node (lf 85771907383428) (lf 878301994438541356) (lf 7969939303522319876164) (lf 85771907383428)) (node (lf 1515577) (lf 7600833263271384809500) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 122610311561308) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 891803994811842598) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 102265520816186) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 7896026213243641315372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 122607492284452) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 1044953869933412440) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 9002983966861419020308) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 8043564121643404345360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981902380672499858) (lf 1080962874132299828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974505) (lf 120952655151164) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 98966985670680) (lf 1062940778772791334) (lf 13892706443)) (node (lf 33538930286643) (lf 1008901980485435416) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 9298167932724164952142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 1099008066416705644) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945346069) (lf 1080958479508570156) (lf 8707836095766389784658) (lf 48929945346069)) (node (lf 138001260109995) (lf 7896017197248293535772) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1004403881369075724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 828760197098307634) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 131954482479176) (lf 1237135) (lf 1237135)) (node (lf 1477237858288345158) (lf 8265069181109560524844) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 16846266603) (lf 127550328922148) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 990868890009763852) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 990885382684229668) (lf 13355786375)) (node (lf 15906218155) (lf 837748700360425488) (lf 15906218155) (lf 15906218155)) (node (lf 51133264076821) (lf 8265069186607118663734) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 1044957722250641476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187981) (lf 138549404860440) (lf 8117540263416377835562) (lf 1187981)) (node (lf 33538661720085) (lf 1135007169977434136) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 9298167939321234718810) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 747678911131074580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1080949679992668188) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1044957718492545036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 1098979473275912248) (lf 3391773) (lf 3391773))) (node (node (lf 1843361) (lf 123151745450019) (lf 1843361) (lf 1843361)) (node (lf 1810635) (lf 810743595270570030) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314358828) (lf 1004421475300212774) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375433) (lf 1062926485121630220) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10403029131) (lf 107212047581200) (lf 115454224334884) (lf 10403029131)) (node (lf 16040452239) (lf 8265123208911926280208) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748167) (lf 1008908577555513402) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1004418179181199434) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 107212853379100) (lf 1098979471933276216) (lf 14161240211)) (node (lf 30239992635415) (lf 131948912214040) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 101164197339192) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 101164197019684) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 9298239962830412316700) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 1062957273326649412) (lf 3375401) (lf 3375401))) (node (node (lf 3691307015) (lf 1135039058432458864) (lf 3691307015) (lf 3691307015)) (node (lf 1062970471896088716) (lf 927837186387722286) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211023) (lf 1004411580500721714) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 747678906030800916) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 8117450179329202356244) (lf 1204359)) (node (lf 58827831877675) (lf 8264843985735028801552) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 963869282075738164) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1062972119954849848) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246853) (lf 981891930814890000) (lf 1062970465587003428) (lf 10537246853)) (node (lf 92487031319405306755432466) (lf 963864884028997656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972287513) (lf 1080983764853276744) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443580601) (lf 1044957723592818776) (lf 16443580601) (lf 16443580601))) (node (node (lf 98966516703364) (lf 94562832375852) (lf 8117540277710028996676) (lf 98966516703364)) (node (lf 3825639449) (lf 8264916049926136627228) (lf 3825639449) (lf 3825639449)) (node (lf 106390194929471084095537184) (lf 129757338468460) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 1062940780652232742) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1008908582051905594) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 837764093523214380) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161865) (lf 107758515421220) (lf 7584161865) (lf 7584161865)) (node (lf 3309875) (lf 1098999264485212252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9003074038853966594068) (lf 9463472261)) (node (lf 24741897609229) (lf 6715425569931664982032) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076883) (lf 8265123228703135580212) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 134155384815676) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 10939334680) (lf 9002956955159259398182) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 98960878764056) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 1135024762163740756) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 765688911594078220) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 9003056058540317540434) (lf 84628054252200188107210772)) (node (lf 137451504287914) (lf 9297969746852769595420) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 972875385174425650) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 963883583041880142) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 1008900880974118956) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 134155384815652) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 747674507984289804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 882803388063301668) (lf 13355901063)) (node (lf 1433647) (lf 79170474934288) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 1135007169977679926) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1004413780866187334) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 828760191998033970) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 5637734424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 76974941528076) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 81372987752468) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 98966985834548) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 8265069172313467502620) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258149) (lf 122605478903828) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 115457848393788) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 138551552344148) (lf 417827) (lf 417827)) (node (lf 15906463941) (lf 819750795330633774) (lf 15906463941) (lf 15906463941)) (node (lf 139104127639725) (lf 1062972118746890278) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162443) (lf 9003056020057410568204) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476885643) (lf 878296495001272336) (lf 129749620326436) (lf 11476885643)) (node (lf 1071952929991475342) (lf 9298239956233342550032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 8265123232001670463546) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023667) (lf 1004423676739420234) (lf 2023667) (lf 2023667))) (node (node (lf 15944596496403) (lf 1008892084880695324) (lf 8707836081472738623544) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 1080981565829988376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 14966390844) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 111059801817124) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 107214598209590) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004421474092253204) (lf 7047274535) (lf 7047274535)) (node (lf 3522857) (lf 990900778800218182) (lf 3522857) (lf 3522857))) (node (node (lf 127005338427527) (lf 783705503086870544) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 1080959575597416494) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 1004421476105519154) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 9002758786880050085908) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 8560090972305744085012) (lf 286725)) (node (lf 8486322024707295297670) (lf 963849490866044944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 819754093060210740) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 122607895019576) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740152582149) (lf 819744752043212816) (lf 1062957271447273508) (lf 24740152582149)) (node (lf 1417361) (lf 85766739034136) (lf 1417361) (lf 1417361)) (node (lf 9076798002144061472918) (lf 981897974504865864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 1099000918181838922) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 990910671452045372) (lf 46732801187861)) (node (lf 135802102669491) (lf 1135030259721961496) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 111059801989194) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 129751499767844) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 1080971125167358006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 7896017206044386557996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1062930883168428052) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 1044946173352017994) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3309923) (lf 7969939277134040809492) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 774698305577123856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020456222141603906) (lf 927840484922605620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194349) (lf 122608834625596) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973579) (lf 1135014318145765392) (lf 765703200144965670) (lf 1140973579)) (node (lf 133603213598867) (lf 810743593928343576) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 981897974504915022) (lf 1794139) (lf 1794139)) (node (lf 135256306548920) (lf 1044957723861254236) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5838921751) (lf 94568939421740) (lf 8707908145663846449220) (lf 5838921751)) (node (lf 1531963) (lf 783712102706954268) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 76972189581324) (lf 15101272225) (lf 15101272225)) (node (lf 3293443) (lf 882798994580340778) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 113260637044808) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 94563637723180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 122609103093796) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 747674506507878412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 801734195516096548) (lf 13221666949)) (node (lf 33538124849165) (lf 8043591143241168617488) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 9298239976024551850036) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 149535729000462) (lf 117658683621400) (lf 882798990016872490) (lf 149535729000462)) (node (lf 64324987412501) (lf 1080962874132037656) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 1135030259721961556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 945832896689225740) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 107214061240366) (lf 9003074085033454960744) (lf 3959660571)) (node (lf 33539064504349) (lf 8264979100320919928860) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 945832893937762316) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 891813890416492600) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 1080977173353726030) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 8265123224305089069100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 882796792805621798) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 7231889365801174908940) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9195012228) (lf 3383707) (lf 101159096746020) (lf 9195012228)) (node (lf 11142328850567594852366) (lf 8043708236831480463376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 9298239977124063477814) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662517) (lf 1004423676470984774) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 9002893911361545863218) (lf 10134659219)) (node (lf 101167217918100) (lf 113255335444504) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839366271999406669852) (lf 14966390820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548161054703836) (lf 990873291009523732) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537319477261) (lf 1008905283517022260) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515681) (lf 1134992876326518812) (lf 1515681) (lf 1515681)) (node (lf 7852564517) (lf 81370236289044) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 134149546344508) (lf 3490079) (lf 3490079))) (node (node (lf 3020201989) (lf 1008926174237950042) (lf 3020201989) (lf 3020201989)) (node (lf 1613965) (lf 837765193840148526) (lf 1613965) (lf 1613965)) (node (lf 16175177901) (lf 1004411579963850794) (lf 16175177901) (lf 16175177901)) (node (lf 3342667) (lf 882786895388770324) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 1134986279256260624) (lf 7046897701) (lf 7046897701)) (node (lf 1974479) (lf 8855256909476329340980) (lf 1974479) (lf 1974479)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 89619861930000) (lf 990907372917112868) (lf 9887652997285959254020)) (node (lf 131953073684624) (lf 1008892084880637976) (lf 131953073684624) (lf 131953073684624)) (node (lf 48934106603593) (lf 123151745450056) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896681) (lf 1004423677276291154) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 1062977062656868412) (lf 99516339626131)) (node (lf 1107986675685277846) (lf 6715389547731715719196) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843423) (lf 118756383383640) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 828753600028540966) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489035404) (lf 107214866546746) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834058006599) (lf 9297969755648862617644) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 122606686879780) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 1062964969908043858) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3506539) (lf 8117540251321749930004) (lf 1089541)) (node (lf 6862972516324592599178) (lf 6641611572038928285712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222074355730) (lf 963869282075836468) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175177961) (lf 122609640030268) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723147) (lf 107213926793240) (lf 882796790993616934) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 927837185984806936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398212635) (lf 8043744299713359953998) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 1062977062656868447) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 981879287706239020) (lf 8560235114981610897478) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1004396184787566604) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 1044928581165973546) (lf 3260685) (lf 3260685))) (node (node (lf 1269911) (lf 119859854393416) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 1080958476085690412) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 122610042732580) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 76969840771084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 909820588183601188) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 819734301850910736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135158293) (lf 1008906378532159542) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 123158389325848) (lf 1044928579018129450) (lf 9731940489)) (node (lf 31339638464533) (lf 963870381587218456) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062926487001071628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 963856087936204828) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 990868890211549196) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 990893082218823736) (lf 3473689) (lf 3473689))) (node (node (lf 15100813469) (lf 117660831105108) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 9298167914032467279916) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 1004413778718703654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211591) (lf 882782497342455820) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 95668450910254) (lf 1098979471933243428) (lf 5033271307)) (node (lf 16040452267) (lf 1080943082922999824) (lf 16040452267) (lf 16040452267)) (node (lf 103366625961301253300994070) (lf 1135009369000837178) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1062972120894373958) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 85767544397852) (lf 9003056040948131495986) (lf 12013723795)) (node (lf 134152768102548) (lf 117653516222488) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101305051) (lf 97865662455858) (lf 15101305051) (lf 15101305051)) (node (lf 139104597410012) (lf 91268592222244) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 51131384569877) (lf 1135006073083625524) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 891794096455729172) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 972885280779075652) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 1080987068958376032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906611397) (lf 1008901980485648430) (lf 15906611397) (lf 15906611397)) (node (lf 16980484269) (lf 122607492366386) (lf 16980484269) (lf 16980484269)) (node (lf 3490127) (lf 1044916484390027284) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1098959680723976212) (lf 1335429)) (node (lf 1400875) (lf 702640711539064848) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 8855274923874838855732) (lf 1843345) (lf 1843345)) (node (lf 70926084186217) (lf 1044936275599810616) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293082253) (lf 107212048072720) (lf 1044953867785797668) (lf 95118293082253)) (node (lf 32439284424723) (lf 819749693805658136) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106505241) (lf 1080981565829988424) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577798329) (lf 1099000918718709842) (lf 16577798329) (lf 16577798329))) (node (node (lf 98966516703378) (lf 837764099630121004) (lf 8117513256112264724548) (lf 98966516703378)) (node (lf 3825655861) (lf 774704903452196892) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 127552476479583) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 972868788104658982) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 107214866645050) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 8264961094718503436332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 122607894986788) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 1062968268442927192) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 8560280123490093989908) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 8264925050528321617936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 1135006070466052148) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 122610311200828) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 107214463729688) (lf 7748515307749944885286) (lf 11745222791)) (node (lf 31339638579237) (lf 1080959575597105176) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 981902372551442516) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 666609719791747084) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 1080971124496269356) (lf 9002984000946279481426) (lf 48932092846101)) (node (lf 138001260109979) (lf 8043591149838238384156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 76972189777932) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 97865662169138) (lf 3408145) (lf 3408145))) (node (node (lf 1826967) (lf 138549404860488) (lf 1826967) (lf 1826967)) (node (lf 1477237858288345156) (lf 8855364991469339918380) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 15906726091) (lf 127558314950692) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 1062926485121433612) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1062942977795899428) (lf 11208351879)) (node (lf 130303739125901) (lf 837748701165731856) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610181) (lf 963870381587464246) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 138551552344088) (lf 8707836073776157229098) (lf 1187977)) (node (lf 64325524299813) (lf 102259413696536) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605909) (lf 9298239996915272777818) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 765693309640589332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 819754099167117364) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1134992876326420508) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1062926485121916940) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 107761266884668) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 123156241842260) (lf 303139) (lf 303139)) (node (lf 1941707) (lf 810743596075876398) (lf 1941707) (lf 1941707)) (node (lf 139104396091627) (lf 1004423674323501094) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424585) (lf 8560172032700990390284) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 734172510832263184) (lf 118753161871396) (lf 11476770955)) (node (lf 96218744414351) (lf 9298140877041540218896) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 1080966172667183162) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 972888576562495562) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 7748515317645549535288) (lf 14161436819)) (node (lf 65424633258023) (lf 138546787287064) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 122607895642168) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 9127297060) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 100066497462326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 945837291984273428) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424553) (lf 1098986070345678916) (lf 3424553) (lf 3424553))) (node (node (lf 6912663591) (lf 1135039060579942512) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 8265069182209072152622) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 909824987639660594) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 7231871355800711905300) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 8560172037099036901396) (lf 1335431)) (node (lf 58827831894059) (lf 8855139796094808195088) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 981883680853655604) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 1099000916973879352) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11610988677) (lf 1008913528579162128) (lf 1098999263142838308) (lf 11610988677)) (node (lf 102816619602099) (lf 981879282806915096) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287234073) (lf 1080987063388209224) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443449529) (lf 1062968266563772504) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 107213927022636) (lf 8707836088069808390212) (lf 1237015)) (node (lf 12416639157) (lf 8855211860285916020764) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695200) (lf 134149546344543) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1098969577671262246) (lf 3219847) (lf 3219847))) (node (node (lf 516119) (lf 1080966176089964602) (lf 516119) (lf 516119)) (node (lf 127008023044231) (lf 837764094328520748) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 122608700391460) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391797) (lf 1062977064535949416) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 765703198936973348) (lf 10000343173)) (node (lf 59926403964965) (lf 810727102596153360) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369477) (lf 8855419039062914973748) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896979) (lf 891820484734795844) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 13086818328) (lf 8560262118987189125158) (lf 1187857)) (node (lf 33538661834773) (lf 98961684070424) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 1008926169741606996) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 828739306377379852) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560988180) (lf 878300895061114926) (lf 8707854113463434182744) (lf 10330573028832560988180)) (node (lf 137451504287898) (lf 819740899725983772) (lf 137451504287898) (lf 137451504287898)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1044932979212484658) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 981897981551394894) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 1080958476085788716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 1004396186532397094) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 7231871351402665394188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 972875381952888868) (lf 13356032135)) (node (lf 25841409253391) (lf 1008885487811231760) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 8265105215404137693238) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798452) (lf 945864779774967878) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 810737553593761820) (lf 9002839868166017318962) (lf 5570207763)) (node (lf 101716973740181) (lf 117653516124184) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555767837) (lf 122604942852108) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 882786899952435220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 107214463893556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734476825231388) (lf 963856087936303132) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852630117) (lf 1004393986301149204) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 118756383326268) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 8264961095818015064110) (lf 13624713357) (lf 13624713357)) (node (lf 15906726061) (lf 1099000915765919782) (lf 15906726061) (lf 15906726061)) (node (lf 3195211) (lf 747678904554389524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624369291) (lf 878297594512916496) (lf 134148203708452) (lf 13624369291)) (node (lf 1433773) (lf 774704900767711256) (lf 1433773) (lf 1433773)) (node (lf 118211661586583) (lf 9298140900131284402234) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 1044946171204460618) (lf 2023655) (lf 2023655))) (node (node (lf 15944596496389) (lf 1008895937198424092) (lf 972885277557686332) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1135024762163740696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 107761267105860) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 115457848393764) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 981884785264377910) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 6715425585324827770924) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1044943974328762438) (lf 3162411) (lf 3162411))) (node (node (lf 819750800901554310) (lf 810727101253746704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 1135002771931168814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 1004423675128807474) (lf 16175194347) (lf 16175194347)) (node (lf 3408215) (lf 6789203541226405904404) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p33028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec21d443586f610d20ffc1df03fd0e9e1bb83a68913144c24444878a26121a242c51309090ac60f182b08557078c15542af83c60aba11bc1e1046d0ea61bb83a8874b0ddc1d243a186ee0e821d1c377074510e61bd84388903144c24044838a26120a294c50f0a51133628884cc8993144426444c78a22131a265c511099549661bb927ca4930dec924522b83c248aa2a9c55324b1466e289919a831f078c0c7528d807e4934089528b827a4a2640c874d90aa1d32101c59104051d863b081a4a50f00e41c3477790aa1dda3d2c8550f494a160a88184a50719841c38ffd8f92213a7fccff91ff94a06136807b04651dd68f78774a4ff175c2f08554a4fb017c2c883a8a4f747ac765438786da0e1a93cc5450042479293bd2770882116c22b9018a4ef49dc227844b203549de8138463222942de35c84f90dd510de1bd84369ff349dc7fc8463216d49de227844b1fed49d60a38176a4e7113c88b527188c6113c88c475d8f7e1d72937c14b0d66107c259526d8d760cf28f1c08923c605d2935c22d067948f691e90811fce112484145218a0e14821c5c041071549a630085ff0aa93b2e28381c309be147275bd2691d9605bc0b88eb69d973b9c0b58ecaa4d33b74760816d1ec1499e0299265807e0182931c26b0461498681191210886446a92fd039224a113489d521786da00e40859217070d10de32b8436a17b053c04881849ffb3ff485e844d217549766c58e97089a396221bc0f7086d496e021825300d549662a280210409495e2d5806d0a6a088c41487858f7a1e1292acf111daa05ac75d525381da10e2928c01900420182927c03f022a493600e8060a497014c10252498a22144c21952478b1e162c389429b83ba0a6a922c443089a3dba921c37b01da10da920c6bb067d48fe91f8f8b08863e4a91fc45508923e2291ed23d1fd211147f6523d88be1134847523b86f610da91cc03f00cd48de1bb8585074948d60ef85870401460605583630bee1c648ee86210f1746043c55233815609a2918c1cb0a0248b2917c6bb068148b60a8818aa457170c0408234a4531834304855487070db41c1522783b601b4112521b848a486a912c7070d51488e38a86d8a44300d490e521f83b601c4112521d8ac20e2290dc5610b560db40ed806d006a08943bf83888f93204c3e4474590261d1290cc62b0e25473e1b6816d233e473c90bc7cb0e8f1ef43a34f9d9f163e742258f70a42b485423084491f2148567c5844f1f39484e2a085430d8d456e2c8915aa423041c0bb520f8ad6161c8f341fd8e1207f413e520d83aa0da2905c5f706ca02ac133520990b6217441f52078bee172c30f52058a0e1c6428f51798abe45e2901c5630b56076c03691c1044648068be876aa3ff479c38951fd86ee145428983a8a3f71a5c38951f980e2088a3cbc8570f2d47de8fb85670ac644aa8fbd0870abe42228fac0f708750bfe1b182fe8407077c02f8273040547ce246849515ed47c62899163005a05340dd51ef90ce1e2a8f6c5070a3e05d48f5c81723d321743aa51e78d6e1ad42aa51e583be080a8adc1df22b5478e0cc80c4a3c31ae427c86eca3bf17dc31051dd8bee07cc134481d903e20728edc6b50cca1ba28ecc043230e00b28ebc6b302960cba8eac6c323a717fc38951d18a221b14389418f8cae03dc156418d831a069c0c751cf858e118c06e810ca39b15fc0268398a3970b5c12481eea3931aec38951c790661db28e2c6cf0ba5470e38e87c0a383075c019824b03dd46fe2d485cea37b075c16b823b03dd46ee2d582450b9d46e636885d0a36f028c0bd817f037546d61c285d323671f14419c853106546a6309828e8eff46a43bf51b1a1fa43c612490f0a35f00f48d051ad8d1a04c418751ab81ae01923eec7dd2353215c3e051a78036004c03251a58fba215c3b551a38036004c8d0c0d100c5467e2b2803908c60e228cec56705b607ba8cdc68d026212128ccc1c3034a14743af88671029465e063885b10ba1cda3a1c10d0ede20ec3a151958fba215c39551938d1e1c4a08ec6b90991045e08e8015022d01ae03b80a280d301ac00880688bab1a5438945d18baa14b42e85191a30e044a8c7c5a90ba546362aa86110c921c4a8c5c07704d608ca8c4c1130046461c06980a2a30f03a407381baa30b1454307840aa307090c82a515583c60b8c8aa47d390261f4a8b7d16f0efd4606433883c8f9b215c3ee471d8e3a1f328bfc0eb023145f642b877e8feb0acc08d4007800e000c2d582228e4b1c943fa482b8af60e5a38fc71f105545ee0768114a2f31b442e95177804604523cdc7250f351f3e38f87cea2eb1f8442987f28e531ca43c1517386ea0e2a8b8c5d30fba45be42b8830a2db1c54310516b8c6a16923f2c0eb02351ca639487e48f331e643c0c8530f0145a6076811aa2cf03248b2c81b0e77211439d5163825604bc0165161825a04a4016515f8d72054c264515d8156031a8adc05f0409456603d826d046d455e16f80eb05594556075864d0559454e0d481af0315453e0d581b1031545361d683b11ef5437e86f914d229e41fc15b90e4a1bf437c16682b5059241928a8c151067d453e15d82d120b545368a690dfa1be0b0416b9058a1bf41bc15e90dea29b419c86e82c521e9452e021811aa293452476980331d6d452601880371d71) (ReplayFast.packedGroup 6 0x28a3aac4e10ea94d2639987caa1ff442c809846321fd4d1e01f9345a41e01829a1d2930a394af635c92bca62f070c24d8103262e3b2a9a0c15309e6062a965c233045e170c965533f9002206299ec217068105d60818174a677201c40b5339838a031a99bc0ad01894cd62fa80ad23f14bb60a392ec8f1717dc8ee878b0c3d4cce0a6814f00594bb61a792eca66304840a0532f87fe0ebc310532d82a6062a995c73f0fb54ca685b8189264f192c92153258b3a18748f680c8a6471cec3b25321907a187a94ec59d25394c7e0a0931da5ba031a98dc151245d4c662909317a512050a980c5f70156205440d91ef0e76210c905930101894c5638386eca6271ccc41c5311814217bc916818b0dda053c35b823704b54c3e978928ea61b1aec376530b81da0462984c6850e254c1e2fe83fc8ca3194438953058bfa099a981c1cd24594c06122861ea5ff00d404752fd8b8208da97dc0ab0bee47e297cc8190fae0ed22fdc34f0bf54bde05580c4a5eb1c3413e52f389c21c5c1e152f190361cec8ae52ef828e4bb63588330a5d716e411852e98aea45ca973c80108e54b96955861ea5c7072424f92e18a424b7e9448140a5bb1d3439c52db8ee61f2a96cc49f01924b5e8b28520a5ab47bc39a52d381660ffa968c4e125654b3e36284cca567070c044928f2566206c0cc873b018919e633d812708e517ee358814706c2138438b81c30a0e205440b87ad23d220ec198832f02ee05e436d86d9236a01b42d5863d01ba173c418917d0f2e208c111829b0cf217ec41252cd802a0ab2965c15d0995218e36d875d8eba218a94dc17925360312964c05323c94b1e1e484c6a52b4a541e152c58b0e4792961c15309954b062fa83fca57f16441d352bd8792132a95dc5632573092c8e091c70ba54ace0e192b2a56b1c5495a928ea56f057436284ca8c47040c0bb461d8c461bd430e52b5902e206c41d88430db61bf430f52b3a51e47ac0bc52b18e76031a957c14702f14ab62fa838f07fd4aae9518520a5530e3c1da52a7883e12ca952c3c32547207442352a1a3da031a94fc0d700d121262ce91de8efb1df4424529d818e47b4310529b8e761d6294cc7250f8d4a5e90486daa52b1b6c949c83b102d49be9479263a2ca031a930c7c90ecd495e3c28768a4671c9c40a521d81120322907c04f00a206ea007c00f0ecd481e0ce80c6a2cf459c9475203834a209a8fcc0c50c3e47b639f8848a3c700f4051801b00c1474e2b29282a39f02b406351c58e2e138428e47b58f6a20828dec0f70cae0aba8dbc011003a046a8dac6d90abe1b6a8c4c043231146760e091e2a333010c8db518b83b6495a436c507233121ae1b691b490d3070c8f64867a4ee4982432c715240d21762af91c490b7142493748598d6e474a42bc1df24c521561b2923290a7077c907484d86da4872422c24b240520ae01c91ce903f16bc8fc481386de20aa3f7c03723391efe2b391bc8a3f07848c5426786ca099a110c1db044108960ed8224844f076c113422383b6088a1e3c371078d0f0e283851e87270dbc1c9439986de0e62180c363060109a61b2826884c70d9413142fd86e20f0a17dc36305f90a761b182fa84cb0d9413241ef83ae07ba0eec1dd05390e161b6838487030db41c0438986da0e22215c37308550e561b78394872f0dbc1cb439b86de0e6a213c373084d10be1b9842e88530dcc21444b58a1212d21fec50d07f91d8e3df87628f6b1efc3da47ab8f7e1eaa3cac7bf0f291df63df877c8e7f1efc39f41a5903e06923adc81f0eb51f6640f87ee8e7b207c39e47bd903e1f623a8c81f0ea11eee3de87ba8ee71ef43b947338f7a1cca007c813001d203e409880e8e63204c39847f790261fda421c84510851fb642287ec8f2321143c84779908a1de23fdc8550ff51e8642a87a09003215440047d790aa1f5a41dc85d10b5201e42e88068ff321743fc47af90ba1eba3cfc85d0f3d1e2642e8788904b219c412472790ce1c9a402c86710091ff643387fc8fd3219c3f447ad90ce1eb23d1c8670f4520be41d884c901b20ec40647b790761eda405c85310151f8642987e08e5b214c396480390b2200a411c85710451c6e42b871a8fe3215c3f8470590d21c12414c86d0e09209e4358704904b219438245b1905e16c229ac8250a69208e41185348ed320a429a4767904e14d20d2c76703491d963b281a48ec71da40d2475f8ec60692393c75f0349003e393800e8e471c8c00747218e42003a38dc71b001d1d560e185070a3e205c42e8755028e05dc42d86b10db2205443387ad058e0cba948c40107a1472e0eb855f23950cbe1b0832e86630d8419844b38a1212ca238c50b08e111be285846e88e7142c23943ff8a1a0ffa1e0c37107810f161b883c4877f0dc41df442d86e610b228ec5070a39146628385188a37141c28d528183c24a021c5c37507150476288811ca497077c9255231813248c2929c37b24a54a3e0e49204a43f16bc90f41fd816e07f28fac65723e9467e1b6919ea383158c8e051d786c2475a8e6c36f239949f62b79172a2bf13e48af440b8a2a102a117c1e1045d08ce0f082328463078411844c58a2213121e8c37907a1455e0f1915688670dec219420583be0812100c1df0401081e0ef8206846b078411a515983c24562154c1e305510ab60f182ac8877)) (q (ReplayFast.packedGroup 6 0x1c2c3764a8d951a528c58084e11605528e26a84db160d52860d68368a93f1374578549d89ae2bcaa4dc4d115ed5266753850f0a222b1456184d1157d52563268672a60b02cc982548f8bca106a57cd48f292a2be4753549787da1bb257cc50f0a26144457c84d115f55256a47850f0a260f8c72a8eb31b0a51ec748843f2927129474e5491848e38e2a47c51315dd523638c808b2917070ca44d4770785521e289851109a6137465b4ccd8a26144465e84d11999200e40187c29d67118c2268eb3290b4a0c7485477a5461882697d4771a5d520621f947b1a9151de6aa8d29041634ac66f8d5980a648e26a0c0ed087534be6ac870f0d4634946aa8d591a9a116401c94770ab60e1c3e1871f0ae21f2c3b987472902144c28a8d391a52082c16a8d2b021a510492c816f047208ec6a08d511a5e15ec37285b90b3e184c2f84d599ab23552a40c5130a22036c06f80dd1a9234c432b843a905b20b4a3ec7c9070951ee289851129054a0e32592489ab351dc2ad85130a2251ec69a947d056634a401d820b1a56337c02994811a4a0b9416f8d591a6218f4941844b1a92520e0768434a90334e4694803b29020b841818d5903fe118c13583871a5e1f2c3b987bea90303ec34f82eca8fb337c694803b1a5251ec69a8d3928ee156c289851128fa349416a869f1ab2118c941863b0c7a3524698947f86f647d2a3ed47b1a6a34e4a3b855b007e34a434f8d5902320b5c0768d490c76112c941547b841e34a2a3ccd4124b234aaa3bc5130a2a0eb466f8d4128eb01541d1547389fe4f0aa38cb6728df134c5b054298d8a05741a052bf8ac250a2549c05f257d2a365468a93151d51b69d2923aa8d7161ca26541d80de5072a34c24b0fdd1ebe3d7832ea8cf08f47985465a8ca0b141638ed2a8cb3b6416d8ef2a8c714cc2164743848e1d0aa30c42b00160e62a2fc2d7048e07baa2ec6b90989516e13593948e870b540b5874303dd516611994578a824792a2ac06f0119514e38994518d02129217ec06f0b520bf2a27c5ab048a489aa26c3030409512e35d86e8a893104c1d2544786060ab2a22c3ab0709510e38386710dd14eb634693aca40301b411e82252402510601d81eea2e301bc2d4917105f950fe7248e0b087a1a7c726543d80663b0a0fac0e5057a07740fa81eea8774a641c444b7896e494aa1cc03b0ad20e220fac7970ed5003e0ec81f503ee003aa1bc0e50c8a10b2a1ac6e5286715c43395431801a0772a10d42103dd50be2d585d2a85b20bc41a47418e361d02a15c5ab0b9d50a61c491b30b9d509e1c3929908550a2e14585a4a7ef00f49fb542580aa018aa11c015003a46aaa10c7710f920e22a0fc5ab10b9507625483c4a38f471c2e7541b826e042a002c32900095066325923aa82f1b54a015415a5b60e12a09c549046d50460689264a81f0044a06c01d0231502e036808ca813170c0408236a80f16bc17e53f58ab20b1c31e93f4a80b00440ff54038ac607bc8e3918ea80315b48b553ff8af60e4a9fec0710b5e0f129fdc06f011d4fe629184a4a7ef01548d053f588b619829f9c76f105e197a9f8c18507e206229f7c0f70cae0ac29f6c04724f900160018005044a1e640ee53eb8c9a0aaa9f4d313011d4f9e036808e8e5b1cb43b653e58306452a9f1c077045d4f8623a9242a7bf11d49eec585074d4f6e32280e508554f6656184d315910e2e2ba838aa7af07bc330882f0edd4f5628086eca7a715bc1c553d18c96494a9e7cb31184a0d3c60846518caa1942983c6b10db54bce0599306a527134c357871703864bcc1aa9292a79b02640e5818aa797071c09e874d10321482264c15d0d8a13229b5c71726d54c660e39318a793051c358832ea78f17bc37653c58e2e134c1e153c3839e14a29e0c1c9266d4efe0e48520a77b19ec0938300a5df0d5c10c92eea7771e943d853b98522196417653b78ad20e1a431c34f10c545868b0802d05420c3a9dac5f50c3d476603b81e123b14ece26d84d9198d4d560e19354a7634ebc5e584d516414ebe26984e116354eb60988488a5c3071c9704a9389a62a4a9d5c6af25294ea60e38140972b04840918b94a74f05340c253a581ea03c40dd53a38b3a0ed29d0c18b245a053c11a539f82a206ea9cec15106814e6e0a983cb09954d8e0939362a733011c08c539780ee4e562dc8232a7270544920539189fe073c9165355828e1acc26a833126aa05e2990c82526414c3e0e484dd261d4e3e0e084df261d4e3605681c127174bcc9c4d16501894cd638c81c926694c8e99180c4826b072428380c70e6a1cec393881b026a14829c3c03d01454e162838495024648cc29053838ebe4e063a68138a6ef4ddc0ab82a8a6ef063c9bb82aaa6ff04040df8176a6fb070c979537b8d5e1b6a9bcd35502ed4dde32a84c8a6eb1fb440d5373814248b29b8c29323ad4dbe07582a8a6db04c4243536b8a3a4a4e94986d88f571eac41452958e2e4a529b4d29307854d9e1bd8379098d4d960a88188a6c719ec17f5361879a056c26541658e760594060532f8bea1cd439e87e9108e4cba9afc65b020e40e29aec7150382172c04491f8a5cf4b9c3f5535ba5ba04e29acc2af061d4d5e3ae8178a6ab1d6c3d9535383e22152431c1470d62218c0bc53518e9a1d7a95ac5cb25694d3e021806aa69b1d7436c534b8086) (ReplayFast.packedGroup 6 0xfc179940d24710bce037837128f63a5405882b305e60b7c6dd8e0303ae00cc66d80e50ed61c6c02592391a3917e673792591bb90bce159947b1d2a02c40db870f1c3a39c41718e3b1b760c3c70181d70aba00cc66d80e50c8a07d43b5871b06521e5c0258deb05360bcc2fc8ddc9ce31c3c3524e679caa399c71d82471b75399e125824d1b3539561f4808c9c7316e411a4761841e082c3b043bb85ae0eea719c57d0af6363c92c8da29c33193417194349c230ec41c24df9a6920e126ebc08d1aea375c1f18d6d006a02c42ad83ad070a0fa46c4806f0f8a20cc28785111bf2058428186c91c2137e61f48d891ada00d4058855b075a0e143e587331bf2023a708d18f1bf309346b44dd79ae2373e7358ce29b6f144c28a857d0af6357c92c8d709afb144c2889249086a14ec00a91729aab2be473c4d198a6614bca304d09815a072496b80c693ab144c28a857d0af6372492c8e40939b014c18185f984d607fa2d8c5130a2a375492c8e628b5b014c03344ab8a2614546ef92591ce1109628985111a81108607582ae87770b146f7408d811a52720b4c0d7083502be28985150afa15ec6eb92591ccd023605892831afa52ac0b48e8f1ca2023421f85ac811b020c0588d7d295602bc0b48e5107ea00d42ad92831d1e01bc0d681b30a220e243e087f1077650dc6ff82e3186236cc0c58e37011a0d445b043bb884215c4058855b25063a3c1b885130a2a16c44e78ca5139a0eec25580e5084a37fc411864d05c615e433985db0aa912ae05885130e3612ac73383ad191516c6211871b0956399c23585ad95f23a6a255c04b0a2614541d1442183ae36ca0b4c169084211146cf9283041e50fa210d2830a1e144c7248451094a3a2a0b4c0af00de4a0c0b484a91c92156c01a83890f961ccc210808f02e238ba210cdab048e38ba1c8c5b90be105a604183f50ae202bc0379283072239242ad803507121f043e587c70f9a1ccc40683c50b4e05a404784eb04721b2468c4391810606b40d985110722062c711817116c10e462888083015e06b40d9855b006a0e243e087cd283a05a40c58b6082d302bc2d6850f0a2232fc04183f50b8a4a0c0b0817102d236dc270949f0bca366c6608d550e32122c97240afa50639d473e8e450ab600d422283890f821fc46e78e850ae202bca1b8df90c9a0b8c3398e1102e238aa057ce7d250639d42228e85006a156c1c487c106e6143c28985150956386465c8ca913aa108421180af1a1239742bd839110461c6c2fc806d07fa1f642d84d098a2614541d180551a11386673e8083035a06cc26984d51c22062c5b34e11810606b40d985ef031638ac6d38247162d373e04185c507e936de28785111b6e32fc5dd84e10bde330a6dbc50f0a22137c2718bc70bde33526bed283010606b40d985111b0235d40c38d79095236dc5b0843d15f235f26dbcdb71b01371636a8d689b6f05c46b44cdb8aba00cc0f7479f895250da070c64d01d60b8c157408d806615743e087cb0f9a1fc439987732882083c105876100de023c04680bf0f3e38dc71784a901c11d8671582bd0ec1038632c943701c21d866e78e111bf2038e181915481c350dc03783c1011e0f140468533017e0704056842d01c2038c3b0879f82e234549338dd68ec3141466d82dd0f3e1d826aac0330aba144c28a82471c4638dc7198e2f1c5612a41c487c10f9a1fc4a0e8533084e11ac71392590416371268cc6330be10fce2b4944081632be474e8e3901623954a4e92831d221c2c0d681b30a220f8c1f383e51d4e35540c58eb10dda526ca4e92831d2210f40588e550a26144465b84a91d0102c671c8db70ad200eca4e92831d2202c421f8e9d0d3e386468c82c907e63ac4124941487e736dc2b4803b293a4a0c74880b1088a3a9c68c83f31aaa5244a0ad41503dd524e026857f072d02c668c80b10a1e144c2528c8b191e125474e4d198a1e144c68c9492a93b2be4a4e4e8187a63a02a58c161022d52be945851ca95b16a43f987250fc21f1c1e28003109947f602a91fca95715d4a54c04722e539ae289851528e9346668c83ab1cd5529e04181ad0366144407d816d030e12a42248b60a83f0914a0f54a58a9210eaa4fc50f0a222d9c66184d5198d526e36a817116ce107c5b7548d8a221454a42c0810b860f42759c64d055d380636485029b0b006c05140b181623a7457cc50f0a261292058cd85290a02c428785111c021b2428181ad03662be40c283eb1c012be6387848b0d522be4a468d8501623acc71c548d8a1e1444580848d15e13ace172870b0366107c55f834915b20c8c8aa833e9b0b122ca4e4d198a2614541d180551a312c0e2498ac481633804058850116063614a4d8eb1099e143c28a83d507d60f8c7408d551caa16a4018806f0ac23acc1c48af315122b9c3e587c502d61ccc419918f0b9a4acc2fa948c81632c0c6c28e0115ee3acc1f18e54815f02bc058871a9607526c57c851128f63a44a4f8b03083e2bdaa4fce010a02045c336870b0dd1527638786a2a9370fa4700ce011d4e1444a4d8ea70a1e1444a4e8b00a937134ca4f4e019d4e143c2888e011606526c58354998a261444a3f4e01a94a06b40d98e392932529ca54818b008636dc15e917f1c0152a6a5394a5022d529ea5294991c72361416a8db6a94b1c2c33686eaa947))) (q (q (ReplayFast.packedGroup 6 0x4b246d18531006e0b0c2ae825d1b9617e473e826b1bce08f403681ef0ed645f43cb82230a6610aa2fccdcb0afb014c8d745319b96165404689cd1a4a39f2057c5790afa15ec0578e9123fa364c29885f90b5914c62bc857d0af63a448fe810b0a62370a085d1fd021517e615e8e268b9b0c0c156801d289916b628985151d3914c6057857b1b260b24713442d808216b2057c57b0afa02bc57c85b088570bc41818df501ba0a6a057c70f0916165405786a28217372c029944c815f15ec2be80af25063982057cea70a1e144c057810b18661254617410b815e3a9c085857d0af63a42085ce850af615f429885790b2a39ac6e5924b00a651341788df51b26039414d879d0e8a042c04689cd1cfa499c04c8116821700dc08540af815e3a9c742857b0afa14ac1728d931b6e037c01b8e911cd601046e58e2700a61d0c03080cf1cf902be4ea83b11d4e3a142bd857d0a5614c4297850f0a22165475a80af085627341798d9305ca17e401d8c331862383c2cc84d30f8a20cc2e6442b8a5614c428780df0072485c1c387c10f961fc43a3842b085a043424a8c330cda4eca75ac50f0a223ad406f8039242e0e1c3e087cb0fe21d1c215810d092a0584619866d0a053ad604689cd1cfa0b94758c183022d3a9e2bd857d1d4e12ac9418eb11cc210fc4ea4ea78af615f42ca844108b63a9c7304eb18af615f42ca92831cc2110c21e808d015e0fc473e4ea7a8f6273274ecdf524b23702730c5130a2a374492c8e609d2b1c3c1c586a49d23144c28a8d0524b233aa742c57d0af6370c1078d929c1f14ac1c24dc38a26145470792591b853a06a3d8dd09cfb144c28a94789ce30b7c8bf4e55841633aa719c0eb1b9f010c08c4d938a2614547194d898c660a3a6bac077046535c612b851e9ac3010c38581b301d60384016807706810bce04683ed05e534960679266939b023469289cd07da36226afc303055527360468d251abe02c40468d25139a35c46e749cd9aba075c6b089cd1b16364c0588db70aba0dc43b387c91aea35b46e2c03b070935d604683e71a4927360468d25016227346b88dc50aea35b24e6cd61139901e6288851500f20f426b0c5a90b5635d4a468d609b8b35c46b68045808a45ca4e6cdc51aba023469280b1139a373e1f38d6c939b27346afc3d91ae927361f581d70aba36dc1b9803b070a1f0441186451ac61f346c084a9078a01c46b0820f041635946af89cd19c5364e28985110c7618f46bc947f1ac535561d783ad1c9934be0e4916699af3a142548e9496eb335c5ba42f39a5e0f9469e408d811a0f5c1794ced84820f6e0b8808e85e702340588ced1aaa364ca468d610aae0f6c6b680351ae20bcc1c24d93816233b46aa808d291a35846c08dcf0b5609142ab80351ae2364a6e2d2831af1364e6e2886a9aab33b414a808d291a02c46c983d51b6635541e98d9e9aab16ac122806d0aae0db401a8d551b7a51ec6d584452442486c3e087cb0f8a0c9c3f887331066038404785d31b2a136ca1b4e0389b637ae2708cbe85e716ac122806d006a0bca6eec6cf0cb935561b6845d283e46cc9104ced9b760a5604680b11caa33b414a8d890bf23554a3d8e948bf3144c28a857d0af617e26aacd1d0a2214540eb855d291a37ac7018d550b4e0f4401180130066082c6ee9267017e502c398877119b6399e15981189c0752346f580330e56082c68e8ddd24ce02fca054d5586e645f441192270c8a18ec1938e0301c23ad214acced011a523472a8deb0162355414a8db71af2082c6af85ab00da15740eb820f1aca338c0298e7107aa399a738c37322fa208c111864504ba358c18181fe9ccf36042d580330aba143c288872b1062399c9f342959aaa33b404680b106f2144c28891f51ac60a546e7c3d31ad90a566db80330aba0db414a83851ae3373c1d68d70852b16ac0eb87c10f9645f44118773289e0a548e04dbf8f961ccca054d5599da16ac046948d1caa37ac01980b10aba36fc0b08d549b7f33b42d5808d291a39546f58033016215746df8d55a7ce1ccc3e588390b9e082c2ce838507a635526dfc08d1caa33b4a46808304b636fa66bccd709aa3362733c5d309b613842718cbe9b7f36fca468deb0e16143c28883d50dda38dc7338bcf09aa2f2a733c50f0a22136c9d78bc69b7f16aca468deb01621574041870b0366096c1a083d307aa1bb473381711b7e39442e98355069e4802733c03327ce2c44590873106921dc48e04dbf906220e48be8773289e0d1c8e04ced811a52340588d61291a082c6768d591b7d37ae125823d1bd539561eb808c9baf0e243b0d349011d0bce28785111d010236a4e808d1bae395473382f30ec239c403785a90162155c75386c90ba620dc3e48e7d1d223a72753c08d1bae395473382f30162155c738876100de16a473e8e910a1e14442818161011e1ccc3e58e9d87c6367c7088af91b5d39f628785110ee21db43988e7c9d2302c417991c1041e082c1598e9119ee33f467582bd01c633c2748c0d71ceb00fc92681189aab34046ac8dc88ec339c405882f31b4e3a446aa876123813556a3d8e750ee21f246aa83e31c8935561b99221087e3552748c0b11d0e38aca3d8e750c76155c36891cb05ae4fca740c7cb0f8a1ccc73ec833011e174c700c1611c0139c6019803507c6367a179cd1d1d0a) (ReplayFast.packedGroup 6 0x10e42444d85802236129afc49f25c14d268d9884ca6833c0477c83ab1df511ce1c792a908e61ff43ea533b871e11ca0b9c13d032e05ca998c0eb05594b6601180a2a5af4e9421d52d189161482966c105162d4b2602a9236a57b4b3419f47418e820432943c0ef055949ae086800d011d497600d8232a4b301f4119524d803a0ac20fac64503e94926941946ca44f071c9c25221838a4b6290ec1c12439462e122918a90d71584435521b893e37f2275c44509d510b6268842c99db01b46764ddd8abe3772708c0351c21485e01a9444a403134c9d551fd893e4c628fac1c526614776271935e8eab0d243aa4d2b839234aa3e1c5690f8512ae26a84aa80f3156c03c516783ae51a28afc03507113336a438ccca1df15848c74eb589aa4eca753c35725a13a8e1b291dc9b8b15a46e24e6b848a39aa750c03b28793a761a793c89d3713dc9cd4e95839e4d02742c4f525793a06361926a9cfb0db4910481f83b6207a28fc2530a3d095e12b93969cf314448af4e6f8ad2117c3e14e6b80da39862d582229cbb00fc08c4e4d80aa48e2713c68d26d9384e2c085830e25383e1e1937507fd382e16782d31e1137f618d93a89beb01741d14de789ee10e26efc589074937563868513025e121c6e8c0590375372e6e58499093e28126e5ca01093629726e4cdc31942331c24e8b069b87370c649849b15c9370e24c849f15ed37066e09005057a3faa6e0c2d5057e417a6dbc45d08c640da6b8cd7121de0b6c8034d71858a0b0c81d4d6185be06226a6c651055d23260ef83770b22479a463c8c711921552275c4a90f3e13ac3f9c80b0fe535267808f3d057a3d7a6a2c41f09b240a216ec29305b934c630385549a5702ac9c4928e99d7172c38a861e93ab02b42fa83fe90b7075429447c38076508238fc0770469169e38486e68a6b07341b444ab8292042a216c48d10b64cec28d410b838605e2057c2db058e365203cc3ad250d014e57c8053250601e40578d4d1d160f8c2ca808d1d36529c1e98e78815f014c94180af02160f8c747410b815e01e40298595021603ec04683e31aa1042e085805308d60f8c2ca89cd084a01e40578513035a06cc6a8818716be05ac71b40af821601e40298595085a10f423584cf0a2606b40d984ab16be061c07d808d015e12a41e98d44895710f4235850f0a2602bc26a8cb8885b014c9418041085a3432057c5130a2211ac21e8cb680f30f9c029caf902160dbc05785951aaa014c2ad84ab011a2734179947b13aa1c7c6a68daf1d423a2c6fe81d70076191403c88230a6901e62d385a900f239e238fc9d50b2a12ac4e6947b011a014c2ad8af90216355438f8d311a9234a4a40864501ca11ac01d94268e3f12ac57c80530b2a27340858d5500823564673855b00760e143e1871f19d5346623593da99d7156c057859f0c26143c28a80d5083527562ca84ab139a2be4020915506061c3c2ca86a893570b8415644aba53e109457c810b1aaa143c28984ab0e86322c24a8c8e8e872be468844ab95f2042c2128d5515b9014e680805325063922029c9ab084a037c6cf855d006e1d0c2558d3d00a601024d5c595011a34f4020857d1a011d0e3a18e228fdf51c45b1479d9b6605bc6cd45f98bf2365416a8dee8bf30b0c15f8d9a80a7014c8d045b185aa0b3c70345ad80ee09ac11745358f820e12298c4a928c65072020c04115f23752020c5311b920104675453182160ebc05785950ab614d4298808d139a34ac6c781d71d020dbc289846b087e26ac4d683870f821c743f88d190732208c025863b0c8a377c6b08dc08a6314d42ad810b075e144c21283870f8e20bc2988dd108d6322a298c5130a2214c229ac03b1b1d14c61bd91f5250637049fa8dde80830104245870f0b2a4ba435144ab807a010469e44258a624a0c255842508b21134745869f041e384a212c531250612ac2128e490886393434f820f1c1514c6255855d03ae1094085836f015e144c28885150a62372472c82db089e39241bd91f5086a49246f980db004600742a186370a920f447228d0124960bc48f2829b0f3614d413585af1bc514c625580370aba109407d810b0a26144423183ad24ba377c1bd91f5086a492470280db003a150c31b82c30a620a6c17882048a6351f43ce44ab884a12ac6cf84631b7912ae25592831b5512ae212844d1b3d10961f18af9084910ae3e98770884b1094941842b1d5a116c74d442b88c211547514425884a11542248e8a884b3a3c2218e9a852b523438581b30a22145437683410b6e0abc01183d082173a447358e271cd6368c08585f91cf9042e73584250216150c2ca855d052a10ac01b87432506398422684431c8216c434f8e948857144c28880db01be10ec730442582161514255842b1cd61092215c5130a2218ec31e8e6123ea16b2212cda303ae372c25585590216150c2a080af0b2a14c4215808d139a39f421280791cc239741b988230b5e16a46f38d711cdd10ae6d18db71b96014c2558da30a621e5c16d842b03fe15640858541015e09ac6f387ef085a39023f7c03703ae0db423188230b5e397403c8e7d047a0e2496d87ee8a63372c2ac884b0a620b6c2168e4108c61982085d1fd1b4627542d6810b1b6f083c6e14d9381be110ca0d49d5a3fa372c02981b70e1e0a444ea830f040927568fe8dcb2496)) (q (ReplayFast.packedGroup 6 0x93412182491f513f168818faf047e3f12881c24b2aad42ee85a907d0416443a838c07d066603cc0af503b841640ea3bec77d042918462c086108ef31de43a7504d90ce49dc22c843f205940fea208cc49017202c3e24fa79f4e090481f4fc79f8e413281dd13d089a40ea7e3c23b048e3f1a7eec44b08c63f74105902a9f7f3efc105927122513fde7ee8fe9aa6e3fc27eec44b08c63fa27ebd0af20e2082c8814fc1a252082c85d4fbf9fce3fdc105901e9f733f047dc820b1fb93ec67df8fb104163f5a860d145213e082c86050b9a172420c1059122aac7162c1005441a8822bd4ab0c48d15f9510624d9440aabf04840918c5ea4af16bc92b881ea54b1c64952861eaabb19b4374555b848e3f2a78ecf071ea6082478e55599f2a3c5c1058f00aaaf0914126904aaa5754ac122824b1de155567cf8f0704163c72aa9c589080a1842a7fd4ff1ebd3b1676283ad1d9920ae4158f02a80f01c4a03555188b63b7a588c3291621413682682411f613eee123823b1f753af611d8ebc9f2311742228f909e333c64781820b1f3520ae7848ef91d723b4c4158ef2aa9f07441b4554d88ba1f0aaa4d5491d72552e1208ef0aa93551c11e9530aa8f3aec1058ecca147159485152db87e64b6c6e2554585de546417451478aba451aaa1d53b1e0a3bbc1068ef4aa7754ec10782091e3554eea9d8f50aa8315842ad90a0a24f15742b18569224d54fe2c591e4aa7b162c13991e4aa77082c7875539aa723b7c771844b1dd954e6a9c8463089a3e42a9ccf77089e3db2a9bc44d212554d6021917aaa671f043e683c4aa633cbc1058f0aaa5f3d8c77b820b1e2154b68408fe7089e4222085c1c3021554962c094898ad6169264acc9509222b826eac719291112ee1d08ddf2a36549425d8dd4aa573af411f8eb8a8cf3b3ca338f0684f309e4a785529887e115c7c8552784764422a92cddf2a36007421c55078cae541aa91c0371dbd54862b091f6aa3f3c8c11f8ef4aa3b1c2437650d18e3251da7eacfd521a208f483e47118e2210d69d28434aa371c342c494cf29f140a6814844b20394a8e951861caa3303ac08a5517a3de09a2a8ac71925c905d60df8174aa2719b435247b58cda1a9a0acd26d02b249023aec6b1028e1b6e3ae86da8f434df43da92ec85bb1e8416e5369a6d21b62a7ec7110b7a08dca7e807b037554468de93ac8c47138c3114bf7815a02ac5fb47a78f221e9aa87c41f204d54361f5885aaa17402c86e82c320cd54262f585548daf20ec36b550781ee10e2a82c4f10dcd53cea7984888aff01342bf4173837e04040b9550386922d0a9a1c4e1268553f603e94fc853b048414e55018c9a0ab260fcc251842134c60f54ff9ec60ec47ab54fd8b7a08daa7dc4d509be3232a7cc5890741074e0e98528a9ef14dca7b4c4d8246048462654c1a99a5302a7bc5390c2153d603a8073037553ce02c83a4a9e316f411954ef85264d8aa76c07d037553ae547810715894f2608184e30e2e126c9e454af80360e929dec4d5029221b28a8c5bd04610a961529150876707141d952d38936126454c491b923e246c2aa47eb83e64ef2237c717295d0ece1c78123093a4b4c3f5874d0fae200409d83b3089a11baa74c5810b49539e00f83a4a9cb150c2a486108b4f17942d354e3861e0c3409691e4a4b30cf492c833e82b3056411954e18e2e040427093c8a967138ca595211828e0d1c90854af838e126c08284dd295d4a26944851ca9bf16cc2f854dd853e0cfaa6dc1df03c60c32a6cc5bd1ae94f260df851d1032205c3a691e9279204f2a6bc7090dd14de674e834f028e4de2698c60b1a61535626f81030a36534e944813aa9a3010c08a54cf890a120409783a4a99b0dec1bb8480915b22b44578554926724c44998554a9970a8c18754c985b2426aa63c2c720bd4a2e24d81c702064a2c76554c5893e2ef2973c0ad25cd530e8318a951536041c53f54c1a2c6121aa5fc153087152f605e81ba8217042c28d5479890e51e424054bb80f608ca90dc121243552e60828103164552de05992e7824e4b9aa5ac6af029252ce36c875d8eba05da9a1d343260d4b9e1c7867b25cd529e38b92e0a93b148c35152c389f24b0aa4dc023003a02f29cbc13106254b360938470a3d74b348f58b3aa59b04040818c34a3d704145b25063a0c64b3458650638202040c5c24fef86461a926b8cd711fde418c851410ba3d6042a0a1c143272d524638c92e0a0c70b1c16d9062a90f1c64a3847ab86c619ec3d593bca9031c5c26e851ca5cf4b9c1ff547d883e11c23dec7bd255151e60958438a04b406c81283ad206151c609092e0a8db0a7c9205469835e0c4aa32c1c3255f0d2c9575463899613140ab923aa8c31c64290544f824204f2216c1c708593fbe6b88feea88b1e941805441892a32eaa1fd187026550f6388870d06260ccc0dd5351a6a204f29afc71926bd1b2e36588248aff15fc1cd542782ba055421c542182620c42a0dc4a30d511ef63de8846a82b127c9df540d80763c9a9fad3a508714f6e0a4935726f5064608081388287519477682c31e8104fe0a18191027d4f260cb8176a7670b6c23187c28eab1c5c3aa53af80b608129d5c15d06854e6e02f91e4a72f5194784514d9f2a45347b74f839f063e841d68f76a70b017423e83a6a6eb407c6db903aa6db) (q (ReplayFast.packedGroup 6 0x172c54d827f01424dcc558818b15b2563c0a286b106920a4c3d7878c8f7b1ef457993350392020c73a478ba0e62b9c29a8323159a094457b87150f1541d68398ae70a6a0c8c566825115ee1c5426784fd15e641d4502878b850e0a0c54d8ab10b9602cc3c55073a0e6133c27e8af320ea1044502507584a22bdcac48abf03924a3c9788ab104fe2a6c1a992b4a0e714d41918acd2b122afc1288af7039a104450290730b962a6c13f80a126e62ac40c5818d15b207cc0a6936f06920a4c08c9405215541ce83987bd15e541ce55f81c91cea020c7194e75a45a062c56c81530692480457847bd89fa10342948add15ce122c251859d29961ef45774e33a64a2b723d3d2a3251d1e1e27e885a84a30734ac48abf04a22814143828315360794558850101324f34918915303664c6c3d34251ab122afc0e6825105120a1454d8ab103ca17942808e330dda1adc11887a684a3073405f95f5039a57dc5789589157e09fc54d81e50a0238cc56c834504a2171437786ed0d6e1ad4a9a95571f5e41e41ec9073095241d49e8843901ea0622128c27f1536562455f81cd0a0238cc56c834503ca02fcafb8af106d20944041818d1cea3bda128c1e5068a09443c387ad26e20c8c56655f782a64b0c27c91e107c2062aafad13d051d4fd605d864f27e953b6280818ca63708bc03d94ec8f4f4c6c56c83450432412a17dc7a705f555d657885e52a131ae437654b783e602ac2fb885529334b54063543f864a19b435553e786461a0c354535b863a0714080935b24394f5e24f8520a62717dc38c9477277d4c0638c9301277d428ea8393ac9f9750fc0dd4fb79f6e08ec7e54ead83c2096a755d50727a20ba2747cfe721ce0b0c8114e518ab6428a71bc1e12ae936ce713927126213606341830e9aa307cc5bf4d258bfa52da68ad5090dd105a698993e6808336cc0208e5107ce05a2020cd150076349402081690a1e14540688d8082d335440198d25008218d428a8d150a1e05a26ffc0d7051d360631a841a9a4b38dc12382491aa20fb475544258ad618c42f840418162082c68a805300823ab46ff8d25084a0b6c9eb4d259b0202346928d509bff18f431d8dff29323a3a3d8c1cd03110b761498e9d020e0b743d855f3a4e202ecace55f189c2070c9b54e33a72605449168e330311201e34084808fff1bcc378841f08e212cc40387feabdf0c941b455ed8c1a1c4aaf5c5850741055e0ad81569acf38d4710845f1acd16de35e85b709954d5e9ab86d8abd30c8c29a43cf8d7a15541e784caabcf0c5490655e5863e4832af1c15d0d8a0cfaaf0ce93089a395a9a6c4e3269a188aaefce570716346a2dbc3790ae216da0abc15700595776aa08712abb700fc8bd52cf82ba4b3aaecc5090a0e32fa35ec6bd0d821552aebc017005204528bbc01322ed57562c186850aa9574e2868507195157461359270ab73143428495b8ab9f117474c55cd82da1f8cae5c80d09cd16de2db8554ab9300d4ad787dd0709571e23a8e5a8c4f189c38943c78a1a142403885af078d569ead895a72b69571634086a2ab87007408a55c18a12141c27b84fd193556fe12e828eab7b09248bc51b9849a46e2addd1710cb64702adcc7d10e3a1f843e083c100060e12ad7c50d0a1256baadac5090a0e56d2213c5090a1618ec21347f38a12142c31d84472b721fcc21355b98a12141c367844709c956de00e923aab671424285844b0c7656cc42655b58d9e1392ad9d299084d56c628685090b520efa9ffc50d0a164ffaad7c06f078156b60b684e6ab57142428580df085156a61e095a78f9a2022ad2c4450f8554de2d483c4a4af02cca9b41db83b6495aad1c6650cd634c2ad0c6830e25567602f959c8b47168c2d08554ab3f1a043524fe79fce0b6c1629002ab3b16441d2559b9e0a3be41d68efaab331a242434fe79fce0b1c82e55978ca20aaa9ebc56727ad193e329864f0e2542062239080a11f112c8474fed88ba118c7f655958b0e0812ac9c6490c8e1c4aac8c1c106ae02240bc40f9867e03e436286bf0865385670a81baab1f17f4ac6c1f310a9562e33f867d0aa954262ee9508ab130c9429a527fa4fe19f433286a4a55751548ca82fca3bf4aac8ef5587838a0502ac2c3252a254efe38c93beab071994351558188fe01741d3557f8d02121aabec5f701564a72abdc5370a76533ca3c8439003a0e92abcc3a129f255de2c68712aaeb077c13e5573a45609f2ab8c6b70dd94bd697a83128e5b1cb49f355378bfa4bcca9b8268a233448c2249118aadf192c21944ed901613b2a73c54729cd55b629b85410be14b9e2fa92e6aad706c40c455698bde1bbaab3c1c106ae02249ed55358e3e54d411a55658b6a17c2aa0c5a30b42479aa9bc7d90f25014e02980b0aa6b01f40c555258b0a1692a90c5b523f5522e38c948aa9a7334c66c84db16e1532e2ce861c9c23156c70852178ac2485aa62c5692a8151060c19534a8431714a90539b8d0e532a152c6bf05494b0e35c92c2a6231a34a1052718b224e6a74dc6c11d351e2e1b2878aa27b140498850d18e121894aae50bfa1a2518284bc4051bbd18963129524a087425c107820d2085425e84b8209217d36fe6df8384a21f071ca694fd59f523f52881ca9b298a2e9a2c0c5810ade16927e2ca9b177a12545dc4a9d891a126c54e4fa99f8a) (ReplayFast.packedGroup 6 0xba2affc1070cb652ca9b3c4f30ec948ce34084a3299948061bc837b0d7213d426251838c1e0ddc1bc80bb081544e60d781a9031143660d5827c93bb44e42269036937744cc88e844b2281265e4cb91832139265e11d824921b124ae01083750032018c3d887ed1ee2113477347ed8892111476f47b186ea0dec7718f8b08be3db23b2c15326cd1d7e47a96012c0e18cc236c46d13b21d7c46281c50ec91d7e23689d90ebe1d9620b88968ebf11b44ec87b1028a05444cb836102a6274c2849601031a03ec0d889db2c121d94a39953d2bfe122c07d875f0e9a483418a813d11891d964ed96070b8a277438a840d118a105c4dd89a912fa225c05681a50eca1d7c42387ed0e9a18644ea83af027511b6b0087b102a6274c2848151132e0d840d881af028a581444b81c92a7a11b44ee84d324020d344958289118a276c4be9233251d11b6a9e81c92c0e171428486b306c20ddc1bd85e513b61c64b04861f25ca211c41e848b034a2094241846d139d58261bb83790be617d420589baac0f0dd41bc83f4ac0b5814143892aac0b1ec40a889970a7a009c2a58545047208d414689db13520a0c06b894b0b4a08642ce8f2eac074f0496a9304ac03035444b87b1036254f4041815313a614240a8899706c20514aff9323038a0842affc97d042154f61bb8379015602b4a9e47b18f6256244b1497d86ee0dec090812312f9461605d9184a4030dd41bc83f50b8a48024bec97d275a273aa9ec9bb230a252a82fc2d720bd1ec6159802b003204643d8412d86461a0c187830d036e04b4a9e8712abfb194c21955fb8d7210e2832d06505ae4022832d0651fe20b047f05065857e0b6483255f9952a127c5c055dd8e2612f4984558f8cde1aaaabac4e103864a52aabc4a50d513f9e03f83d09d1f3f9c74745b58b6616d438954bda9ea52f2a9ac349240154462b8864b0ce5401681a8feb058a4012a62c2d10592442aa31c5ed0bbe1552548d1eb1522041c56351438cde15da667c49b199d449e0959430a20b192c21c50ff8e1a1aa2843d127298a421c2ab9084a07b19943358554a02343fc81e901108ae405a81ec45908b6441280ed02308a64072819d1432066115c81e514388b2118c8a1545f846608bc2e0833ea8af163434083a8a8631a04242540580720e12048c09122ed207e12e9270844b0ca4a1882248e53501c394881ea7b71ba49ddc7070d454e8e0e184d507854be697c9460a72f518440c92098fae4e8a8efc59d0e32127c8ef461ba412186a9c8c68d272d3a3e7479088a6c70d2499ac29326e24eec9b1532b88025672984c64f08714c1e20083a4a54715d4339525d858a0b5c16d9000a013402416182d521c9402680b82bd201144068868463220145be12185d322de487a0bcc147069e05e2918c4db27b546a6a8891aca0e718a4aee4e758a72152433943db80de0f6a719c45d22bd2b9e15987c2959b014cac94a9b8a264c22461c65105611fe62b3945e8ec715a48af40c984d6515c28f40c38186064c064446786c604843b142fb8a3a119c3fc881684a31aeca4b93908423230c57a907315ce39d41088a0505f62a6c1288a89011238cc57981c101564bdc39a873b23de206c1e1851b0dea122c13493e703e62b32573cae71c662bcc4618af504a22a2426784d52ae92b9e1088a0505f62a6c1288a89011238cc57988c315ea2bdc9c6840f15cd39d6461863515e938ce461841515e90bee46182fa95b31bec19748c395b22bcc4618a9b04a22a241088a05038209fc558920d064652dc5664ad9842228141288a890382230c54d8ad9240a09fc9788ab095b3094454484e11cea2bda461c211118608e48d448c3842228141288a89011207044618af70b9638ca461c211140a094454480890382230c57984fb081a216c56e8ae70916128c2ce8aef01924cac95448c384a22a2446188c515b2133c26a8af10a221ae491886e70cd6199491487130d02562c1e59462a46309445448ad909aa2bc435c85110422281404488c3118a17142ed85e9266a562c573860f0e252b661088a0504a22a24959835106962afc56c866d0d761bac1f486e8a0eb172cab35073850a2ac273ac4cf09aa2bc43d7c6b9278d0bee1448af484230744af78283157e0bec57b8287153607941288a8906a2084410b81d11562086456c922f24da0da40aa8323055a2b342a181f30402410217dce7505f61ebc83a90728f5f172c38a8abf04a22a241aa87af0422085c983937b15b250a457850758bee1e3642f884319d50846108877583a20c8c1b4421184220bee1468af484231e3457b828715362b340e895ef157e0c5c0f2907505f61c04918907303e609943ba8210a463167456e507583a257bc55f828705220a4c56c86bb248249b41b481b300fa0a0ca7893950e261a4c37442fb959a0744af78abf062e0bec839c28315610bee2fb81f305f609923c6c78d1ceb0a1c54d47af84a21ebc544478d851a2bd42e5825115120d5c56681d105062ac40f985f704ca1e343c4824f03ca57bc55f47af89c2105c579478b8a6e150c33942518f162bd41429589157e0a2454d81e504a22bdc1a98ab12bd22b340f987af1cea41042be8ef69ceb3ea482087bd840207fc2a0925c8f5f2afc54d81e50c6641f23c5c53506462b34ac48abf04a22bdc0e6907315ce41d43c58a050f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x50ec3cf430d8d060c323ccc2f112950776072832903ba1e6490f490982a20cea217c50b0a1210ba482c2d705aa40d247bc8f71203035c1de48f7a4a20ef629e83750a8a0ddc1de916b2299108e38c808910d10ef61de8553084655621dec3bd084621c67ca820f1e01108e29e854522d50ef61de831f1e990ef61ba8f6f12be153c01583bd055a35221decf0112023d342b488f712be35241bb837b275a26b41bc8f851f123dec438854f00560dac18182af1e2e0c9c02688630846107c1c387c10e3a1c6c1de949292030dec7c4895f0a9e00ac1bb82b71e7a0ab415793ad064e26b4431841f135123de01d8f0091eb470c1c348ed8e0e1a9a472c2f1051d238603885af2a65236e81a844d226d22e638386e89127262c9d689e4911b122c826475f83924e241e142f185060bc2278c4f12c111d662529451091112be1ba8379013214041fa42f1a30612bc3af87591126223414288b905e225b446d884704fe25b44b085f5122233ac280897291b7133c40e928f09fa25a2469d25d20110bc62a7850105e200ac156854f0a7a19cc00c802b24a204640a148b9850a153c178802b111a0ab43af84cf11c2241413f88db03ca234c480928f10361cec45c88aa91a723842a7802b0a7a0dd400c837b09f6242447a811b0ce6196c7f48e8e911b0a14446875f2306234cac488ed1212241438a88e491a75624455488d850a1404455875f099e460c44695ee9173460c47680ad2671224e3ac84af0ebe133c44988b911a624548c1831f050a22341b448d391a60c7c14288f72b12241247bd18311ee562447648f791ee23960e288e491ef1c5429a890891cb02b42fa929d2b1223aa446c1c5039a07544768901111a2412469d58911c922e62578759112624cc45c831f0eb212bc3af84cf230656244768909050a24142fa88d304fe236a469cceb108e2074947920d1201224e3af8893126e234c1bb837b11ca23849d6828511ee09fc4828909099e14f42a5837706f6236c2f8835303ca172c95a908b212224042358523213124de44989338a0222aa491c8ab11a757a445c4893912649444698323122b140447248d3803200ac29a88e102260c7476d8ef505aa3d0a44ec1e51de9224e449827f24a2227449d898b03ca0c741918ef4913b224c13f9251113a236caf48914913b07941a98ef691272384af489588eb312bc449827f0ebe460c3ac8923015a24ec0e0889c914f048c24a92e0913b0a1449b85f50e2a4a7448f4759850a1d62431c37906f6263c96789ae8eb31d7c0448161004e006405181c1099e460c1bc837b0eb2271c4fb80ad018a1cdc8f4959102f205244d092cf13d91d663af80890382133c8c1875910c6272c4d280ad028e0d2c94d48638112070438a85cb10c64d744c9475986f60de4967875f011207042679183113a1d641ab89cb015a031439d881b251e3af44f947598ebe460c75e8758913b02240e08f8b12e6259438a85cb06ae48c23acc089099e227495989ed13ee1d64255489d93de27cc4f4871520e9224e257875f099e13ec13f8285113a05840138019014607048c1854f0a7a152c2a288a7112624ca453d18306f20dec04488a7138e27bc9e0873723d251944d092cf064a27b44b683510955229e1b3925101123b0469783512bde25a244ec161050a009c00c80a309f61d7c26791830a9e14f42a5854506d2069c928889d1266233c044878d26b63afc3938969063608d4a368982913b07044498089113a0d441a58d2f11a625b44d0946d1d7e0c6c4c3489d81123b02449c923126e2236056926e8f1b0ddc1bd81210246260c9d689e08ebf460c449875f113e0a1413f84fd10f213ec43e88a30bea133c45387150b960d5c277889d0f1a4dea3afc75f050a228a3afc75f10f2070c8c18893099e17d438c83c3102e206c8f4884304fe21f49c9888d22620d5c1a888a7110a1aec33686e92c0b171430f513186f60de4967889d0292070c2679130a727070c2678147069644c60bb8897020621d244cc889275a2262897c1a706d11d7e1429589110a140445388a30a7a152c13f887d0be2172c1a981e520f912be25782850ebd44461ba837706f644c48888445225d1d7e44888a32306224c29e854506ee106c42d84a3113249442d2838f0b3a3dfa257c75f095d4cde1ba8377126e25b44da81e52b3544e6aaa8f190daa54ba3afc53504fe1d7c1918553039a009c2a59139031a06240d88151046a09f438483ed27a944e6013854b0a9e44e48ab9393046a00ac00c811905ca1bbc37583ed0e12453c13e475fab1214f40b0875f0a9e00ac00c8673023200841ba837b031a46bca9c5139839a153c01580270a96006418f8119227206240d88151046a0abc97a44af804e0064257827f01451d660e0875923d21cec40b937d266e270a258c8e5275a23da257c285095e581c29e854b04fe17c2257c4b1095d4b0695094ca9f5f1cf40634f8b86a207947d74ebd864a483247dc0890e4f3b0475e8eb88963494401580192c0912be8c196072c1217942e2837b11da241447d850d015a17d4b0588e506c6494445581c50242031c39a87e90e4e4b0425884af1f15582e1bb837b275a23dc191920d06d224040de9515092a22aab04c37906f65172b02c1151d6d17ee9be87550bf54d7605685f526b924ae49588f4a99b1a04a665601853e) (ReplayFast.packedGroup 6 0x257c00c802100ce14f42a281f70c26169411c907502e6550c2a9927904e609ac34195a113d2544cab24173804e0c944af402b80563c12052c0190042019c29e854503ee184c2d2802720ea02944b4859d064a3d42052c3770a7a15140fb86130b4a0dd400c802100ce566c05285230b3a00ae01390750a9e00ac1ba837906f63d447c68f871ee63e6c22284a9122a258c4e98f3f06424b3c1584115814a07dc309854f0a7a152c2a28115119e48cc46385a5117e23142ce852322220e3c4e14115804e22dc08a887502cb0c94aa7411583ee25844de8982814b08e40fb861312022392013c1f712c2009c05288cf0e3204540e188ab02ca14642678765119a13444624165804e029446781150386064c0fb82f1116620548f78ea31245045605281f7004e233c4b0811505e222cc4de88750e32271ca3092e5102a205c2e285cb23de47a446b8411095e480446088ab119a4c141a882450955029608a81f720ea258417880a5038e518440c8815102e206c410874d23de47a4421871902ca06740cb819f0242048c4a68943137a219413392e51132224c12182450b8a05cc257846682cb258483a92e0814b0bc408a823903ee184c14780d7004e276400c802b05660464082888880c707dc83a896100c6524444f406383ee41d44b081c502821d3c3a6873b1032031ca308950804f48cc159907512c200ac0108019131e046420b80630a46009c0b284f1112e25f4ac380a5038a4c72013c53d00320acc08a823903ee184c2a7802b004e152c1bc837b259e13143b29609055e08d4ab280a30ce641947ea411590fa258447b83bd0a4648cc08a9367003200ac159811903ee184c0b2846d09e30dd408287b10fda3b9a0b2c54f0a7a152c2a288c5118e233420f87b0822b006401582b30232148c919854f0a7a152c2a2837b082e04543a58165118a231c0838d45119a13c433991dd11ad0596919907512c221e408088630f32273c4be88970a1604f4052874f1dce05949a84863820248cc43184f1112224ac4ef489186ee0dec6a2840d137e0e3c77048638566153c29e837506f619cca9c474b822a006401582b3023248cc83a896106f626b445f89a9024621e40808d45027a26bc431874b09e223ac1a391e90c4626e21dec3bd13b2224408288ce91230acc0158019023221f4444c9b303ee184c29e85450b4a21fe2ce8ee890fb008400c8066877b0ef40fb896110fa224417893bf03924bc44a3487d877a0a1c48f43bd83ee184c010853d0a8a00641de841b2306169493c806510fa21fc2ce95431e360c8c0f9888890fb07dc38c907512c24efc0e4881b0e7621f406380ab116521f60e4920725c5212e0fb8719121a21f42fb80ab03924a721dec1f70e3225841788287121a16742fb8621108e2074a3081c7115d0dae0f98f0e83ef0dac0fb8f85077a0a3444843bd85e200842a2820512c20dd400c8377051a2224032887f077a489c0f986a11e2a3c6c1d68f1286d7008400c8067136a14f42a285a503ee228c1438325266d07de05f80211f0a15141028961003201941de81f712f2261c913869f0d420c944ac92512a5d07de00c8021017e01947c28545040a41d40fb836b1e1e07cc178894686d7258400c8021017e01941de8545040a153c015869f05e2251c19281f3055a257c78f8eef058a3c320fbc9610032008405f8065077a3e142a2820506ea0ddc93a869f0d423e0c1b581f71efe3c541058efa86d725841de86a106ea3dcc789820b1df107de0108f850a8a08141bd83ad1e363e340ec81f708960dac7cf863313b50dae1bd8f8d089618ec1bc8f870aca00ac1b585a910461f04425919f22be19846ee8ee91d9a0acc9f28f9aa4eb006401080bf00ca151483a853d06ea0ddc7a28f47075a45ac7a84f8586463e12928c37506ee48c6acd82d71f0526d683a80210a7a0dd42a2801906ee26d403385a5243f487c7a25227a0ea0dd41bb8f451e8e0eb431a8f50a43f3d1c1d68f5093d3547c7a9467b8cf627a2908c40b083544c626f9210a0eb41d41788315004214f42a2801924f242462d2908b80ce550a83ac2f124f2006418a828d004201947f4504dab3e12943554f8585e23e1281ac1a906d13fa631a95429f7754aca334fa7a5aa21527c5c7090dd523ae0a58147135e23ac9b384a49f0b0da40d492791efb1a0c1884f7b8e2e14724fbc3e90dd524064b089009257136477341158056006408a892a8f330d943cc49f38e0e1baa4f7c3150a6912c629183f488cf141c1bb837b244e119c25849ed9f763e9a4f4c41f259925362fa85f7129a460c4a149e583924bc24f0cf711efa0eb47cd49cb8bee522a4e3c5f70bea22cc8c188c0938710344604879837e071443c49bd83924c024d2c40f051d26860e4926281831cd40604951815a02ac4a8497b869e49d24a6c37706f625ec9d689bc91330ddc1bd889891270ddc1bd81230242224a4a1c37706f6250c9d6894c932744bc19d498f92c223da4c5c0a103191b5e36b881693070bc445947eb862e1faa4b6c6bb0dd5077632281dc92c3258424594cd12d90296052953c92e7085c12d49519386460c4a8496192c2124424b89a892db273c2a7853d0a961514463849d135925960e294b692c3231424788be92971a0c353493b83661c4a49bc24b20ed245601d8569122924ce0689386922b)) (q (ReplayFast.packedGroup 6 0xb76144920d001e21d4191887d05ba22d44b5896512ad0b760f18029002e0b7243ec1e303c2220c1a483551116242443b41e993e207a443e888590ea259a43ec1e303c20d241aa899d121223fa0f4c01f03be005c0f48765803e005c3b2800f003e005c0f9820913020184378c3231e85003e00782830de121d6ac4887490f3077c0f0954890eb078c19295d705cd21be4378875122e0d444734875868a0d1c46c486f921e256c1a588de90cf219c487895b069a25ba433c86706920d4c48b486792720d144d1475383be54ba14cc01f03be005c14c46f1801e1d4c3788865850a106a431c5950c41208619682f505ee480a3f6c4df124d1ec63f689e70f6223fa3f6c7ed11f2134447847ed89aa137c4e847b189b2275a378c417001e09fc00f80170de246ac27e800f082a1d4c2a881e30a7e15340ef854703c21fb4484885b0b4a122c3d889a7123622f44c680ad2a86071499c83150e7254bc3a683450282257409095e512ed1ec627e885b0916105429f85470b4a078c0f08909003e005c8d587ed039e1d4ca7381df10c6483418a88210f622642410c1e303c224240f181df03c220843d888ba904302b40e291cf0e721cd43a687e923ea04fc4ea80fb031a06241f388212b36008448982492581218e0ef89c5126a23444cf9543038a0c548e7952f0e720d143a6896b23ea57944c247ed911e22840f1853f03be151c0f089090b4a222c3d8c59d1e7e3cbc194952e8de3003c20a853f03be151c13f878d0b4a1bc443d88770fda54bc1a5888a8de3003c13f878d082a14fc2a385a510ca005c01280a30ea6078c0ef81e10de2248449a88d9015a1ec42ce81c11e7e3cbc78292c12a5e0af442246f18a7e151c2d2878d03be078443189030f621674aa486f11e09219600b80250146154429f854d0a8e223c474891b10c702243d8484b83c23eea410c1e303be07840d781b125e91fb60f181e106760cf40d887091c6d1ec60ef8799aa8e3ae216ec2dd023241923c6c01f002e01823a9c0bb0c1e38da378c1df03c208f4853820b219d1b7e05085e71d590c668869079058a438a175c6b90dd50b762a8853f0ce50a5e0f181e1121108762f7825a801f003c48582970512254c10e82dd0e3207544a7429783ce25043c682eb0dbe25140f190e505260c6449e421d843a237414b88b103ce250409082dd03aa253c945894885bb003c48582870f1a007c0ef801706d21a7414cc0612a5d0876007890b0fda079c4a0878d05d61b7c4a2855103c614fc364821d127a0a4c33990e4843b1bc410e829783ce250418d88b0843b08743cc81e712821e3417586df128a0b744a4421d801e242c3c6801f002e0a1c0308f42801f22c40f389410f1a1b7c4a2886f0636003c3c683250ea624f210dc28d0ec907a60308f10801f078c0ef81e120ce4374862800f2159079e19181e303be0c32007c21d04360a6414b81e903ce003a3c6c7b10f1a0c8c4a0478d8dbe2514410893d068a242c00f8017050e01843d882eb03c6077c1498f410f1a3c3434e820b1e7d208619287b08fdb25543d9c1cd22791ec60f187b1127a0b9c29a95d68f631b7c4a283470a6a2372175c1e30cb20bac86f82e912790bae1758799864a24f209cc1c502710bae17586df128a0d1416b82c112160a1c3c6c1e3003e005c0308ef28ea7079436f894503c60c8c3cc42eb8ea624f417588dd0dbe25140f1878d050e242caf481e50f332504149905a8f1b1d4c49e81e3003e005c3c682c500c23cda3c6c01f002e1d960308ef68ea70bac378d58911b90bae32c8319127a0bac08088b085d7252400b81610052196418c811b127a1b7c4a2814703c614fc45882eb037e05dc22e91731d1d0bae3a987ad0eae1e9449e86df128a051c0b08029002e22c408982eb062a0c8c4a0812105262b6417f431983c60c9417442eb83c6077c18682eb128224f418c829302023ffa36fc1e303c21b7c19d81a72bdd1b7e0f181e1121223742a8853f127a49b419d8955034e06c40d983550dbe1bc4339874b83c6402483f46f1802e464236fc8dd127a0d540f18029002e22c408981010dbb49747f2402782ba009a361c1c7093614822a9c3232621153e36f86f10db9152e18f85348a8b0064839453d837e3a7427087b326f2207409b8f7a89e31c1c897833e87ff0e3c3f487fd07fe1c0499d44af81f64ee2255c475152511b619f833b08cf17046ba43bd8d221c4a1bdd41101a2468c028804f23310de66508b5309b6326a1bbc45f089a43ea1bac70d0d450d0e33f859285e332346348c9319164d8c62541f7a4ee219c44688da832706acab54173a2ae0cfa08ac0190d7e1b0c2d1406788ae110488b406388a6114421e911a8057136427184df19a9009e0f181e10d8a0d0a010cf57075a3d8a00cc067022a0064192920d119e1e34031401980320084032853d0a8a07dc30985a5022a258447b802712d2257c2ce85230055019e1789279050e14f42a281f70c2616940338027004200644888325211504560338027022a24440b28067022a247c178884a822b07dc30980210a7a151400c828705e216940329279022a0c94aa1411585e20a1c01381f712c2257c442893f014b1674989406783ee184c010853d0a8a006417892792122045403381f70e32009c83a8961064a0c8ca38895880cf02944d9850f004e) (ReplayFast.packedGroup 6 0x86c695888b10ee0a2e1a388751105086e0f48027099e086c9e3425f8de207a210fc28903d106960f481e704be069401388e30d5e003c1438289110e261438c92f107864e8c26787af12fd06960f4825f0d5e078c0f0802724da003c0d282870512222ca5b899e834b07a400781e303be0a2c8558293034a17dc1448260834b078c0ef828b21560a4c16e832d0656003c10f81e904be1abc283836507be09a40d28289051906963c98791034a0be438243df83d2009c2f781df001e0b74059904103d208e401386c903c2096c85a85630ba620c441c87cd0ee6501c1f990b107be42ba378c5ef004d1abe0e481c3050e21da146c71904c321d44b5425f83d2079c4c0800f04be098400f81df002e07cc8d08f1084c3003c0ef81f31f79097e01381e10106087210dc6b90f6107a635788671262141c46c81c303c60784013926d122e051c16e800f06ca077c0f4904120b6098412f821b126a1c6441081e71225086e00f8017043507a6433893111b2003c0f486f1051a074449a83690bee1c6418a87ed110a1e4c134819d0aa214fc2a68547124e4a2c4564885903a21f60e1920483d3219c0f181e1004e49b448b82dd001e087c43e81e90de3003c0f386f083d3005c01280a303c6009c364802903be42ac7de85e5216a158c95c82b3058607a243ed5bf001d219e16e800f0432219c0f181e1004e49b4439c1e510ea256a433c6af001e08643b2c1e303c2009c93681df2082003c0f986db83ce25d2357c1e303c2009c93685ae85bb1abc00782dd05120a34498887b01561b6c3c982670dea226236dc289051a21ec00780ab11b2070c7d742dd8d5e078c0f0802724da0b7414386db133a23fc3b2884b868e22123b2c1df03c21d9485342dd83c60784013926d001e077c43a886f214e0b74378c1f312251b6e0f181e1004e49b400782870de2267c44585f70e32482c8f7883d2c0a1b6a378c01f002e018400781df03c23c2c7788f2503e60824791832310ea1b76471834712ad1b6e14381e104b61abc1ec83e70f1a009c36481e303c23cc47788f211e563c94a0682bd28051abe11c81e303c2009c93685af001e077c0f090a703e6078482581e505ba186e43a89568b5f21d443744b383c2556c82b444f804e07842f28fd4852f08e4013800f04ba07841a58fd50bca0a3a145c1f3001d07d622784b28287077c06b952e818b14fc2a3828a80cb16bc8b740058c8a00140fa4027801e078c01481df03c2005c0328287004e031449c81f30286242446c88751096243c1aa810103d3044c7fa414380ca0a1c062800f004e07cc0f181df122e21d4433890f052642aa062c0270a7e1534032828d050e17c400781df03c207cc0a1800f004e01940f981e103be27b4067888c804f003c06285f70a7e1534032828d050e17c40f181df03c20a5c013890903d225fc47189891226136c1ab87150b9642d483e820b0c350a5e062853f0a9a019414682870be2079c4c48913112e172c14b42dd83be0784853904b04120c8c862429783c23f540678f64818b14fc2a68065051a0a1c2f8800f03c227d449a80c503e626140f4899f04320d348258fd50412033c37841e983c6077c0f0833d06761c1ca3440c583c6077c0f080c5133e242448183570287429c820823f2169031600781df03c208641a690a680cb003c0f181df05ba07a40328289018a22944fa81c925e24efc46a8495296e278c9c88988818b1e34032828905ba07a406288a1028627ac013899f03c621d4468896b063a0d2479b86f1052626120a1c1c9001e02ac28381e303be1abc43a88d112d60c740a18f0f061a07cc4c2414392d62344007836503c600a400b869d0646050c4c280fb022604849c182970296267a357c1e303c21d4c43a896b06920d544cf8909120503163c6806505ba07a406286db11361abc3a9887510f91abe26986af001e17dc38b81e30052078400b859510ea21cc43e8883038e186c2e2825b0106028443b81130292040436e93568c37186c9bd46db85ba07a4032878d018a1c5c0f0802711161ac445488ab115e096c2e283ef09ee21dc44a81c3069e051c36d934308b23d5a457c0c5004e222c358871710ea21cc43e8883038e028443b8895028e57fa455c87510fa3d82454c4cf09c221dc431c0a11145031600785f70e2e077c05581c925e24a3c9be93c5099e22a404192fb018a171439e9139108e218a454c00f015617dc0f0825b0b8a187c423873d2672232c45488a3839a4cb2032c00f04ba0194147489f83c23c9477b8753047e18c47b2489793120d344ba488d83be0784777823b1e15212e2a8853f0a9a151c456406585ba07a44468717002e007c03280251132225c05186331095226600785510a7e15342a3887b123602ac0e480c70e76206c9eb88ac912f078c0f08909002e007c0328897131a222c00781c922ba459438b93d71175225e00781e1069a0864792488d802e007c032800f05ba07a40f181e1114a24e40e4915d0e6a47bc446890913460864982840f1391223649c88a5004a078400b888c85bb003c12e82dd1111223605188fb120d0b7616e828913ea003c0f181df0f1a224c3a989b70b3a3c6c7828f3f03e60af44c495e512dd0b7629f854705ba2234144878d0b4a1d4a449c53f0a8e1692448c635051d0b7616e888d801e0974444c415051d))) (q (q (ReplayFast.packedGroup 6 0x335420f8cc6914329ac26e8a76913f133c0d681b303161c2ca4b489b8952111465f48999b4e12a46d5489782464f2a44ace9705b636aa057c0af1b1635741628d62815f02bc70282c31b79224e21c864b0d6a1baa060c1c50181223e307851527e913c638b92e2861f0c7c2789035061d178e81a8d808bb317642f182dc911b176c2f48546911700f49a248878cde199c16e488581d60b8c08c488391c2371243dd42905611bc6378812b090521e60ae86c528520cfc3c6818f259d21de044938a90eb1a0435348738e321882437c0ab0e09025e0e0809690cf47a4ac848538ada19ca425cc1d1842123460d4821a8661a8c27587f98ad617c23f6cfc5153a2a842488bc28fb301746e847b189b6559a3d7c15d0d8a53723d5c15d0d8a132421b833e8f1b02042e182328ecb07c4923858700a51d7613f913c8ea70fb40c642c7a0fe0b1c82d429d8f4a0a7227cc1cd02a639e427c9328817302e4016474b8c96509c9204705839249ba378c4811c4e1a1415646df8d721ba236ec70d0d490306056812307fe030236dc04726151af62c381df0ada464cac985c105b91ace2c385a48d5f1624abb4019803240f2311c01928c516de00c85b68c37006468a43cf80320f3a2d7c0190d79168e00c95d482af00640ab455580324cca2a8c0192a81153600c927e8a8f0064ac5453f8032568a275c0190b4512ee00c8d30896700648b044ad80324762227c01924510f7e00c926887070064429432d803247fa195c01923e10be600c91e685ef00648c642f58032458a016c01900590b7600c855485330d249b842978a662172146d5311de10a2e01a8382818b070c06240a38936028a130c1c32261019e229806684bf071c9eb4251838e477a10fc0330ff1087627e82508437159471941e98ad239420f3c25528b5069633e95828287162425d411b869e1d72062c7172685028e0df94d4812f136ca5a4029837e188a013c35529c1009628587aa803f192c924401783c2003c00b8025043200a400f86350c66433c7ea808301aa105420783e729ce431c86483ad111e26c4b0189a6804b007c00b80290146009c007836503c6077c28086df0bca07a40f393150a12052c04b887b015607240128083018a24842fe93c126461cd408f91ef0f5a0c4c42a91d705ea244a062c40f003d009601380a3003e17948f080250a9a031420783d0818b007c01385e5043d025e20c801f802e00a400781df03c2007c04b821903e6429a04bc01f018a0a1c00b8029001e078c0ef81f321560a4c43a890e803f028caf480c5050e005c014800f03c2244c10c904b03ca186a00bc11b03c60784013926d0286245c04b8029003e005c030889e8287050c08dc11b012f009c0f181e124da00a4143876510e6245a014c097043608740f181e1004e49b448b80a3034a14049e68153125e1acc20b89310e32141c04c9153001e17dc1b28551005214fc012854d0a8e104449094e707a2246c059821f0b8a187c99088470cea1f64956936d1259087e05180270a0214fc00b917307e9087610e800f0432069405181e101323ea425983d707ca3f1c10f824701ae1c9a10fc0a3004e14049e6815302c21b242a881e300520784823904f20aa13ac21c9050843b003c10d85f7034a028c0f181e1004e49b41b281df0132105c28093cd1f5227b44ce81530822141c38c899b1322263430f80b3108e20f43ec91ef25e64ab49828999047609049c88fab1f6a25d425682f72641086e0d280d5012e069429f854701ae106449a85a510f1025e05181a5012e009c0f0821c83d3009c05186df0bca478449741e781461b7c20a8930834b03140518289034a007c00b88752bd201840f38913068a255a0f3c00f03c6077c0f981e7121e0a4c78641e7801e08640f441a5818a028c0f181e1004e49b4007801f03be005c14488752bd2245c030895b12ea07940f98eee82871b7c051411b801e078c0f0802724da222c055899f03ce25d475187930e7a4ce445d40c5801e028c12e8027039a57d2051c0c50146050c10f81a503c6483410d811b11be1a7483240c58146078c0f0802724da0a1c2d740a38286028c062825f01470694007825d082e028a0a1c26102860a2a051c28f043e009400b88d90146113a145c29904c3078c013821f034a098408d88df20ca483427d869f10b509860d284170437087c0f181e1004e49b447381a5001e077caf2878d0436238a10fc1e303c2009c936821f04c2222c146878d05161d4a08dc029002e046a146c261043e21d4441828d03c600a400b88950236041c8008fe5058a0adc3a5869d2a150a36130821f03c60784013926d0516222a130c287034a105c10f81e303c2009c9368025002e21ec44580a3052d087e05f821f04c2003c12e828f0f1a18d43a94261817e087c12fc28911260a6210fc00f0156009c0d281e303c249b4906831510ea21bc144821f068e25ac0f386dd1d461e3c3d2800f03e602fc00f801700c222d40f483290539087e01381e303c249b443a86db004e078c0f0926d12b6003c01481df002e07cc4ca811b020e3f7c15e8ff2843707cc0f483291e1907a600781df03c207cc78541a583c60784013926d034a07a44ce884b11fd07a60f4821f034a078c0f0802724da267c481834704c107a60f48287034a078c0f0802724da003c12f825b0106) (ReplayFast.packedGroup 6 0x4e7a256c04109591d0e02093a48e2701049a3470f8082483a385c04123311b9e02088588c77010492345d5808247ea196c0410659145602091928a2701048ea450f8082175217bc04105ed110e020919087e301048c343ef808246221ddc0410e2506ee02081ba8373010432792d6836f151c35341ad808205ec8c8414b80821f641d240b188360e84057c4a32b89010694f8040811b126c61c40538a8614ec2d2404187762be402083150e1e1a9c673803b008208247488af91a22023402992831a1a10fc9db87c10f961fc43a38d191b2633c467182e308850236046848b0e85023602083150e1e02c4354404199ce052c02081b9011a06dc66f8053035a1d8c3e5877307e6091c67e408d836e337c0578cf70d4202320d6c463089a34849418d0c815f344467b80af1a421a7437340af8e1e19640578ce308b61a8c28a80b1914a06b2057cce70ace1964029947b1a1a18ec220866110a21dcc1f78d01015e02c21f7cce700a6052c02083f107de337c8e08d1c8163339c680803b016102be1be83ab015d110e029850f0a2630cc6178495088517e664a85b1891a126c56f45158a1e144c288cc8f1916125456e444380a6143c2898abf07bb2b142468ac08777052c02081b987c634020dbc14b07d601020d6c3dd112a02bc73140b180a634048e98d20815f02bc05883dd1a0902be1d8851080a706dc2d880530162082c0d681b703720eec6ca864d056616c42fc80af00a6052c0209435114a36ac34f8daf0886144c28a94751b56368c6dd8d9f075614142b0803911e916c60db869d035906e60db81ad07760acc0a5804119fa339c67882d519c603ac9f28cdf0d3a02320dbc3bb056606dc6de8e051c7a0b546c580eb1cba34820dbc1b7077637bc6cd82db1ad203ac1598e5d19fa06de1dd82b30296010416b82d91b2a357407581b7011a4f9469441b7836e0b5c4528d9f08960b646ae83bb1b2a06b42d887650f821c743858d8f28d600440dc47658aca0eec6ca82b30296010428a8ce7007e4b243f28da303060eac6948035070d1c2e16b82d90b6206dc4528d5d0372122c008803f1132368c9a085048b6306b43508dae83730b5c16c8d5d077636540758e66836f02bc6d58e9705ae38ba057c41d250651ec05741ad913e06b470f8e0705ae365a0d9c023046906b644f83bb1bda06dc38781ad00a607c418891550b6106b62d8856d113e0eec6f6864d03c60acc0a580410e1606e40db850f0a2606b40d9870f22aa03ac0708e1906224f941a08e1d1b2e19cc3b28d3504961a6c00c8e1504561fb21ddc89f05660eec16082bf057a36f46cb869d0bf3052c02089cd011a3ac469443bb852217e414883ba914b052c1f18040877722941dd8d9a914b0acc4528d69029601040468eb11a71229644f869d1c0d227e18a94a08a631f343f88530913708fca1745b1913616c46b282c91ad1226e6cb8d5d0596366a44cc5130a2a16141d44895912a34421ddc3bb1c7a0af4702489587563402002c32900091e76a5283d08a9709ac129828e8a23355428985151c8251d4680450588d64732057c5110a2602bca3f88951af10f7628985152bd50bce331853322f10a565108a1b09a628720b9c55b00720e220a5c17311360f742a5866d0a0a199402980b12506052c26785110416528c17985f90f3a0a5444c8b608dcf014c37380b0913705cc34e94a08df30044ae146e783e2395467343dd8e16152c26786ed02e64a0c1ee889b02e64a0c1ee81ad08a23a2c1f0c69f06d10f761f28449088a0f742a585ef029614447118e450952367c1f083ed1a790f86123817116350f762a585ef02e6052c38581b3291a0f841ee83411bc6388c6b68d3d01c209040b88b111be505ce38584cf0a9605cc373454b82961be42a5949e8df3143c288802b0df2134426b8b728df31444287802b16de13745b541738df222a444f947b114a11840b948a59b16117c45248a9888e1114452c3e51cb1227e74b845d11370f9472446f98296133c385854b0dd6527a2a5c14b0a1e14442a5946f16c5152e28785111c0514160a5850f0a2230cc61884d516650a9605685f50b9647e20b9cd8b088e11746bc8d7d1ad9052e26781ad036614440c580a1113e0a940a581731782134c5dd417389ba13445e5414b8366133c0d6818b0312027444f82a50a96052c26e84d12b121c2c0d9851118820d142828c7e829706cc26781ad0316062404e889f054a33342a593cd0e1605cc2698a71029630dc1a28c790a0b45fc19f414b8a2a32b405681c90a6a06cc57b812323e606b40c480fb0e16141418a8d61112e0cfc37c8c7902964d420b9c70b036614446618353069a30c40b98c728a9751ec2888e2f07ce0f641f68e231c5638ec22284a9295a330ca1b86cf1bde221471e42a58366133c0d6818b0142143c28888a90a960a941f383d91c46226c715454b8a1e144c2888bc3178e107c5de42a5913e22a445284cf035a06cc0c4870b0a1e0d4c1a682a50952135c4558c75291a4e72152c70b0a1e06cc2888c3d18fa05ce2a58535054a05ca454c89f099e06b40d9818928f6062c050850f1c5e22a41ec83ed19ae1b545e782491b5522a62878511178e33541a986d3187a22a474b48ab8a1e06cc26781ad031602845de81891c561b4c1a98e87186622a61728534914b143c289851119a2)) (q (ReplayFast.packedGroup 6 0x17ac4914d3d807634f26b2d3751b6e117c8a24d638a8e1ed26b0c1ab081535761999413056112ce34184b29aab150429c85a4999f333cab08b04999f12446674d4d89be13745ab4d3d806600dc7d24d3982a232523a2c16b0e8934d6222913692bf251496d8fed12be3fc2544cb6316be12545444d318a7617c2694d12908c2448a08dc4e30235263e0d48184912f145c4c745fd892a225a1d9c5fd0765348635a95fa928f116c4a348d3893e234a44dc563113521ee326887a9357070c8e248e58c9a26aa0adc15b11c9178e19185e29a3b00ec9db45d9802e17624f3c65513cd34562c783ba914b06fc9a6437186aa57fa0aac0d72ab103e60aa80f883b70dc40ed45b38b662292259d4db0965344616a82d7201d08ae0aa822a932b11444ca49459a22251480e4d11a23a4484230901a932b115c4ca4d0d828e4dfa682c2d7058241822d8c4990b612576224895d223534062a0801b23c933f632784848457005c115834099ef127c7a64cf1951e2c1c56291dd15e5339e6e0901320ee0b0c8704ce3951e125c5b442a7951e2d4c24e8b62845708ac153833e99bf0bd42424cd7893e12641084ccd8aa21ba264ac07d046d256e92f895b24e62342646c2f1183531fe3a188ba8daf1c5c36b83c292af255c1dd40c5869e031263ed59b12820b544904c798a8e261c639c6e1077531a64ac82b0983b3d0c3688f5492ff054c4bf4bcbabf22e2a5e1d10325a62a8424e8bac972b1ae41dd4b75972a04f2087c10f022200b24bfc93b02a225fa5b7c12302822db61ff874896c3145c2524b519dee4b6c7ab4b119dee08247884af99e863d8c57bc20f1ded27d64fa90672082083483d49f593ea083c10490b295e319341ef4ad99e26082477c4a9d84123c5a510c63b0401286e315869711e127d6856820b21e527c611e8f2493db3ed4120905493d7091c11d8fc893d35524a9749e7866e03cc15849e39f9a419c11e90c493bf43347e9823d20f1276e49881ba93b313845a6482da94e324a2cfc55b105a167a4ebcaf115e6134c57b49d3802e006437448e393923c1a1bcc37911c653ec5ab49d189a22dba4e4c9c91e61273e4e78ef104863bda4e7c23f04923c924e6cfd51f6e0904123905691d73ecc4758fd0939308ec7b249c79eea3e8c2258f8e938b549c86b49c38b8208c24dfc5c1077523a688488e9213126f675f8ef504963d4a4c1c3331305244e0208913037526e635195c50e0e22a24d7c9af037526deace9390936b54bcaaa82491367093475c49b1ab3624ac125896e935f0ce449d49ad846208bc2a094ae935322ac32882ec934f071450e49a3803a101c05e499f88c23dc24cec07d0469266e2b58984933352e45408107154d15a62b28569284242924cac9452071264624e8c32931f2dd427084d316d9263638686a693131614acc49598776144c4ac49878a8e1a8a4c2c5b50be1260e0dd80ef11f1260636293aa92ff16d43634931803624c24bec64f247525e68f58a9115e925de02083a692eb195c0ff493f927e0eea4b7cec51d8525ae2a1923a92d31a0c190951292cf0fa442d49638c7608124b0c30b07751bc60c786f092bf117c231909e92bb117c468495b91a2118c92f49598d7e0b724abca9b0d120b724aacd711d1e0ec4473d00511ce531c84d49538a9208d24a8d59f0949228645084d109a629c236ec0190db9253e77581371f2d253632789498e8648ea4a3c46308c244724a2c45908b6115489249438d5e0e924a0cee91dbe0eb4770493f8d161a1c16e45bf8b7e0eea49ed10f04bd24e6819911e926b1a4c1dd4931804604ca497c65122ad24b634c83ba92573e7c7ba83ad1f01249e7938f29075a3cba491c5470d4924860108f58923f5574383951288db01dc236822e92371c1c3524917a1ea0b6c80542a7854e0b7248aca1706ae298a489c47d07450b4e169907e840f18ec10349118d521aac2b88546921f03ac01640d381a6032c0dd490d921a243c4ff810713f1243e0818105142924365028a4302022862094ceb3055604a47be490b85ea1222483c5af09891d1601887450e6249aa481c0ef02652406019945491ff0b6c88548f98ca20ab2261c4c311f123ee31594e891f316fc1e844c1898224ea265c5af099523de19c823691eb1ae40af48f1822a0eea475c24911d3091c7ec48e7a00a0b6c16190ea91cb0f3426348e389c2134c5a848e1a852541a469c1c7272d0b1e46982c71fc90c3e0cb80a2853f0a7c18748df8ad6549246ec3bb0082425a46dc4fb0a51195e02d8057037503de07b8657288d235e011811891ab05ec0dd48d191a22354816845d203123562228447204523468149038919f01f40dd48cd8d063fba465c6b1069e57c2463c0ad0bea4a72462c1cd25090e0e2b583832ac9191e2b894331cea191c32486270be11f667808ef5026e3b4a020c0410fb1230e02093449117010444546bd80821af2357c0410d5d189e020862686f701041bd4545808215121dec041077923060209596917f0104a5e45b5808216d245ec0412bb922ee0209308916f01047e548b580824c6a459c041118522c602095ec886b010421a48af80823532456c04129e9193e020864e91570104ac948a9808255e2452c0412a41227e02095a09133010470948958082486242cc04123911d9602094528ca3010432847638082) (q (ReplayFast.packedGroup 6 0x5c4e4489d9516281c57e8ea715fd214e429889d15f23d4c1248ef4939335546b187f8932316f42e085149303010caa2494fa9a245dc07480e701a64d2a475c0d50a9522761f689d084830904824489581de0ac2429c6bd1b45212e2e58cce907f1ed433688b88fb33e7c1078f068a9f04dc41f87d8854f1a0435442798a9e09e40358af906ae5624153483f841e3ba22a7c06b04f21aac3368dc884f301ac2ca885304f22c145838af32b12172c30e883f10762a3c425835709c6116c2a7484b8b961874423873d0eb62a3c271919d2a9e282a35ec8531aaa1fe213cc85300d635546e487f91096172c35e889504f11af64298dc91096172c6aa87f90d7a225634089910d4d212e64f849d19891af644a8f5284f30c6c44a894f2b1245dc4258f071e3a272413c86bc909723b44c6889f1095225666785cb198e1244668448f891e2bca429c06b0f6a19fc2d2856b2885212e62c849118bd1ec62e587150f611ee6142927087df032c1f7467d84fa0a3a2ecc0770b4309bca784499a0a6090c83b446b953a3c0218bc44f051d04a6aa7828e822b136c53a406b80d604545e58a9517162e0467b8e33063623b44c6889f16fd045608a806b1e9a38cc4a585d8822b2f0c035c1150d5601ac2358129062e18d47808a9d0b0e35542d2856b1f2e092c11f8ec90a3e3cb218bc98d11da126424f831b113e3032094c115131a23b42358e130776227c71d411580d611ac08a87b91c650456035846b1c66553c42580170ada1a3c71785a1112a18a4196864910a501ae235811527ce1a0c03586a6822b385418b831d159501ae32c867d08d601ac2678e2b0252005c55e8e1518422bc40e386ad0dc604546128c11069a4daa33ec46b113a23b44c686a7113e1a0433e8e14913b2c0c094c46b00d6553c00b8659099e0c5c18e8acb15c2280409481c915e21ab43718ae506a61c5c9b4446b9e9a3904235484b83ca23aa235c46b113a21d4425446b9c92550c24189810fb211aa241c535022d0c368cd915b0902120c2c793ae80d739141868f4d00d639444c0c1e5160511ae55e922521fe1aa4455889f1afa18ec3408acb0402456c00e8adf04d641a4a80846b20b241ac149843b13022b5a728c30d1de9392631a89910b8a368a035c06b1c8b0c345e18f4c9c7b0eac7a3406b861a01ac71e90ff244a227c7a68ef52a76456c7a883af1e8d126624c8ac49c7b38f4720c89d11d538f6347856d20da23ec28a90f121fa18c46d54e37aa8648949f3828514410c36035830d1c6738ac780820f0c6a3e52186ce331c6e0c345e5831d153138de9f38e3d1c290c36719806b002e2c0c18b831d159604a471b8af0825315b4a7480530b4a264457185150b0e172c1868ae50d7604a2719c7b91c662f0a3dcce3d27ce1aa434087b89c7b4f9c3548e3b8d0219f2719ce3311d538de324855110a5225634788949c6701acaa781e50c6a38be2b694e91aaa16944c885850b8a4d0420d83e707a63eec8c294bb0815387eaa192251c3d38ae7808a9d041e3e54711c56d0d6526462b6868f29d216941dd85871b563c72475c49913222b1224cc49911d5387e9f3828314412bc62b6851515e204b270ec5cb0c3938666d981ff24e208040979598981716747a84b0398422af424d8c1a959f3d3c3678f52952f15bca9247b98f722c0c56047b9892e0c6c605467d863a0c5c5658acf09262b422ecc31d062e2a5a035c8ed0d561bac03587b90bb235543fc8da28bb31aac2d086a70cfa17646d1cef51e8609247a94cf181e60d02035c8ed131a33c444f806b152a0c6c5bf406b91da2634aa786eb06d206ac0d386a70cfa1aac29a8da30c6a01aa70acc0706362af2035c89f1aaa0a3c3fc88e91b0a35f413e871f257a01aa6d1c6ab0c6a33c4aa788ed0dd61a9c340884b1b4e0da40de86ab1132355414785a51b461fe42b78e1501064c942e58dc89c2b27341fa826b08362c4478e840104924d02678c8ed0dd6263486f8e130a6a1a9c44f86510d020ab40758d6d063a16c46784e13a98a41dc166909a922f245c8334e0581de0aba701d1b120d9378e264818f2bc536de7648f5f04823cb24e8cef51e86091c75f47b99dea3d0c7a68f5505ae2f2a3a2c7450f720d623c8c02b09ba2742131c0ab03e6098c3c8874e93af36dc4eb4995932a25126dbc495196d34c62a48d30957f36dc1d349379bc63812475c49f157d23a6474893711d5378e7fc8de31c05381e38b8d089c0b3fdca964e039f7e3fe26f9c12118ad230e01f818102fa230a6f7cb1d028e2e826f6cb6909222a3a49bc24d126d27367d489cc9bc73f7481d4d8f8936363a6eecddd05ae0af48734ddda1120b0482e42c7a0ca0b1a6e8ccc723e632f26dec7190e2a331a69ecd3d03dd36ee01a92aa9b6f484c3574cb7997a134c65b498f835e263a4aec2d507e5256e1f8811891a3256c468846112b936be34186a29b5715c42da86e10be1333e667903e9b4f29244ff84951489368e6218ac7092a30ea6cdcd9b0421367e24d94709b3730cc60494871869365e2608c7e9b2b5404077c0f301de06ea6b2c5370a86362c3394d29a6ea35946944add95ba306c0808b4c8b7f539445545bb8b7616fa6c9c101027d363e09f81c72511362e37193ba9afb227c4b14d79802e0cb2046c491011935c62e085bd126935b618e82109ad3) (ReplayFast.packedGroup 6 0x395684090889b4f427c84790829b370b7c08b4d979f223db42238f769a6b30dc2698c309a0b30cc59984e10bde30da031c0631a0a11747334d0580c634d489049bb89a213746204893a16e224a19ed4292a0e0cf2033c9bb00ce449421f913a93af275c26f84dd0bde2cf24ebcb3909c617bc622433d867a0cec329942692ff440480a495f82a6131a450cb7309ae2daa43dc3d724210c6635d88c08627454c18c831283bb0c940ee482b85be238446845a3a4e208044ba95630b1e06bc0d88d97091107b6a978f191d2e07b2221c11711a11086221950686330634916842083bb177c2f685ef04fe0a1c1b3929f04aa096411c81dd063111ae97893be8633005c2e283150646261c2ca83190b461654415818d0316054c8a9887b286211ac0318da688d711ac4dd487b80a6494a235c46b00a621ec7b7482b822e257c75b8a8316462ce41288b3a8b4730246198bd7186a46045214319802e261c2e285a31dd63a3c1638319022e018c0c58153229e189463f45a3802e261c2ca882b002e261c74782c70632045c916818b02a6454c0a6811900222284abf90970b4522866e889d71ca920ae7868ec9031a3c2c75b8b6514321e9c5b141dd8bbe17bc13f828706ce4a7c12a825904720772221d429237907b63698f0883bb122c2e2831506461a6435083d703da366c77586bf03ba08044ba81ff2ac6150c0d880111b2e25fc22188d083bb3c64a97882b022e062c0a9914f029a046401781dd24a631fc31b9553183e566c7c189270ace1efc36993f283bb54bc78c8f911e723c9c7b681dd1ed520aea97818d1a52305c2ce8e97105507b60f68eeb058e045c0c5814d023200440ff8ec48633341418c41ed8916084478a80fb022e48b40c5815326de053408c801103fe07b478c88a1027e07143a7873b1086031ca6580ab17f93c561638f0d1e223c2c78c4f11840225d44f3863a9e1b50a49bb4f0b831a3adc3f746bf92120cf419d81170d7e509c4684eeb91c22344764c117245a4dba762cf192a5e3aec78482c108ba417275dc2bd05ae3d02758c45d088a424a0f6d52f03da3ab678482c11de507b616b90c103d607b47e083810f961ccc7dc8ced2152082c86d4e97a5b642e47e08fd71f62087c36981710ede3a463db835e8e8b05ac3a24d059a0a427c15e90ec9d1f3a3c74882c120bd3a4687582bd21353a3e88590e1058a41da745c7070e1a255a743c28700d139be425915b2309399e223911491c323849f74e638d5e0b7260bcb3b188e0d3c60b4e5986ea23e41634e5598b232e463a9363197d369e6678da7011a1e9c5624e5181020cd411b4af395e6173a47ac2010c761aec10081ff12ea18ec00d801d11e939261a5835718dd391699f867a9c832d8c0448a6c8367170419a81b3116538f67f9820d200d21de0e488769c774fbc36295069c6701040dd814b016a00b22e8d3490ba1233e03d88ce9c5f005496c4e2b915a4d2a70fc0eb115d3856340941a9c273b2476683b11d8529ae50c8a6b09b629c22fcc5f91e99380e0a992129beb24ac493823f2b3536de42c86dd802e17fc30086dc9ac704842784d0183120fac0c24cfd873a129267bc1c924c6097a4c8c335132132de589834f1739238e4e788e298bf1e341fa48f1802e23c44574bcb8b56281a581cee508c63e624dfc9bf0e3d2bfe2d592be95e746cc1c248a1914229b2578c1c114152b5e0e481c313f12a7601d8ef48b47262416e85a319f9281e2b191c703dd27467aa82db1db5272632784328577272416882bb1de527267a082b71e1117e671e8f448a2317e428849c599c62d4a0e9c3e303a51af600e86bc93671b445e049978aea01124c8c5c10d8d1636ace858c930303bc156406ba41a01aa44ec92b04922482438c58512ed11ae84d9095088e423209bc60f230a02ecab9406b88d6214c235863500d615bc2d28587054d01ae235954f0c6a014c09b801700d60acc147841b1ede183c438918507aa0f247c98f0110f756947378f8924a63b92438cd550566161444386a71f323c0434087c3074e112c00e897d1f1120fe6cb81ba88d72f0c09bc83f026e01ac23588710d56563c336839107da36da438c06b107e11ac2b589c88b1b4c441d08df50b1a0c42235c13711d2035441f81371c0611ac24c484b8c1e212a235c54b08d5214e4388f4c907f18cc41f806b04f204dc24cc499138a092411f90ca8933126484c484b817609f241fc1370c6a55622a7c40f07410a9e2358f4c84f309ac3de829f046234041174137826e38dc31a8137826e4f9c09b8853054e153caa1883f00d6199c33682790f7a456c4258681061a55fca3c80f110f60b9a425d5891c3e2272153c13727ce01ac09b883f2a861ef457c82e304f24894336833d1b860d5c1a682a70b6256245a2483f826e1aaa3dec26b0f791af600d815f0cad04de35e827900d626cc00b883f130215b43478667026e3c74094844f0a2a274403b8991110e08d42c28dc3066a578ca3c884a826f01ac4c086670ada1af441f80171366161c16e8991025209cc28a85af2b12214c13c806b129e140c1739507061a04dc54689971ec1260603589b32b122604177489d8422123444e4137892a126c09b8cb71dcd26ce42986bd13652746aa7836921b20a3a4d9c9cd140e3c7458889d11365281e135812893a308241258eba9393)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1004c4d89f617a42f549f1839e4e82393c7271e52091c4f84adf837e0a92033c63300cd2b2e8ad8975035e55fa4a4c1b328bd0c4e4f98312916b17041194319a9ae0c643744763931e22d44c7876286670c1419981ba8f3b2e0454a8b87092e1e7223cc4791291264632889910775049e6268adf024e2b2a7d8c07d1ae208d27d7c41307450d0648293310caa152411983409f5726d49ca95489f531abc1d34fa587623c12220c4411ed924ee1078f728bbb1b942ee48f780fa24ec2e088f69f47428c8d64f9d9f3a137c26e8b208ad315a48fb4f9d979e138c58e4f97a9ee53a27c8c96d25d53e3e87c8377201939261268ef69c0b0c9c070496187c61bba266c6c509920f54266495384e62582199c07d0666254c7024cb79d161222077c0ef1f1d174e2af85d32366467a56bcad707212d0e65b8e4916ae0d345a14cb7996e2ec27c7c98129ca23e27c6d59b124e08f44b74f6b952609f442594f880ff03d403f4d258e0e36aa3cecb83170e2dfc6928b76897f566c4b78247124101fe03f84bf0f3919762ac865c800b435488390e9227e425489985ab00091b06264922b046a1b0426249b5939a1ef44da4d5d837603bc6ae4af1a7623daa365c6150d95230e0df8af08877230c94641b98372526c21d4f85a3a20c1caf145218e2e14823bcc1c5042a1de40a04f81aaaa0a34121952e9ef32c745e7834f17411bc671386f09d1f156c1c048ff9d1e455c47f4f718b6a398a49bc937170922c603980bc8d171a2c4584b2f9e321e64a978b4f02e22cbc586834d1679394622490f69963141c285850d196135a600c8547116134568a98484992b0804ab192131a29276e11b8c9500f6276a688c119261634422f3c5e7138934d694f954293773d3c7cd820f1e052446318891089af34d44dd8c4509ae30f22eec5dd1ad10a9638a82a4800b08ec0024995891626526aec07d1ab912ce19084b28183125c0604b6f8e32212213bc05704ed243e2e18e5084f716f413d44c380fe130a0f1c1e3121d24f624b8b6e9143070494d47ef893e24f20d6c1a70359001615e80048b6f15c42db461b802e186a3c8c7ef0f22228269acd3518653dae5e78bc709b62c720d9c5a103653cee863823d1f9d27b695b86b926c238e2265c4cb0a76490a4efc4e117791a1e34389ed13bd3cc67c594de9e570fa40c64f29aa963bda2d1c27f0b453c9e1a8835517811ec63d88c309e432e145998357186d3c6e717914a99e30ab467882aa9e2b06240a68153087534460738488884303ac99884210551278e27e818c8093027c024424193c6091c1204ad78b72056497549eba30a0a3a0d9c1b30775245e0e38ad681e70ab415580f3245d09ee13d94ba8d0f27ac4ef42d38a861a1ca7142cd922e3c4c16682d31fc90b3616682cb1fe1245e48b8d1120de0b647f14761806a1d82789c2cf05920b4480b4f0d9b2e3e72763cf551e8a112c7a54ec39d863b1c2258ed084570ab411582aa920b03bc15448ff91fe2414a648fea969f2afca9749c587ca019a47fd01311fe41da17bc2f7138a2d3c24a8a868503456c8c282808997520c0a984ca84ef09dc0ff41e9a88e150ca2641dd83ba07a48448559210920fe23c8477107d3c2e91889208d7b1af48f24eeb875a3cea764cf791f0e0eb47b54eb19d620632762cf9908963e22682c6fd2549275e4eb8d049d7717dc5ec4e67822e0b1c7338c1a9d630464074818a9d5b10dc22182ec9d2f235c37c4e558086452c3f280e90675132e92194830a86132a709c1b1035606126d3c7152af9301e1828307066e24ec0dd4bd597aa301a694d3cf1a52540c5ab4d2986aa0d1c6374ce384163c4a603c2d71f412f5616b8acd84163c7a55fcebb1d5922ce4af9212904f082c76a42f799c6127c2498a8a850349c40ff956300ae102a05cc5f7104d02d605a80b8825b03bc459406780ce15c494f825504b20c942f7951128660fa41eb878b1cea1a7c349828110b639d434f869d002e106c1fb812d109622acaa9880705ee53fc70989272b3645347508ccf1e321674676872b0f9a501c88983ab22590bde2889558825b193432481f104062b348c2812d2ac50a0600b828108220bda535d15b1e31268e46b8116927f2f5455e8c23147e259460348d7830205f40dd482b8026235a033c3e900cd1cb62b393f303dd080e8ad8203127d17ae17c86ea884319549ce433783760cdc70242f188ea27220f6c6b92bf907760f485670aba44a2033c1dd10b61a8412c8421031a07740e7818b01d248b474a8161253e095411c831504fe0c8cac484a30232520c00881ff0bde2afc2f5806705e207b464946bf9b4e3ac472a45eb924225bcacd8f83124e3a84396821e8843077442d86a1105610840ee929f04aa09641b3828704fe3af42f586bf2852045c10883231e223c6475b8a6b16ca2cfc4b28b268d7f1afc15488c1055603bc20494e48d7f0c0ca9786bf16662d141a48b668bd7005c2f5896d0dd61c1c38486b505f222bc6af8e050b26008c4d14c1789460e8a415c42103ba4a7c12c8ebd022e0b1c75b8b328d7f3c640b887988887193c921442184aa110c210831f1055110e0ee885b0d424a7c12a85ef1d7a045c35f88d1058e34a4221897f1cce2484255952e8887305c2ce93ce80cf365c78c406380c6019a210c4210885399e61284e31661) (ReplayFast.packedGroup 6 0x2ec2f483e9064a00bc2b8856b0a7614e429b815b2b020ecca13830c876702ec4668e6f133a0c361b381ba82b7461405d80630766056c360884b061a3daa1d9c0bb07662334261c36713010ece08b83b3058e30dc61a8a430f622cca239c3ff1f6d109631983ff051d104e91d806287ff035c035832507d2035c2b593e70ae24eec0e8802f0a7614e406a80cd050626043758a2124b22cba017c3ff01aa0fa41ff80d700d60634192802e87ff18cc1f483ed0a7614e46c4885b08360f5c8c283ff15260634451925306190ffe0e6885b27420ee6425841a87672e144aa8ba6851b301c4c041d38a7614dc2e641a5831e13249bb419782924a9a0a1c4b918fd04ce20c8068822329fc5898133163e069458e811104a2050a088ca11034a2c740888b210e2e04cc58f825f1036210c39d88190fae127c2ce81972672187491083b71cfa029c3b041358e2e13c409a91fc8267069458e811116421c5c589825f10361cec20c8a11038e0a14099419f90360674958411183a6069458e8b170936044446c8b13032e067c587812124360c6c3a494710f461bcc18081f3050a2c2a0cfc3230d06227c7db88590aa2246c25289690cd64c4446491a8832f2c4c50881a5163a126c0e38b1f0e324efc9cb92f1118e167440a881b071a2c2c58a90bf100a1cec8c286fd26720ee41e481991636134425a4135833a065c0cf813483a72c5c0d28b1d03a2106458f8719093657bc5869063063a4c620d2c1d32bce2c4c1468b0b015607140d28b190246125c98f43418246125cac34317a46a0c6c1b543138246125c0a0428d851a103458a428d850a2c7c146828314210a360d28b19038a02b406387350fd24ab458941a5834a2c4a13ac3231b6506960e98415038a103458f84a3162a075446d8b210e2a231a0a1c283161504ce8ae8b0a8223044458e81a50266104c58a413394fe044458e814309462c6424581330b2a18b458f8b130be6048c7dc84730fae1bcc4208620834b29fc0888b1d0286128c58c812309162c4c50881c5034a2c540eec0ad239e0ffc39a41a58c5a183c14741438266165453f862d02222c740a18a11038a10345088b1f0be62c548e7873d10b6211c31084fb0e2a2c820a1c111082e2c72099c70d03ba1a8c53f81430c122c2c3038b15034a152429c862d02222c7446c8673082e04ca0eeca7f028618245858607162a044458e8275162506960888b1d03ba2c4a0a1ca7f02222c7458981430c1a182c5858b15034a07761928e1503b906960a1860b162a18345858a7f02222c7458981a504eb128c0eecb19162e0ecc0e9c417142106960a1870d0d461c2435785430a6e29fc3168111163a2c4c46c8b170ce6418c08b849d0266074c812414382222c740a1885b14fe044458e8b1311b2122c2518b19024606944439063082e10345088b15038a02b45b6813a834b29fc3168b1f16261c34352832520c6045c94f887e8287044458e852314fe044458e8b130e1a2364351888720c6045c58b849d0a4a0f8c81284050286192ca8d41118a2e044453f415f84ea1c42099c1a50cd60c5a088cb1d162e145c24d815f142204cc58f860302222c547038b2082bf106458f87190be62c4c12f859d28ed04ce0e393bf10361cec97891cf1616183c58a4111963a126c0e388d90832180c2ff860114222c540568019018e1cec40d851b099e169a017c02f03a2256c8a78116817f00bc0e8895a805f00fc0218013002204cc017828324e20a1c20c80bf116a27a446f89cc817f0a0c93882871f52250c20285d5077654bc3468faa805f0a0c099828700260044017823329e217041dd86811f5100be099801108220e942a185410a6e377c4a183410d42109423a847b08fa010c1419271050e011c0e880cd1226130c01783f511ae3efa017c043007e1e64017828d017e502c39987cb0e5e1edca978047002a004c0e884191b5617c41f481dd0d922e5435d8f0d1e32057c1c4817102220c4c2108ddd06bd10961a0813300220e8c1d3841319f90d06099801106824f7401f8283026649c414380112ab23ebc3f643418d02010c141813324e20a1c0088325084a50c41a08fc0884b0c94141813324e20a1c00881d1035e23741a081550d462f0ca248d6510b50d06208923682670a1c01f804305060054009801103a210644d181af036a2524192832303fe0d04099945f100e1a042128fc100a61a7408b84391d2a35445e188fe9f83055435193d117863a5408b442593d227346aa8053084a18945ca94789293268c021803f0d4206d40d7828705060054009801103a20c9419186990d3e07fc1a0813312922d3c05789e91aa1268e2088287007e010c14180130832268c3508d5500a60c94191869d2afe08cc39384170fda23fc6a849a39f820a1c01f80430506004c0088325064655fc0ff95592a5e3eac3f6885b019a268a7e0cfc1050e00fc02182830026004419283230d3e07fca978fab050e074420c80cd0f3a03bc5a74fc1882e0a1c01f80430506004c008832506461a6434f81ff091254bc0c78fab169e35427dfc325022d354620c8fbe96ef35445bb45b38b661fe279dcfc71e7537e601a8df925fd3efe54a8b8116ee2e341288b8a9f7b0c749d4490b8d02242a7dcc49725513ede034806a9f6b16149834fb380aa49927bfc39d090d3ca61d58f7e8617)) (q (ReplayFast.packedGroup 6 0x73404d832a96171d445ba4af3970a2e2c26f84d1022239e45c4401f88ea007a56bc3c9081529fe22b845912a9089616c86d1044927a61269178934709541c843b38c6a0eca4a3c45d12a924461f5825a91eb4a7c76e487980460a3a3cec2c9056a0b2c7f040b986ca02e23cbc64b27c11d8e44c86a88cc715c448883df077918ee23a94188ba70c8c0ff437386e6037c3a045bf8ac20192119c24d046512060918df2861307340c242f3928a251c4ca845f228108ce368855f05e5089611285330ba508962af86631ffa39f20aac6d10abe16aca17883122fa1e5c0aa41d1865201920aac63d0449052e184897481df51143c7402382ca008a066cceb0b961c5494b4023aa9e033405f802302960a0c0e884190822033419180ef01aa035c14382c7046629fc3b1832305060a1c0e8841902aa080447a956c84671e740578d5082ab0c8c06a80d705060a1c4f485be80470a0c0e8841908220c8c1438d551f2e1a8434b8155046208cc43c802311761202279ceb91c923c1a0aac0d5019a02fc14181d10832104419180ef0296055491a828701ae13cc39385bf82222ddc92a44f381aa033405f841908220a0c7cb85d5050e355402981d1064603bc462818d134613cc0a686c682ab02fc163414b850e106456b860b0d261a7c34e8411050616fc0e8832301aa19cc73a878b29ee08040a589cd15e605520a5c231046623dc43c863b029651e256bc1d105060354191869d0d3e2b5c143815515e60a1c34e80d501ae27a653f807d13d12bce20b8bc295af28840ff88f51b16503c0c64a9ba9862502546cc51053e31b253fc32313691d8e7098763082e268e0c683e9139a2f0c4d18d5094230b7417c85b50dd918462de861089b315848df419789b2065a4c3c5ef130d06b60d881ac93db22d4965437989ba0de2183c70d060d1a263448f7e9187070c461407d883201f246ac17f11a9080e1598e5883bf077c101499b8ac22bca4c3c4f513d91956a948ec4866f195419b486389ee218a3c6c4fb2ad11dd635c950486f3071c24d8f7a84af50c40978681100e533c91b957b0f16261a0f3c04722d1072e4cd8b8081b3111c771407d8506284418a85b904aa08cc00d87752ada1e3412b83910ae60fa420883a5082e4bac95b807d29761fe40e580d701b206ec0f3811f2a5e3c643cc837911262a340b884bf26be2c72508c5b904aa08cc00d87752ada1fe406b91e52a851dd612a877507d23e420e5c1cb0b72095404c83e927411dd612a8571072219b40f085710b721b846b48ad70466008c3ba950093e308641a5935493bf17a417c89569347339c34f82c6861b04447ce89df1781079e94081e70f7a01f4184830c933b031c8f688728cf3291433c8a3c933728fc0448b3093030be4287403d807a50924aad29f1dd9252e28785d500d525261ea91849227128cabf47658c061d9247fc39d100d0e9e0c6811080bf15c402f8591074e11ec1d281df0b6a0b743248a9b0c1e49c246cc64b08f1225e17a8cb69127225ca69487f850a07fa08ac4e10229202e7f4828e84430ca411047b183061bba3bfd3152a3a0cb23b0c253260609fc11b475389ee0632397c0351bad120600d863b246e1202388cb811706288c5bf8b8d25ce2e1a387d1bf00de4fa2360c07b04f622d42ea46bf82a2108419d46af8d2a266a308c26f0c211a367aa82c51e690a36328828c82af055c21c4687848e0af496d42d3893649ec13042a385460b4a31dc931119d0c2e383863b06150c1e18388f88cfb0c8c4a54621a6a64c421e2c2530c41023e8e087710e621dac3e680330b5201bc1e292bb011e129c700462184d61ef423394d9113d187674584808c1b05ac088460b8ae25594a6f89348c0f1dfc7354601a53e3d021f7c3ef1e3517362c2916a8b4f46dc0278011035a05fc387452596fe2e045c78b8b1446358c54a44ff8d620d3caba44f1905642f2276d40907e913ae05085ef29da096c29a827f2b121a7441586e928961adc11b43b38ade1aca0a6d47309fe053421286ee829b13fc3a9814d07ae0eca239c40d29090ece0a694730a4e13fcafb86ed07b21adc0c5840d1fcd08764058388829b053427f821d014213c210ec5ef029907ee11a85410b7a0cb20a7c58d2759053696194730a4e13fc0fd818b029a053c27f93d11125053eac484ff28e64b0c0fd8527031605341d9814f043a39745dd8efd1e0612a477f421d89fe51cc0fd84f107ca053c10e86be87670ecc27f86ef03f613fc2ed89f107ff4a7c39343b383f651cc27f94ab07ea0876239852483f707eca39414fa8e6053c0fdc4a309fe0fb437686b728e61bbca8e931502f6105c00b840d0a4e19b400c869b1b9e503c07383f1117e0e8c1388592829f105c2068415043a51cc29384ff08e60ffc0d781b1029e13c471c852513e607ec41f84892b3a19f20fdd2c309fe51cc20b801709e2149437586b51a8231340a7821d1c720f940d8840d082a122c147827d1ed64a7c1c181fb07663c345df8bb9174e28a45d992e717250ece0a7821d09fe13c471c83e50a2e1b240b083b31f1a3cec2758dc508ba13b2292c6e1077913c637794ab07e913ae768823d1e6511cea3984ff1f16109634f853487ff13fca39852703150ece27f814f0d0e38e4ab8899c82b713ac9dd402f884a0f5c1ff86330ae611cc4b3841b230a) (ReplayFast.packedGroup 6 0x153c036852308124fe423a821a881314342848507196a13d4659421b8a460f5424580030436102ca6b81950342068c2838b071466104453d421b8812086a036c45300d9153e558854f0941193e53a857ba53a334a2a7c6d1253e33ea221c45309422ac42a7865b07c614346d891c10ed61f3417e84428a9f1284558855f08a614341f183d31b62156473d4453956212842af850d0d9e1174223846108a6153c72383d31b521564739445388a61174367855f0a1a392c1e98dad0ab239da2a7c4a115621b3c267855f010614342a7864f0e5a356c1e9857a8e5b14341e994a90a764f846d085591cb5193e0018e3f00fe0fd22a7c6cf099e157c2a78d6b1b3a1b3c12580330c9e394c3508e0905a24aec299872c8c9f082c6e38d5919fd153e1e9850d0a9e18be6ad857b9ae6156612591708a9f143428593ed295214e429d9253256e153c6d28db505fa45c42bd87df047209143e78d910736215c0268d8c8a9f143412591711cfe082c6e68d591a0d1396037850d0a1256a45f344a1800611de94f8d1a80ff11d420083a3196201fc293804088870f4c73d43c78f7e2bba10dc64f0886494c23b84b90775000e1f280031562086c1f68d3b2b5e1f9c3b98b751b39000e10d8ab10aca000c58f845d07d201b694f8d1280070f1c10d855900da0fb45588d23000611742504003800612861f48d4e81af035c66e40038a1a1424285850700061f043e3871d0f9a1fc440683c1077e109c27280090a5e351c364839b0a9e34fa001c5650a1a14241c48003078234dc3f186d3101a2c9a1e3c21b07ca01b41f68ab1005e0fa45bd856517062c7c6a58d4f0942354c31783c72872349a250c50b0a0e0ec425088031d1d2e0e22b95ce96f714242838d3b1c96393c22995af0fc6203427381711c41086e2ac83e507ae0fb45588d431c8635cc10d83e91cf5086e2848507043611743e087c70fe2203421384e71ce605845bbd5db1a0d153e9f084750a86153c698455987ca0f5c1f68ab10a12141c5ee85591c86118c5bd455995620fb403683d707ca2eec2ac8bdd16ee2f5c5dd855917ba2ddc5c14be78a12141cad64bdd8a12141c69d846307d2467c6a787c7101a139c0b78d3697772f745dd8d3b1a86354c2b5862f07d2467c6a783c78f821f1c3e6880d078e2c9c69686c907212eee5ee85090a0e2eec7218b7b87d2467c73d8b7b0f8d2f762318bd788c20fa47274bbb9706159458f4b838a12141c1f495af2b9a393a5bdc16d2b952dde2318b1e96eb087c7104b1fab5e1f748af47bfa3864ffa036c3ed00da2ac2397c773102101b612a823907d20f5c1f285e700da1cbc69d8d371a66353c164954c8e5f00cc58f872f1cf637a43df8e34963f37847218e210f7f2c7c3df472f843611743e087c30f9a0b5cad78e2880db349c6ce8d911b3236c42b2806d0e5d2db6672820f1a2d1cbe22e81710e5d2cbe2518874964f142428384e4964311742318d7e963f46941e34b1d806a2bbe2b0838495634a7c68f4a33a6724b7409d40ef81de2152249c49f09262bba2eec5dd0cda27cca894913a91e16148c2418584a634e40c243afa29a0ebc1d88f28875f3da41d78f728ecb01041d145458eca2ac40078b1d122635b418d8bd717ba1a0c2a2896892272ff458e89132bde07545fd8719034e19b43b28315004628cc55881c517da0c6c46388d317ba2fd41c6867d1d0a2c62489c76512262ac258ec765062a14d45ff831515622c9c6b6831b17ae2f7414f8be7241a2fec29e89d58522178a489c31d17ad1d964898bfb004628cc55881c517da127c09a8bff127a146c9df84cf17fa01a43b28f4d051218cc1928b7b261a2f5c7af834517cd1d960118bed12262fec5198ab1026a2ffc24f893d277e2ff412f86f3038a003c252945113aa2f7409091f50e921d3c3d1873b05fe473c5fa86030eca21642a88be72b0a0a4c5eb49d586464c44938862d172a3e8a49ec1c51032206c3a6873b0282067499c4913922603045ff4913963a008c51980ad156207145f69339127a1ce439a8bf90e9a1fa420a8bfd0e2a4cbc4ea9587071a047c4894b1d881a2fd258dc041246d2c667d184a4962f17041de4b15868e3432508c5cb2549164e98a85931421036690a895501b23b9a589c40d07492bee57d8209041e430a57dd0a1041a411249bc2c7126d123e288848f093a125c65c448f891e2bea464ca5d174e02245a641df9192077a587c3c923092c3625c83f48f2305ec087817f008100ae3c88eb5005637ac661494788be251a4c8d4e50c9d240e9f18c5e91e30d1c47a48db836a53ca3c6c8cf046d1b064e68eb7022103060ea840d11b613ec0a68415082e128caf786c1022e0da437883230d321a7c1f285e91e620eec4b681ed1182234416382111836290c5c28c2f184e2ccc04480c08de30da434f86ee8d83075446d83690d3e1e32155c0f324d9081e15595010d7600741dd844f040d1846a0780bd12b50c1e15f82c112a90c160df944e8453106c29484fd022d02fe360822904de02fa114c3670d8203ac16f83070c5618442de82290d42554c20486f1060a357416f940f12051b0616f85d51c3e1aec3604305860a0c0ca1e94fc8d830b7c0758307125e387c7c289908c5718ac47840bf85be0784360832306ce02fc4828a1b051d08a6114826f1c3d0cae08088f48137))) (q (q (ReplayFast.packedGroup 6 0x4b3c283850b18f6000c32c86ff0336065437b945d12be3344239c47316d1132615b85090a0e326c2858ccb00064f4408e8233197e2c04274849d233639dc7449155099113a624585090a0e0adc580850d196603ec0ca81a1034610445198a74899337ecad783cda2ea03921c5c2e32bc50ade20b840d01f6143428481950342068c15b8ae9190e299c1e68ca6856f000c74a838b022d047608e840d056d0f3624e8a32856f047415b800307170b9490642b7822e000c1ea811d281e0f2c1c5818706fa143428593c309461a7c34d8c851852105c932921f2b360adc67743cb982e4f0c08b411d87aa0e2c001850d0a12141c26484e9195232cc1e683cb0a9e1a042ac940f022e0e946ef81530f16047407688bc8ab3143428389c10a1232cc07d80030cb21bfc0cd81950dee221c33695e3073e32d4638810f08e62d722a7c50709d214342a78c550a1232cc1eb83cd19521324644855900061a7c28685070d362bac18d8e1b1c1a0e2470b45598a1a141c575850d0a0e270424e8681298200fc687454f89920e2c00191ad0a9e1a7c713454f899213a41c589b689d3000c27483c927a113a620084c9100e0f2424580fb0a1206540d081a30a0e104453a8a3316011326284850b0a0e32c41e48cca88e70d3ca59438b80060f5407091550a12142c283838b099211cc2068401275a332a239c50d0a12142c2838cb3195e128c8cd438b87aa0e2a1e3c2e3022d0e2e00182e3022e000c45193d0871308cc0c38035075a0f1a0c3c233030e0e2400183d307ca0e2c23944a19ae6361c213c4271ab511de6d884e51b4911ce0018ce52bbe109c68344539cee109c74f4449a9be0ef2215c4492b55109e28682fd0f9a20c43f387330e0606540d186f70ac6092c480929d237d061e21584271ad608cc0c3847308a6393a239c50d0a1211cc20684ef190d11ce0c38507084e10ac6b5823316a605ac7104187ab8210ac286850908e6073c0c38153081a321a239c42b0a12141c64d8153039a061a1e7c3cf09761504344840b196e12f41de442788560f8c0c6842688c356bc8ca93fa884f08cc1f18427088e05b40b58e34884f0f8c1e983e50a1a35fc6c38d73088e109c2718d5b0ac61562229c16d088f14342838b4b081a2d4a217c56d0b9910ae1c38389a53e33fa1c3d4ab00050dee9ff8d16852f1614a00800281cb1914072842e84674a7c66e40d78762156c1c340798fa21f84ad8406d875a1efc03c400380da035c119800307c6353a001c06d04660a5c69180031aae035c55884612b4e0f4c6a14297846601b414b8d470006355c06b8ab107c61fcc6a7429781ae01b400182331aae2ac4284850719ba0f8c1e98d4f1a861b3cad887e32bb620340b084e884670f9c06b421da88239920f3d5b11c85035e0f3806d00062ac410e8d3b1cae393c06b95a707b2390a06bc21d19fe079c727806d1a76035c5588461088e35ac14b8e46843b035c0f38ab10466087422e844b1642344c7468297a4ca576c028804f11a9087611981e7000608747548db10076087c14b421d80062ac41bd8039043a11da1bdc0d704660dec0018ab11b72356c67295b524ca499c40480551b1a1c742bf8da086f7000c558803b043a361c68d94110afa0dec2d380551bb608e41598e6d07e610ac2bf42339562079c0368d4f08ba08cc01d8d2681af035403680d6852f0f6473d421d8aca0872119cab10aca01b40018d571a9e087610e95b4843f56c43ee884c83cf01b400183eb07aa355c6a185a92b621f34418806d1a4e01b40018d57156256f469b406d956212842af806d03ce00d4ad98389163e1f1c40695b5043e39cc1ea8e8c843f01b40f38ab10942157c58f85090a0e08cc10f83d51ae6109c14b8e770a4632fc27b8b76852f157c58f8296884f14342838c8f081a320a14bc3ab1a0e393472d421f806a157c1c487c7101a56d43e587731b62087c71a42339562128403681e7006a157c1c487cb0ee6459c3e3880d2b6a08cc1ea8db0846700d42af8389163e1f1441987c7105e0a5c1198e28852f0b6471441e780da128455881e7084e0f4c1f1829701f6114a14bcab1094201b40f3842707c60f4c73d95b5101e213c40688350d9e35cc9f68e7f1b4a092c14b865c88a7369473d8d732b6a1cbc8b3442783ce390c03684a100062ac428684271c9e1b3cada880d106a507c6f0845308e61dd41e48cac88a757641e495d2884f153c0f3c06d1562128428682fd0fc62034ada81e71c9e1434284842709de110e2068ca6884f14242838cbf09ea331c3688e208437331494e8a6c83cf0f8c28682fd0fc62034ada8725084e3a346d8850d05fa1f9c3b987330066092c8b391c127f635fc159816103cd01b62508ab10a1a114c036821b1706393c1e98db1081239ea10dc06d09422ac410d83e30886153e1ea8e42888714342d482fd0f9a20c44f48e2088130bf43f387730abe092cadd421b8abe143422b821b07aa39dc8b886d11c61086e1268e3080db2ac4250855f0a1a110c2a7806d04360f547219171049a388210dc54f00da2ac4250855f0a1a00d4ad9846308120f5410d862e8813148c2048d771006140428685090a0e0f5420884f51ce629d45b5808922e1200e29184090a12141c66a84f70822493c685472d8a12142c2838cd109ea332a2bfc50d0a1615fa10dcab108c6) (ReplayFast.packedGroup 6 0x8cc0c385090a0e01b4005808b02da139c404880d0fe21f1c2158e7d07ae007c736807f1d25022e0708d6f023a3382005c48b01c2000c0b8800b0d36360a005c233030e00d438186ff0a1a14240cd81950342068c285850702da139c4048811101a45f438e87470e661f1c2bf8e7d2872457c296852b0736002400592ff0116043408480c70e721cd439b874d23de1eb43c4958704d20ae4165832f044e093a036c11b01c2061c6bf8d13023a399403682b71d490476066801f0802015460b411b830e047422f811b1d32113474681731cca086c0b88ea48437061c08e845f02360adc74c411d823603840c38d7f1af611146bb81731ade05c408e8d8282e701fc00f4171830e156c1198035075a1efc1c2411d8006038408d869b1af5046e0708171030d007e0708187023a007c08d817188b211446bf411b8466047408d95af0f9a1f040708187287211dc6ad411b803e122c08e80e1030e08cc28485071cf635cc08d816d09ce20343e394391b49007e08e80e10466061c00185090a0e007c73d8d731cee05b422f84e7101a1f1c0b9869b1cfd007e08e8233000656bc3f1880d02e2007c34d818704662c7c2ad80e11d4a2f9c6c1401f819a149c119811d2b5e1f343e080e1030e000c10d8d7f088a35dc15b8d830ab6572467083ad003e35ba15bc69b0005086e08e81870006117c2268e8d04361a6c752421b819a149c08e81870006156ca028d13075a399400fc47528ea101c00f417181c2061c1198e991af6117c5f3411d819a13bc08e80cd0a1a1424221411d823a05c208dc0e1030e046c6b94171819a1434284840d09fa2d6a08ec0cd0a4603840c38233000604746b98d7b2b5e10fc3e68d77081a0fa43e0864b0872361c7089217003a360c91b8d6e823b061c1b88232819b0334284850719361434659841114ea06540d187030dee103c2bd40cd8e0614340ca81a30dee141c0668ca90822103c10d8c8e819b05c41f483d501c208cc0668d731b0e109c17240cd823a03340c3823302d61134716411d819a05c427a83e907aa04741198187006a1434285850716d22d742238b6316e60adc2078b710b960f3c230844d1ce503360b884f507d20f5408e8187000614342858507083a03345b48b5d088e2d8c5b982b7081e2dc41e78459078e1a6c1f040cd800605c427a83e907aa133c1198187006a196438186ff0dee141c06695d3198e103c662837f02d61b6442f88431c52087c58f855b0c310dfe0708233030e00d46b9821f1b0d03360b883e907aa0384119847309421434283810315d6061c22c8107046605ac239837f02e213d41f483d5099e1c0c37f85070822103c1c4808914f6033453c4389899e130425c80e1030e0df411980031a7a114c3b5869b0f9a56bc7418e7f0712396c20283bc898308cc0c380350006196437f850d032a068c37b8da51b724aac8b891970db111ce0b883e907aa141c172810315c10dc60b584591c610b960708187046635cc6c385612b9105c60c3837d05ca14342078507023a2d740b880e106e110c62b885db1cc50b96172811d01c2061c1be850d0a0e10445ae817106e3359cae942e588360f2408e8703032a068c37b850706e205c4172437181c2061c1be82331c5223d46b384e51c6905c6070823302d605c46bf411d81c23cac08e840f02c2061c1be80030a12142c283837107aa13dc28095c11996334c66a8cbf079e116422683c70d360f8475795e1075a11d473643e18466061c01a85cb08c239fc73983892b8d0f1e1198187006a3a7c1e38e76879f03841198187006a35cc6c383c78b9611821b8c11d0822103c0c3837d0e0614240ca81a30dee141c1fa83c90c9e326a16ec681117a122215bc0e1030e0df40018d872bc211642188e9f0c761a6c7368177875a3aba08ec5090a0e143465980e10ea5046e22c8e7681c304740c3837d05ba0fd400182b70992038432592430236104400b8371081e1c0c0ca81a30dee141c1e395e302ee0b965a98a1d253a2dc216ec0030992038432592430236005c2b884bb0d02130400180e105ba544417284c9023a0fa408d80170c9615c425d92430b6e0e74205838b83560da21b8c64b09ee054c1fa85710b6e454c8a7839d079d046e16e84c9056e047407d818706fa14342838ca9196a0dc495b83f518e2171408d88a316b9046e0ca86f702350dc628382b70a1a32a426480030dfe066c0ca86f709ee2d740bb8371071630aa16ec00301c2192c92184c9056e04740c3837d0a1a141c96186b909ea0fd42b885ef0bb6261c00b8e8b05ba255c7b888990976576c5da8f8d1911038607d811d056e1324239800301c213142638707034e06bc1f0848481c3132408e92cf056e08cc0c380350e061bfc2868507099e0fa427a84f702ee2d8c22388fd16ba2dcc5a3840f16e20384230834d019903860c3837f0006132408e92cf01c20db47398e831bee10fc07286450b8e39dc3fb87670d36165c73f4177899213d426782b701f6000c32c87030dfe14340cd819503461bdc283854f02ee1d6c43086d909d1153e15b87030a1a06540d186f70a0e153c6388411081e31ac52c929d1901153e15b84c90a0e13d4381850d032a068c37b834f09d332d4208840f194229ec94e8cd888e74b3c00186590dfe066c0ca86f70a16141c65c8c7b09d21cb427b847289d3)) (q (ReplayFast.packedGroup 6 0x61a0f6c46703cf44e47c08bb0830f56740c341a38c5a0eea0d0c69d25923fa20cdc6351371061e1f58186832b0ec46714187a27237220bbcfa51df105ce2da882082e33b3c75c82491d8104de70c954280db469c0369265009e1c2a089c1131dc90476298872b27f5045614a811514ee135453d411b8912101c46d41139dbe0eac770410d826e0a3a084c2e106663652072d1b3113503866ff806a81b709b411740d7a2ca4efa030c66b00c21b8400b80d70bae151c31340d780c2005c37080d7111a0eea06bc0610cca19ac00780230bde0a3a05cc01707bd026e0209456811b02341ee400f84ba003c227409984de4542030c0610a024c32030c5350d3e1a7434980170cca19ac04c809b0172035c22783bb065a26fc37181fd039a0a0c049809d00c21554016818907e209c4aac40d78d3a02e4002809b10f102e6335809b01321a7c8f080170cca23a405c80d707be21e206bc1cd0cda19ac34e869323c2005c33283bb0dc61adc0c68eb1281e20ac02385d30b264a441fa40b98d3e1a7434980170cca19ac336814d089e0eec37186b7031a454c8a7882b27a212140fd827d039a077c6ac8eb1008e0ebc54c8ba9174e2e745d6842d1755026e13f80a10cda026c415825b1ae208da04dc0a129d9026634e866b01364f5437180990d6e05340e695e9050609fc3f680b92742273205cc14d0fda005c17c86b70e3e07f404e855500c2062445b82711f0102669ea86b701361a740a681cd2bd2276c3d987ed139a001404c828e8137026c38493d481371a7c33291e10d2651e4336866b002e073434e814d07760cb4371839d073e008c43280b909e202f463f809b1a2902e65e189ad051e00144e64001800202e2068c0010d9503360009202812300049c1408b800220a203fc001104901ce3348671097501b6028926480bb101c0dd4059932a25141798947205d01562078b4a807300e46508b5309c6323a01ccd4d13b2324a00fc0050c9219ca002c6330832005c332866d0cd60f7c00f869f0d2624d46c586b90512001402183ef10564f44a07817f19be103c308895b074609c42c940058cd6005c33283df003e1a4c144866d126a1a7c20c801707be18cc196805510b226fc6c58045000a164442d95591f022f0a002d0870d72362c2c983af28f2357c42d851103da0014673849915e5007e144801f0832005c33582f90cca0f7c01c80558afa00f41a140398cd6005c00f86bb05f21c1c3368fe90b2200e48d4920d2aad00e629a8fe90832361443f401f8cd6199400b83df077618cc1f59314801b1b84331400b9ede3e4c22f8ee48013052c32b88be80070a341634001803e0a5c00480030002015434f8d0e80030004005800d19ea4fdc706400d96da00340008039041e368201cd3f700150036000800b1cd24fdc68b4009801201546724009801201540018d170ada003467a86350d660824674400d80120154001869d1a2d002602a8009001a116401c800b01ae1f2c3b98ce507da346c0848cfa80ab002c9fb801f80024a7c681400d8002002c00680e100164fdc67f40098016000c004801f132e35aa00fc009003e002c0bf80550005007e004800b003e024c8bb401f8006007c02ad4ab0006002c021917b00b2391c171805480b3002c021930b0fca391c02acdf1079a047200fc01f0016010c286850702f6060c00b80410f224c2c4ad83871c8e393c203843d079632a200fc001001600361f38e3e8013122c004800d003e002c0218055288214a202ac1cf22f5007e005804300aa007c0bf917a80ab002c00b80ed0086000403980b5005a574c02c84510439007e0058043003e05ec8bd401f8016000c3259243002e010c0008507037604bc23f82f5288212b46d08e65012237942288e2504762ef2006c00b01aa33840008d6f007a002a004c001001600246b7807f007a3384004c01f00da01fc004803b0002002c0068d171a06161402a8fb51a0e087c1f68d1a80ab006c02e400d8002499402a800d1cbd017600b8043003a017402c870b047201e4573811280f3017400e804302f605fc719400d802e002c02191a30002002c28685090a160f64a1c87c10f9a1fc4214800d01b60f0401680551cb501b66728001001603447d98da0803f4a7c1d8800b000614242858d0b087e339468e87c10fe210a407280db19de0b8c6e74009801610fc22883eb1d190006070800b000204743ef87cf0afe022c6e3400180160f641f5806d00f200043e887e100120eac74f95b11ced002638e87c1003e002473b401f8fa21f8428685092b7214b41df40099d0639ec2b084510701000600583d900f21434284850b0afe007c1d5839507260024000852b070a1f043e683c11a0e15f46e6407f81aa002a03cc0030d360434005807907da03840b840798236038403f8e4300f2033203fc00b021a05cc08d83ad1cfe56c43ef87cf0afe01fa0b9c173075a345a0b9c0e119fd05c60bb8e56823b002c1f683d903ce395a086c10d01c2002c00183ed07b2395c72195b10fbe1f3c9ff869b1ca5043608687d10e3a1f843e08dc500da36e4ad88dc51b4a046e1ec800a821b002c286850b072a012c8d780030d360dea084c24912b903861f3800a819b15fc6e3800b011715f467f407f8afa3762036c3ed0015007e0058d0f0afa374a005c01f07aa033442d811b003e) (q (ReplayFast.packedGroup 6 0x2de0508093016d11fe49589211bea3e0c78689b2816f005c0bd817f00860bd408781bb01a602dc44444298caa10a2221c44304f9019e033825a88f325d40a8822e887f132c4af42c19242566c164921e82ab0b040aa440188020fd20f0c24d0c19013e041804e8033078400c439f887e0e7a0fcc49103f1077624b81dc829706bc0a5444b8cfe1d8a067c0cf23c5036e078844a80f701ec06d44778076548a239c6290b01113e0da844e835b010c0d6424188320902101cdaf040511b62ed89de88cf057426640d18c2e0342230c3670b4504b64c1812c82871c240a14459907e25320bbc1771e01114e0da88d8889f06a423c444d889a40dc80f84452055113688c845f13b90bb644a82ec889711fc4b59580888f21dc9be819910ce205a221c26f046a1adc1dd4441839a1d72218c357038613842e58a110dfa55d2216c08f1ded05c60b884f30496091c7b240ef83e603ba167c2cf059223d2215c3ed07d61bb2214cf6f08823dda213c1cf09fa48b2180c3011495104624e8f6e87e322aca1943e18b7a17042ea43df8cd635a21eec9392066408422d912a83fb07f47508ef885a3483416843cf8f6a19b438385830c350f364c884388797526c3a142418c0a180ca4d423b84823f0c7d6823b1f990a0e18e849f004e0444af483cb08320a0c43c43cb863a1c5c1e08a25024211bc51443c78b1a3e8a1e0c49f127a50521dfc523070100666b88018874f073c27e818883c71ac41498349065d013e07d84cf02da0e9a016c01724b601dc0bd817f03c600b4236826d07e100fe01f804f23550ae647a950b059e0ae482d43b387ae27aa1d5c07d10950e961b481ab241a189446f887a85a3008ca47408f862a2c4457c83b31eae023c31883e90756096403583830d5e1a6c375408f96220c5457c8f65077e0f0471183b31eae0c547b382d127661f0c1d288f508963d846aa80531eba03b404743c19eca08e4471824b04d63b0423394d912950efe18a863515f1023e1f9876b0f9a12dc92184391eb62cbc253808f27fa3b0428f8f24875b4c9c7ae43ab95f2161ca448f611d822be42c38f6504960e941688f670ada16921d2c7c308ba11447b3869b1ebd0e7e1d58d19253234721cdcc351486259460443958b6a4a044678e3904de26ba02bc05715b90e4ea618389822e08821c3c9e5277d0e0694f8f4c86ff0a9c359885286ef3e3c1bb8e5086f74a7c0354371961e106a1a1c68d1de90cde2518786866747ac190c11711e90c060e48c4717b62b1c29080ab22ca4ce217cca4917b231146218ac5015645b48f6933885e70bcc011889085e718d401186a107a62a5c8c2920d08350b96067888a81eb03d4a5f42b7967a0a5e0818ac880070acc00182cc852b0b5416b895484d300dc12482d5282d08fe11f8bca849f349445584308467358420d422f92ea054c64a4227839226720b4c16928550476018816d0239088694f8eda843f07349b2421d8cb625520fdc8d103f6016210dc1f310aa1c0418041fd806a00ec75c4127824e3c4c4e841279dea382c769405780ae049c54341fba7be11d400e897c801b005c0fd86a5001a22e20fdc0170c6233320fcc12328f907b628080610ddd079e37183ba83bb048c0e281dc801b15342eb85e10a86003449141b98aa2143a0cdd20d12a101f60cd81b90c6607842dc807d04aa0a3c137920d03ce17a42a383bb1a4a248a0f3c56b13020f5c48941b984aa01f431985b90ff20a3c1358d348337095403e86330b7200bc2f8806b234e08d435d89f70d7618cc03e85b903c215c46b4828e824f040c0838abc80a301449228f6d08b23e2202bc103020a2cc2028cedf1dca10fc771404f809e014474b403d9292106a00fcb81184a172c6114009900e192ca3c400580120c940024009851204cc02b4005807a0f9c1f582890c6a0024099862d126a1a7c1d78005050a0c8c1008537003d001649a80050c660a140f64009883201a4144800900af066c7f44009807a0f9c1f5840f082a0a2431a862d0c66106418a8009064a23341b386ef00ae049c6fa8f832b36248416b8524824f1bbc0f34057919a18cc1428315083201dc48184671aea27b4289892d0a921a041d781b9024e018c1088511105a323a004c3eb081e0a2431a862d0c66106414285d300ae0c2c19288cd06ce361402d86ef07761ef41008009066e242470141a183f212ca02bc0571161066e2be86350c5a1054319803d07ce0fac0358535209a0ef41e28005083236148d784a5050a07fc7d186c515f226ec5a18df50619061e352891b0d06288205ec5ab044101e649e851a807b0f9c2078187007a02f400e80791b9e01e401e819b0d321a7c35083e7081e061c05e801d27ee56740d0839f08ea07ec3198017272218b4457857712b107ee1f386330c5a0eec47c82850512119c0fd41a1833610542524079807a066c34c869f0d420f9c2078415030e02f400e8017094a0e7c0d080790df10686319914306420bb40d0862d0ca1068600b83df18d1066e0cd840f2b3a06840c393f72ab102f69fb959d246e556419283a5246e4fdc4a18541074611d423e959d05121a7c3198419119a0a141b38d75017a22fc4f381fb91c624da05ec3ef1b9e20ac0bf80bd07e100f6207959d083200f47f44187a7ee122c0c3819b881e066a0c3c40f2b3a105431981a1000a) (ReplayFast.packedGroup 6 0x97c0cf87ee87df045c4bc8220872329bc8e78caa8433086413f8027004629bc29a829f06d22d9463b81a703520e44044834b27360fbc3d6843f198227548eb443f804629bc00b86b90d163a1465580ad1142133c37685b70dd50fbe0118a6f0e6a487210cc5450a6a579414f83692a9e0fbc5b28cc518ee069c537802704320d2c044960326aa32ac7428cc087df09fc1cac36903524834143866d05ea3df433e86df24e22c621c8c145028e51b463b410d8bba247a07cc25b051d031659c8b3309a22cda05bc475018902c601683ee80833e0c4a084631f06267c4a0402f805e030431985e70c1618cc2f385b32ada008c017843f081a02c41f68323064a07541c88699130a15cc24580af1a6201a414780f9016e490c2278041031e3c541ca8b431cce25fc08640f99f0612fcacd892105ae1c4205bc069062a03e4065817b016d03e608b88d101f110fe0178523072103e607c82108723259c01741df86063c42086c727174d00be01786330046106c1eb8323050102965988b23167628540528b38805f179c011863306ce0a3c1f483d70836461405d884b0c1e16e4017810d0d320e52086c0230c660a3c00b938508fa55b4191893103bd00be0118633051e106c42585b90c1e043400b802f18f20e421c1cb79175a2a645138bb10156071c9318520821b18c44e280230c4a237c2d985d50d760e0c086841a83bf17a412781df13e625b42214433958e0c6c60742f3862a0bcc035432b86aa0caa1efc8c3122e269a0cdc3a50bb6005c2f7828f07be066c35543df8dc20f7a20bc53503da0bfc1b383230bde0a3c0a6850108360fb41eb85db274239ba1e6c06109d64f6a1e5c117121a08821dcc4bb10f50ea6a9782492aa90e4e7758f3e86c30f64205430580c2191a0bdc1cd02f50bfe2f281ec832f065c46042f5864a19b41d28951287d0bae270844685a7201425a426196ae122c1308289194509861438a63037e4efc978824184fe2fca0fcc02314c5065e1548241120905e6927806a82af06ec3a1815682cb158c8a3413d9da6118c784411b802e17aa062c3a10746150cadb40a39d72083c766402981d64e62013c0a3178a2a8c08d8bcd092a048c0fc8111004e2f440148ba3018a133c27a8bbf179205243ff8ecb1032205440088050125031635d81111546028c5e286eb0cda19945df9063022e1eac2198d45179100a60138bd103f204440518bc51546046c5e684950246051c062813d171a19b40148bbf0ffe2f2427a82ea827b07e408880a3178a2a8c08d8bcd092a071c091810102ca1d3418e813c82cb07e4088811b179a1d5c1308bbe818b07e40888aa302362f340628b8d05a62efa062c1f90222051c1b0802717a2028c5e28aa302362f3424a81c702460594af7866d1456069c014851d10da206440a80ad100220145db8e85032e2f22014c4cf09aa1bac35c8bc8804f07e408880a3178a2a8c08d8bcd092a071c38b89ab09c2205440b87ad23d220ec0138147162a0d3c3588e9d119603140bc92ed005246d431e8661285a46ea013c0a3178a2a8c24a89ab10321d340918ba3004e2e3414f8dfd1731009e0518bc51546125418e802683f356245c68aa302362f3417a81f917a10bd617a9589171a028c5e289ef0a02018429a84f912da0c8c5e48ba3266a2e6217ad589171a028c5e28aa302362f3424a81c70a6a57a418a8b9905ea2f44280806112da3e2c5d188c129de41943d480fb16150bd618a811b179a028c5e28aa3024611bc5df411b82362eba0cbc093177d046e55180a3178a105c2068a2b03ba2eda051caa30046065c5e68baf093e071c0518a2b2b122e34141811b17a224f403090b70a362f242688bbe832f128c3c380a38222028c5e88197171a0d5419941979d7a2f345df811101462f4427081bf06f2126c0818819102e1d348f4897b1746065c5c681f985062eba0cbc11102060a7c5cc831b0609028e08881bf032e2e34340866d064a3af40b286a7179a28ac2458bbf09be028c0cf851a832f0c7408880c1179a2efc24d82b3022e04041c9832317320484182928b0e920ccc37987a305fe0c1c15e869f1fd505ee916802d26c9046e18e8aa281f32d3452e8ba7192223246418adf192503561e583cc81a726642a240cb839a054c451802d0311026e051819d0e09024e0cb86fb03f101763718502808348ec21b80f8805b0354016805d03064f0c00280410196106a020c093005a005c0bd817f00861e440208dcf12b64c2c20391270752026c35180610f150176049802d002e05ec0bf80430d2e034ca6082f500ba2c6a069c005005a060c9e1817b02fe106c43880cb81420f648c2887880db02fc210402d800a0354050817b02fe1c4c016806d0a92490c74d85390a820fb434f87b10d321a840218e7103060c544bb94a910f20c943048e810bc626fc23f80b680db00b41f6869f0f621a840218e71002e060c0bd817f062a01b425283e707b2132c21f840d0eca0c944ad85e3250211fc48480b79e1a3232016c017008600b404982f4805b010c0169589261500b6021817f115a005c4858043014205ec069817f008200b445681bb016e57cc06582850771032e00b879102fe010c4d28610816f02840c1817b02fe010c73880b72616256ca0780cb005a2424242847b036a05341ec88dd1166046a242c6811a21))))) (q (q (q (ReplayFast.packedGroup 6 0x8e47db408581220c940ee81730322084403c808701ae151413f808509160dea042c079042206440b981dd07be4efc40d873b018e067403c81dd277e206c39d8211032205cc0488325010e035c2a2827f010a1c6406192e101120c6c5a68b3f11a60e341b88fa2810b0f7c5e193bf1032206c3a687d70e76210c06380c3033a029c054813b02222494494808501fa2e9c38d859d29961f0473e83b681af1a041ef85f7015611ac24586a90b2a089a043c09103ba0644108817307be005c03c80870a8a084c06b80fe84272a2423540ff864a02ac2fb92f1044e4df49df85950fda04346e8408783ba01e438c809105660644108817307be097413f808702222ee43f68929124a048c9df88a71a12206440a881b06362ecc3a687ad0e762e4c307813b018e030c14f889f01fe03f40cc80a7015205ac5cf86ad0e461c8419783310f361e0414d85330445021e048827f03ba01e438c82b3032208440b983df01ae23bc4798b5f1512048c9df88a71a12206440a881b06362d643a688010f5a1cec59f860f0276031c061829f113e066405380a9010e2d1435683730e8211c406e8701065e0784a8a40d783ba01e40448d2f012207740c88079099e035c33682f50ddd035e7538dd101ae4872048c1dd032208440b980790122084c10a8b3316be2a2409193bf10321d347de4215832205cc10883df03ba02441098079022e08540808c2f092a4efc40d873b25e248742a2827f2985085603c87190422085418a83230bfa120462b8c2f12ca4d6c2a2827f177108561088221042a12546b68c2e842b08449df881910361d3439d9339033a04ea109c11704260842048c173022e07740c882110122084e5b18c3302020864080831506463164090813911ea1d241a891ef0f462ef410d836281230774108817300f21c640488b331ada0f045a6409182e6045c0ee819104220f7c03c80910426151410a85ef0626040415588f506460d1c05594b70e0a3124267930c8627084c2a281dd00f21c640c8821102e60f7c1cd92f125a209d2155c211020208666b68220842b0a3c109c1dd00f21c640b981170322084413f8213062a0f0410a88f52632306c1a88bc2842b040460d4213842207740b9811704fe01e438c821320c6040404492211835084e10880790e3208840cf8d6d183502460b9811703ba064410883df00f2084c1b1809125e24df2048c1170422086461b8d6d296e0244110421384263a9c10c8c371e4e23d2109cb8506562f020eec19114da01e410881dd042a28a20eec1731432064453681dd14e210c403c41dd8322077435d821305ea5572109c1dd02e628640c8821107be01e408b890d148623d41a88a2904fe15146b685f7079600bc19191db14a20aac09081f3042e09949c0878e83bb05cc50c8a5703ba084c2a28173032229b410883df00f219b417a8dcb14ba1bbc9cb838d0079084e0c88a6d0422084c03c4305864a0e5414741dd822e24344788a4282e70644108807902e629b40ee821584fe1514109c25114b907760b980792b12290c51481e50a6a00bc0f68a7106a6172c017907c82e701e40c884171b7a5624108801700d2077410a817304fe57a42a28965189505ce10880791b7a323cac48c1b1ada229c6458681174e172c109838f0b2a00bc1828d3112a205ca10ac2112b12105c6de81dd038a55f42ce854504fe08544f783c0842b30cc5de8d6d042738740f2877c83bb30dc6638c931ada0f020c8c21100f203040c8958903ba30dc53882130a8a09fc5e081e51ada324c2ce82150ef61d441a083371979084e6499589186e17dc055821126721cd48f7885503e21ce43a681c51ada25941898c5d0aa632f20eec19103ba57a413f8545241a0c5403c87150666294452e81f30b3a084c3bb884110910cce13f8545241a08440e280ab018e151401780790e6a47bc9058217014203e20eec1912b12084403c8333066e1e1c206848b03ba0e446528c83184e048c6b681e50b3a1de21c8c079042206441998337081a07742e581c50e2a02b495093b483bb2e9c5dc81dd17650e3e60d83531ec90cce0c88a2900f20cdc3c38a5d14d2122c19941919d7a0642199c40d14ca17d41c78ceb241221020c8c333169a0ccc03c82110182064410c8715121a071420688c716b10cce03c82110182064410c8715121a07140808333170a306cabe836384fe1512199c0890b964c9460d421996ce040461b4191a41a045c060821100f20c5404888f5024206445b38c3714e23c9c09c827f0e9215148f785f72b19064647a8121032204e43a491ef0f46086c2a2827f1e420cac1a98110832328641aa8a4281230c8c59f8c5d0656302203cc09100f230d40118a6f088e2d940e0801715ea35b41f7802f0646086462d8cc90dbe048435c8935032214fc3a7873b072102462238b651982052403c8c35004629bc0e08af512f235b41f7832318b604841b180910156151413f833306a2009a10cc079186a111c5b2835506662bd203cc02314de111c5b281c11d7a3314192844f199219b457a821905ea324462d86ef093e0c6c2678078889f3af4662802314de111c5b281c105d64df45df881b04fe1cec8ae8544888f32440118a6f088e331457a840d1956077419b8cba888f2bd42218cc91922008c53789ef0269110e0118416887f0bac2fd419f8392) (ReplayFast.packedGroup 6 0x92409e80fc81ff008c192806d253e00bc5c2808511c605c414283e11ae901b6011832506461a8403180e1037201b40c781f705120212036c23900464a7c350802f00c603840dc828900da02141ee90110286058c07f8f9914fe3dda07fc55f0da218f432f88510f760d6c07f832908b63cb20b1cf3d14fe3ce20a1d01111ce0c1c53f860105b2400a089c47703dd036e77b8f071e123be475c82251da501b603186a101c206e40118289010a01640fb827f06ce01b420d84ef01a901b6011832500c60384163929f005e06e43508289010a01640fb832304fe24fc1b38d55030a01b43c6915901b6050c089889913a6034c4868979056e4c3c206816c80db578ca25840d0a05018e07081b900c61a841918325253e045c415940f005a073403695950c6a008c04282291aaa014c0b1827f00ce08dcaf192530851058e31a929f0d4221e405d860f109617549d081430851018e0708535022e0ba4075954f0c6a021490681b900a6058c33e8179131a21d403182b1079e3ab4233850282c718d40298d55241a553c20d83f70a6a038408b954500860ba41488085253e0da40d581a9037a1be48bb80fb037216542458695094a084428786ad03f621e40ec82152c0208d44e6802702c64f841b88eaa82c704442b484891d863b1c6cb89c7071a10b40b1821904462eb45d08f79076a4de436f87d522e20b4c5e3422391a6026c513421995424be454c4215ab2a06cc13e41fb8422143c31a80530a6a038408b954500860ba4075836903521be4906801704fe4b147be82b11c760cd40fd856b04b5084690684a50d2a122c31a954f083614d407081172a8a010c04282b3253e0da40d481bd0df203ec0dc85950be64344312860f0806425ca9f887907ea12247be84cf083a3c741088215217e146c5698ab7141a205405581f32a2d085655a8a0b15c22c1c6d38b04842308e4245920d042a08445a88219193e2fbc4b28c4e8433122c13090bf0da22fc462881f31e3d085610a90bf0a3620643a687fb027e486c2328b110da2319a10ac21518c6336418d8c1c842b08548b68c1d10822c443fd86d108c908566018c6512ca29ea109c02d229508465308dd514bd07eea9284a51aaa32da0ecd54f074906e60dc86a103b20f8c42d802307a618d420d8879152e46120dcc1d90ade03849e9806b11f64fb417982cd05de08841f180e11eaa3d0c29a954f002e3d3c369816f167a06e41d286ee83bb2b1c5628aa713962a0a0ecc289152e0f8c9f693d3050e15bc1f383e507a611cc2d2825b031a226413f81d9241a08cc1b441d981c23554350832510b6106c20581b522b255fc19a82c71d6e0bdc05241d188364d3c1f583e703b1049690680e1051e096409287070e121a9c29a8369034e06ac0e883eb07ce106c72a81d986c207ec04241d18b2a3554029893f0e12020c1f5841b07b21bbc1b086c7071a131c1da84750faa1f6c3fe873f018619e2092c125181e2f6c219836a824b1654906828f04b2038415386e90a1e0da42f981bd217e0be2070c63501c1047629f832c81c31a6c08e80e10d3a0a1c9068369253e06a40929235010a0a9c34d856d0b4a26240b9c5b1091d05b6a758103020a2ce2070c69d0d360382094d23f1dcd0496347869d0ada1acc81a8310823b1a7434d810da53e09fc03540ff9db23b5c19488f481fb3be41248f7481bf02244f840cd86ee0882032c03b280501360e292f6806303341f48f530d3600c40328ebf01fa0132066c69b070200c47a280651d7e00d406f82391e9e11440668f5307ae03f47a4828b0f963d0c39983da819b1a6c01880651d7e171406683f480630f8c1e98f4f1e921a6c01840659e8a0fb41f583d91ea63d3c7a485611dea019406fc69b00d501961298f431e4609a436a81d100ca08847028f3480630e04a5583e707ca088475f8f5308aa00c40b6806f00d608e49fd80df0e563d2c3e6953724fa129c00a910481fb10bc2fc40cd8ada0f4c06685f90b0a4cac7f485a4819b18d406683d71ea503367a28b1d0f821c742b686b31e1e23ec2d2869b0a2a16141c08f470a0a47347a58469097a57f2026c3d51e9218d42b686b31e1e07647a28b1d0f821f34037953705fa16a43e288330f961ccc38e8561006a0db467988fb0d36169428a806b0af21614356823910463d1c6fc945509b243bc1fd83f9009a47340a481c10e2a1c6c09286770199037e06f811c80c7104c03180ed00b1035e2b586ef021a03f406b84eb258a0044aa240fd81fa035e2b588b929ae035c29d80fe821b09ac48840ff8b0e13ac13f8b95258a48d435e801d00b60d9c9ac40fd84fe0c7c91a40d78b0e1aec2b5853913a5024618f82ec810f005c2a88514810b08440c8817303ba0244042808701ae151413f8bbd1c82030c39c874d01fa31d414f8c59063647d207ec21103ba064404280d70a8a024413f8bbd191e05cc720807901861cf4423873723d22d8c19283df255e133c07e8cc70cda066c37740fd8b96532a06bc19102e602140ee821107be01e407e825d032202140488325060a04a462c825d064a084400b810d00d20c5a043c08501220c940ee8191042201e42458087177a09fc2a285f701ae1ed4108819103ba02140438bbd04fe151403c817307be03f66de957d191d035e33a86830d023164aaf831b01dd021e2458091064a)) (q (ReplayFast.packedGroup 6 0x3d9a0a3c2b3253e0b6c16288f500523cda095c7e51e6d042692681fe81bf0a1406f80e10512042429a80050c6604cc035866d0dba1a446db81170dce079c11886c082130a2406f828502560d9caf78633000a27340848d71250208c41468158821317fc04c827b02120562095c12b01be001403086930cca19ac94f8111022e02e40f38eb6825719b406fc6350c66061400680df0c66051c1918319058d037e319815b0dde4fe4319944b050a0a2437489c30d6a1bbc0ad852329ae1b7c0e58147000a106417f840f025622ec0fd8545170a30cc5218c131862037c599412b86ce0a241428419002e18cc00a801d0256526c0ab89cd03f62e120adc633002e1ba435a86b702b5072e3198960828f18cc0a38185917256120a3c63303da045a085c0cf00d5028e1c98f3880d30b5415f8ef280ab10540ef83150a6a0a240ef8613004601a402a8a2702222eb454c891d12320c7421f8b81053e2e7202ac0690512008c0ef83151f6e122c0518b53142e1c5c6848054814701a40ef80230146297c5008185063a295414f8a3e814701a40ef82eb15c20c7490e8c210e6a0a7c14287ad18d64bbc5f740698512008c0ef8069021628045438a990112001431a80a28217077c18a831d02160a7c61286830c6a36da085c1df063a042c608814718dd042e0ef831d0512008c0e5810b1762051e31a89688217008c0ef8289063a072c18a8fb7091609845ab8ca114c62d0c0a380890072042a130c3150cda00320e5c06917022cc40e5800506963b020efd5e90512008c1308a2703be0442130c323000a08ec142862d113e270c19a85e283bf0c8c0118fb7091601a434180051d7e0a14316863501120e0c2079557172a0f1a0cbc117032d02be057920d04c2327c057807915c6126c1c0945103be0fbc1318ca300c6544a131c0af04c2327c57181df07de2d5403c871727924a2c1a781211519098664f8ae3015e0984651831d184619b4031904c84c32b8c03c81df16aa040c26f81c706f2205c8f4897b18da0984611829f06363142130c31d15c5077e29a80af864a098424581df16aa308c017831500f2008c5308ae3020a07b4651869f014a00b4af4806318a204842378139193e1d2474a80af0ffa327433d8c9684c309846118ae303be2d54017802304c6503c93295e900c64eec1ba8d7d125e2d3a131c079014a07b4651426183be2d54611802f00460734034826104c600b41378c6d02a24fc41438baf06a60184651428780f2094c19e805084df0d141a48027079a328a131cae3004601a40ef8b55039a01e4611810504c60c249d3898f02a644141378ee484c7077c5aa8ae304c201840118a6100f2308c08281df16aa0c546518353069257a40138c6d18a209fc35f812117e2085c131813884c32b8c011806903be2d5434e80791846041401788f5281e07b43c595e9040a54ba0efcc2304c20d1c636802f06aa328ca25869f184609841a8802706ce09fc5f88079020e058414381df1b363a1c76a81f306463142143cc2304c20d54651802f068e31b4a2592410e9606bca588dc115c609be03c84912862325a130c0791846041c0b08320849f18cc206887a847b00bcaa14237919e4bf4a7e892c82ab090c0aa404f939a096c0274235806a0df40418171046a009c12d95d11242266c2d483d51eb508d60418171006a0df41ea840f1eb656742d48921133508ce94f8f62845312c420d4227a656248203bc26b061601da112d29f2a5d0396072884c82e7123c0b984930a21088e0e381c9140106ee0a588f70375087675f8f23047a3bd210cc2b90f3a088416a82bf20b1085617494ab05cd0846017807c82cb159c0b2420987d64ada0fdd29f2a7107de1b3845883bb07747b795511eed077653f8b0283b3082478f41d1806a36fa0dccd050dad065e02b88f4830b13fc9be881723d21384a3282450f410026340800882f31ee47f44163805a483209ec047110901de03b813c8287158c0f7413d84a6176445a83ba824b0c0c1b38f1081ff05bc06240fda7de449c15440db9a4a15c422440d781463afa039c01700e6093c1d940a5820a0872036d327086e0ba2031c06d014a09fcaa78fb709160a1494f8369035606f429a920d00c6038417782cd01ae036c35788e302e209bc0e840db80da4834aa7853506d206f494f80a504fe0a147db848b01c2018c17782cd01ae35541d286e90d76238c38f817081af2e04013811114462e2c54a9461127a1c640cf842d02d64882052c06d06d206a403180e1014a3df46c086830b0e479400e80d705de18aa06bc06d06d206a40528f7d0b0e479400e927101c219f42458d81035606f4aa7920d00c61654029828f0d66522406b82ef059a0abc20d80db060242fc2f9889f06c20cd412d40db98863aec17c40a580da4a7caa780a5246a202a052c06d06d206acaa7920d002e0a24029841b014a15ac46f83b8814b01b403180e105de16540dc80e100c601b4aa78535253e48d414480a5059a096c09283eb132a0212052c289047248341778253014a2b647a240a5859a036c53f813d128e02940ee810324aa082411040db8f86036a036c32506461a8403180e10372005c011806d058e063c1b381f7010a286c0cb406d805e06e4070806d253e0c94350806301fe0f7480880fd17022a54208849d027a3b949d98f9881fb) (q (ReplayFast.packedGroup 6 0x1ce0178369035618cc2f483e9021a01cc08d8f8b05fe0e741454073836e18cc2f78073045106de08681b700be09642f78633060109661ce840505f908a601782d0821b0434017929f094a01aa086d29f0bda12940b98633005e0dfa06dc02f05d2017e06d802f00be177c2f682ab00c61a9202fc341005e196494f804f07d2043402f80db0ae24a7c34d802f292a08a408b821913ae26ea114c0db04b20434a8891530eb1036e086863301b600bc0db832d075618cc017810d0d5e06dc19682292b3e2a4a11dc633005e066a0dbc32f021a149c017836880fb01f411d410d821a15ac3198053005e35540db410d866e014e017929f06660f9401780530ae218cc4d18993253e038429a810d067a0ebc20283f0867b34a40cb410d8c660d041454053867a014c15685432a0218cc01794890d55014e029801d067a07fc017810c80a70d8c12a802f253e550c19e8633005e014c07088ed19e10d8e017942300d50d06017920c867b259c19a8633005e0cc42f6833d0d663df498881af035206d4438898d05fd0cf619a8337805e1aaa19ac0e127cd0cce2f7806a866300bc1bd432f8c660a2a196c63310f10ca64d093be84ef30dc03c8b3318663a9c13b43178c66036a189c86903321d7a188c3d705010ae62c884ab057200aa127c19f27b108a630780bb0451033691e80cd041e113201bc95312c5008e01180368453008c1274223804608a208ec023044501ce0118072802f005c08e419180460642185c023070502160118084836f005c0db43078046005c1dc40f9804603e20cdc0230335035601180d4860b008c48a43038046526a180c023076500f6011803c822b008c08a42ff804621ea087c017021d0bf600b846c84af005c12b42f9802e225a17bc0170efd0bd600b861c85e7008c29242ed804610ea16dc023118502d600b80b485b3008c49f42d3804638ba162c0231c550b0e0118d84857f005c66f42b9802e241a15bc02312190ac600b8622855f005c2d742ab802e151a154c0170a7d0a9e00b84ba8537008c6e5428f80461c4a146c02311010a2e011841a850f008c502427b8046283213bc023148509be0118a4c84c7008c51f4261804628f211ac023148908c60118a48844f008c4ff420b804628b2103c023144507ee01189fa83d7008c52d41e7804628d20efc0231425076e0118a2e83b3008c51d41d7804628da0e9c023140507460118a0e8397008c50041bb8046293a0d6c023144d06160118a3082b7008c52f4159804629ca0abc0231481052e0118a4a828f008c4fe414380462852095c023141503de0118a1e81c7008c4fc40dd8046285a068c02314a5025e0118a7c811f008c51c408b8046291a03fc0231411013eaa180e11eaa0764784403b8b7610341e84007800e3d5c01083e51ec900860128ec100763d8403185c51dee2be4a97802100fe23d402782c304d6049479b407f800e3d5c77b83d31eb600ec7b080251d82018c57c8021028e3d7c159952f0b8a05c42d486db1eba10f4a0e87e30f9a1c94418879f10ba3cdc0718f66807700ec003cef7004a001c038c17104221c9a003c37d004a018c57c952f005e01c400383f5044e018c0128ec1005e3d9401a8233133614bc2cf400780c62be40178f65004254bc0128ec10466001c79295d104d63d641858367024a052c79b82c505863d9c47a869f1ebe121c1cf83ac80e30094760806315f200bc7b280212a5e00d4119855b00e2185c003859d1e4a0e1413587c10f961f143e687331066049479b83d5058a0b0c7ad806f27f6515487780972a6d01c60178234804b01c40178f65000a018c01180171dee54bc010854b004a0acc0f58f2500fe022c47a82db05863d9c79b86930c9a0c0c0e982070ce5022e0178f650b56018c1ec8f5b07d60f9c7b08f5729fe220c43584a709521b3c7ae93d11ecd01fe031802105663bdc038869f1ece0b6c16288f5005a010c09540719dee023c7a1403b87c63d5a003c557048a020c2e282170c2616742cc8023000e03e412d825d123a462a003c61519f201c432186170c82022c3ca86451eba16541228ef7000e082c15982c3007623d436d8f5680e318dc01186130b2a020c2e282171e6e2be4a97800701f20c0c15982710985012e1b69261163900ee2ab859d0c2a2c740e888550c0d008677b8af92a5e00bc7b28007004a008412e826b1e4a16ac4228ec107ce281c01d8f56804300bc7b2802504663bdc2ae927100423b048e0876d106646fc7ad83d312422d4201bc02f02ae03e2010d271004200bc7b2802507ce2d42010cf5907ce0082012c02f02e201dc4e7400795f200bc7b282331dee082c2ae952f15ee008c309859d0c2a185c2cc815b11c63c940ac802504ba09cc01b807100fe012c0ed80071eb60db41e98f5680ff00bc7b286170c2a157467c807f0d5a24d47b386e90c7203444b8800680e3008c39a80c304fe288a025c6410c7e3cdc07b8f5c806f0c9457c40078b56075c41187690ed61e140038142804b008c0178f651dee056c0ac8ec11e4a238c9388f5906ce049479b832506de075c19181ff12ea288402581ad0d5a23d401b80dd03de1dac38e871b07320e5c038802524ae2f4a0adc26b06160d9c19189752ac623da0acc0830b8a3c9407c825d1089055e135830b063e0d9c13b95630375051e94f81470d3e) (ReplayFast.packedGroup 6 0x3943e185d11e460b5c30988eb009d010e0308ef5000e092402180871e9e0df422e8451088a01147aa83811e9600c43cb80ed243e02843fa92da810f0fac04583d51e920df42e280871eaa115c1c08ebf1dea014c2048fe907ee088a045c3eb010e3d5475f8e7d0f8a0f544198f490b5227a4003408786fa19641f58ef500a6013a030c37d1dea0184124800680c33bd41108f4500c2014c9d9804e80c33bd47a2822107d63d3c22f808b0f8501167a280870062550c030845f08a2111411083811e96010c4a7864b02d205fc98588ad0089022e16a8006810f3d147aa8ec708c6117411094411e9d01861f58f4e80af0b5c00340539d7e014c031824b1e8a00d42b08c0b070a4b6c3e582b30e661eec00382d70d0e0b547aa8f35044203ac759832700ae4fec1ae8f490daa0f547a74057856652c2029c5c51d7e26f47a28ef500a63c8c01a85612ba2001c02b85cf237214bc7aa80311ea2487c2cf40579e8a20dc41c87c90ee637148e585f9243e1a6c7aa4053806a15840868aff047e058415981070711011607a8657021d005e55f8006801f1ce439a87a523de086a006c00b001e005c006819b00c6247a00bc325001f002c11d86e9001e018c9dd400f80c6002c11d88cd0632110c37786e912360d9c06f81170dbe030435b86bb29ae0a2c1f18085058e4a7c003953903ee0bc4447915905b2249c4958f8302aa028a005c0e100ae003c33680532a12015c007800b244a06da005c66500164ba400a84390cd60114007805710b608f494f82050cda018400b81291d6e031200bc693001e19b402b8053261a4f9c9f5885b047a037c145801719ce23fc0b9400b801e19b402b80530cd61bb417b8057001e216c11e80df253e0814005805102e6348407886890515015e11e929f001e19ac33680610d221a7c0458c73172a35e4378920d035206ac0438cfd0816555c3ac83d31f46063c10c80571242250407f89e080af08f4045869f0d222e54906866b1af2021c67e95571f4619b4639800f0de206a43ac818f04324a7c030805718422cc4a7d8ee6810f1a7c906808681171c2400781b6810f037c145401989460a2a007c6650cd61b8c00780190172021c44f83bb126a0ef433f8e37249627d200cc6e300320aa428a83e3001e0ef43368061032e4a7ca7f401989f60a2a007c08b012600643368061022e023410281050cca19ac00782a70cda0c74110869f06460d9c0798ce68127022c00c86650cd6023405c800f054e17cc26782050cda018432c86c901260adc071814703a609ec1a380b309f604ac16d851b0e32545440a82fb23de1fa498285bf07f9024e27d80190cca19ac046800f099e01840498a8f150207240de409380321994335808d0172003c153809315d62abc1c38aec81270704332866b011a02e400c84cf015a024c58292630a35024e332866b011a00640078093156a1c646844093811607041a380ad0dc608149c78adb296e031c5688735064647bc1b4920b034e4cf2045c6650cd6023405c800f040a19b4030808b1506089c5638aa709f64e3c562408b8cca19ac04680b9001e19b4030808b16762c8c04984fb1671024e33680610286133c437408b803219b4332866b011a02e400782a70be61c3426782050cb2040c0df816d0296055c0ed8365016613ec118851b0e32206440a8e0f10021fec402838d08ca107427a808b277a024c08f8489046905b627d81bf00321994335808d0172003c267866d02da310c5ed81bda5e2146a0b6c08d0cd61994153866d040a003c2f984cf01362f645fb89652672303439a832323de0da442a81a903e23df20a4c14316762c8c4b28b2c803313ec00c40f381e60ab494383031ab90066046848b0cca19ac00780b902e621e43328063011a19ac007870d0d5202e41538367029200640b6809f012a13d406a82be82db1b9412d41498cca1c342c484f528f1023637182050cda01841dd8935077a1a04906811702920e04110808d020e08aa0a4c4f50dc624d41b481bd0cda018408b80df241a19ac1dd82ab0d020ef444f86e5099e0814ab7820d048a023412a8149187a05b4a878c38829307841168149083e2b0411a8c3b0206108a116cac3011630fc08180890e320c4a0f0c34b0472045c89a90270486078415b8a910206434c6958abb045a034a12acb2d166a2cdc59c8e450a35091616582c906a23fac115cded091a126c545420d8cda018408b86e3126a48341dd86810cfe14541de889f0cca19ac10682cb05920ad47f587ed045609fc1008e3c841b55bc3368061022e037c2678205048a09fc100808d041a05b415b899910de2a42106d031041a3fea122c1171712530c3f6950f170d08f63368061022d08a64f2887c840b037c04240178cd6005a018c69d006106de0a686ec836b094c2ec41698352114a0a6c34100e504be8f0814d00e5046e11c89b4821b09140b440db85760d0a039c063025e4a7c0db823d0bda036c08d8073021a18cc01783e907ae0a2c4dd8311057204c49cd838b060d04be06d8073005e0c5c4a840db821a18cc1148131066209542ef85ed025e038406d88df05e904be94f810d045204c409781b50c6608f410285910b160bfa114c10d04525664243868505620cc2114c633005e08a446f86aa81b701cc47080da84530434340802f01c21aa208dd589036d)))) (q (q (ReplayFast.packedGroup 6 0x4a3c40a88050e3202749428309182a304c044814503e902762ca8073281e48e4af4811a811330440cf8aba80cb00ec2e58041004a1c640398065031a03ec044809d256a091c84e409d804a093c60f4089804a01cc7ed8c1f24424f62032c03b0b9600940e480831a5e4c9460f403b821a0104039815309ee0f24963803b013a4c2c028c1cd1a0100ee27b815300760632020c02500822cf402884dd0265014659e85cb0f4e16745984041804a0224753804118821354697404180a2009475380890e320f240208c19256e133c1898297026501060128ea7069601049594051804a3a9c0448719185a02b43af804189be30da01dc4c70db60fd2012d29f004a08e461080d10b3a08c4039827f00c62f6411985f70076020c05585f71f3e03e478282172382482c3b7879323de1edc39e883d018e45b40b3835e80770344610859d00e63e7c11c823101863b3439e83d907ce211c7828f871ee645b40324025984203442ce80731716018c119929f1f3e0924782400984ba0072002d20d018200bc1928323023e002442d929f0d3e128c34c86a1081a00ec0d2805101961eac00283e701b2009405b80411a5100161638eb702e20444541827f0009014606581168077103442d869f005e075402880d502c620ac01d8129008e3ac206ac1d513c6064c1f3843511a1014694f81d5022e03644e4815f01a9002606084ef064a0024028840d01fa1a040a580632939052e340957b018239d4339864b04ad014625193f8801313bc27e929f064a045c08f852307c601440ee80092add04fe8aa8375125d04ee0e885cb020d040e02685cb015d0106291804081fb0e8445495eb0f164eea026cae502063284af3803303f202bc026832318a62594120404d809a122c0818ca110b600cc5d88103194207e41928323184a314c090935b09fa2d5a026c03301fa31bc0818ca1009a054409d8163074d04ee081842719410136192929f000e309401781f9015e2d5c6c983510e921d3c5d891ef0e7609fc5f9804d2416020c4b940fd80660c9494f8c93184a00cc082813f0e921e8c1918c25064e040c6508c53052653bc64c84a301fa3cf2081cae5015e07e40e48dc328c20ca440c819d0e9a04ec6498103020a2d5cac48c24829308e400e413d815e056c9058bee800b00140a44133800a09da00cc0050031008e0028022815f00140574129800a088a093c0050865047e0028190810b00140424079800a01e207cc00501f1035600280d4804f0014013403d800a00f200fc005003d04760028892821f0014667410d800a0a2a083c00504f503fe0028b3a81ef00140f540f5800a2f6a079c005156d03c60028b7081df001463140ed800a0562072c0050295037e00280f681b7001456340d1800a310a062c00515f902e60028ad2816700140684097800a025a047c005011d029e0028bea814700146234093800a2caa048c0051681022e0028be080fb0014630406d800a2c2202dc00519b1015e0028c6680ab0014602401d800a21e200dc0ab014e3982009c08b2aa9001620a80050c66037c0098315064a0c8c94f8063081e0a14144811b05e601b4003805706aa0154088959d0f7a006c00e4057979e01f45524055aa5e0d5402d401b802618b41448063253e0c8c192831501be1054002863307c6001c08d818d05e652ac4978abe802718d41448535050a34d40c3929f01be1054002863300364ba4008801328b20f8c7dd830d1375006e94f853500d60a1469a81870d22103c04880df082a001431980550c5a068c13c8fbb061a12944dd801b1f4612e40a74055a53e001429a82851a6a024406f84150c66024c02b8fbb00aa1ef2049c06b022e122c54d830a812304cc0bc401b83fe0804008853725d2006a046cabf0d3e352202dc6332aaa54bc0028799049a550c30986d12272021c1ea83e30d3e421c0fe955902ee1c3c0ca8f86803b00143198613210e07f4495896f021a249a00dc8ab000a18cc10081ff0a82004400d801d00b60be416e8b0d0871022e36880879e122b347d0407d8506082c09a83c116fa2e6c37986f5024203ba036cbad035a2e4454c8b79023a018609080ab001e031a02bc0050c6626c2029c9a9012100de01b827c808b2274acd404394d6278201ac3d9041100ce94f803180623d1401983e51ea500ce77a85c500623d146d180431d7e00cc01a8007008a088409e83e307a63cd47a78f49057a505a022c0311e8a011400380311e8a09a41e98f48808b0f8c7a74035806a049c7aa80431d7e00cc2e28da300623d141f183d3159e500c7a4403580623d140238f5527da00d40038f5100863afc2e28da319b61db441980311e8a158c36883d3231e3d22021c03107ce3d1201ac2b322fe036a018c0431ea60fa40188f5500863d4c7a7845d006a0acc1f68ef500fa1f0a01ac0350086017c7a94035808608ec7a9403180863d4c1f680451dea0acc0188f5100863d4c03980351e9e014c96d953b047209e410e405387620efa01ac045006a010c7a9807308be1144222822107023d2c251806c808b010c7a9800b00bd00d601a8f4f00860fa47a94035806a010c1f68f52806b010c7a9821100623d442ad8ebf22be1f2c3998035000e33b4791404386fa010c0438f4f0b8a3bd44de8053009e117402b87c28087021c7a78ef5153a001c12486d50086) (ReplayFast.packedGroup 6 0x2acca9a8aaa813b02240798005156a13843d3859d155902660e6815102f625d4aaa82e505da2312047c08915562f9418e83c0811300140eb801d001a076404780630111023e27084d303be218c0f34089800a075c033808f011237542ce81848113008400281d700ce02240478719078620643eb801d047218542fa929f030a3e6c24f88d3076e0f8c1ea83eb071a3b246dd8ecc8113023c00281d70e320f0c40d884329960612043d589000102060ff81090df2010a03dcc0306aa2ca2033c1c9038e008202fc4e10136151201dc03b0a8900fe24d8544805b00b4291803f002a1294031800d2b3e14d41718503235a011e086954307920a02016c3250029004e009952e802b00b4291802d022e0054252847d11ae101c086402d805a005403d804700e600dc0508116808f045c060807b00be0192016c015295214dc016940f162500b600a8047021a101c4ad81cd022d005608b801507ce1b6c9cc80e901ce1d6427e81cf0315005603d80150a6a00bc016806707ea170c0408760802b4a7c0008015010e038434f82c0810f018c785401580c6109429a8015005e07b4026940f01d607a494f8001010a196c043401580f6022400a80990a4601dc94f8001094a04c42308b4e8133060c03d807700ce05f40c088d704da13f43ac82371bce194c19f4089a616046407385230eb101ee24186990d3e018c08b882b253e00044668007157e06cc210407584d6550a038cad71f45016649d8f4480a3008424a80ec806f10040864019877a017467e82ae80074a7c01b8071029a08e401a801911c61c7c04c807b162e000a01bc14d02e201d4044809d0472001401b8035039a14d404283eb003a01440c48fb100b102760068239013a0004192806a813b08e41a9834506a200dc5a4408987ce01c203ac14d00ea0f9c0b8407580ea018ca7f40518096014203bc2e921be000203ac00d253e040c0a6804b00c65552028c84b0219012e025805107fd014e1388d9480a308e4135801c8097012c01780770afa238a025c239003216b42be920d00e6238a021c2e704320002001c07f06ce000c02980008033006401ac94f005a14d200cc01d00320fac10f401980c6012c16180cf0086006401a83eb07da10340288af11e3226ec191915a80a3238c06495552a5e3c640818249023a01162ce8f04803300dc02182c300320e8a021c037019e012c1f3808300a2010c022804d015e001c182835716960a940e28a868087020c025811100862ec40d68ba5271a00145d64043806e0f9c06780690d4231f44908941000205bc1f5831f00850116034802f0d420112034d20d0219014630780bb06c100de028815100ea24cc03581a7035e0b140ae8037067241c419280010b4224d4163403780a2054403a893300d606c400e80370e1209f4a86832322b60d84086403780a201d400e81b102a20b0c499806b006e183ca86810c80a3022419280b100a2022419280b100020c8c002808305a6033c04e801d06ce06d403183c504da003409682032bc61964051952f03ca01a476940a382222bc40518aa1153e4a4c55240a3804e0cac1058d2f179d027619280010646018c19d88e50405022629a810a80ff0b34177800080971aec2154025853e0002010c04b03f6022413f8107028e17dc012802101c6072c2ce948a804b009403f802101c6135426d812b01820742025c107000a04ac01080e3086200340e84025800a009401080e30256012c0fd810708620742025c04b01130014095404b820e00940e8827f028e0084071937d1036210c5b781ca80834df440b883b23d220543d684e10d620d3c3aa8e9d12f6488c2578000804b1ae427a81b68043008422181d080430084423881d000a041c0958719004a146426e8286804b001414d812a80431b240e58107004207ec09d94ca8043072c002812b020e09fc5b78146800300140008084803f489407088ec8003000400f80410222009401087190a6a57a454a83151b3e2dfa020c0410002012c13f8b22809709fc0258041004200940ed8aa7251e126c40d873b004a008438c9339033a14d418a92e080cb02840e6937313163ac4023827f09da096a025c001004a133c26e84d100ca02240258b3c80cb009426884dd0002007c088809d171d0106000801f004a010426784d100ca0224088809d825e2e22044c1b70d72110459b4065804a010426e8001003e2cf45c7804b90c6135a020c0210002009438c8041028614d411395e9062a126ca3882608083008443780248003003401284df008200842fb81c3240a206c421881723d220643fd881d02c21c64032828d04de045c11382b710e6187c24d825111ea166c2cc85c70d9a1b44000846505f618fc025830f02e9019601284df008208a40104041808209fc00f8207004a008426f809b15290106010802509be076c04d8aa680770de424d92de8043039400f8027004202ac13f80f48043009400680a30e2e036c07281c9018e1cec40d86c300f1003e090800e803f007c0728025001a028c06d82eb01fe57a40938135015d007e00680410076009411c801f04de1c645649221049a4a7c0104041801a00ec02680730b3a018c94f8f9e80770094364803b04c6089c2e5871904be206c42194ca8077172c0208025039200ec03284cf07d64ad450881b90f4e0d3437e81cd004a)) (q (ReplayFast.packedGroup 6 0x45c00840178472002c94f8017003e0acc03b825b042a19640708ea1210e07bc3b787b700ea0084027927125b60ebc33385350bc6015200cd29f01ae0064018401f802e004e0098000802f0c9401180170002096c10b827f062a002c01d80050bc6007c627813d007a2b840f9878f057a0a72011c3250002005c005929f00c600f415e808d1e7e0ec479c40178002002c94f801729560042009d29f000e0b24018401180164a7c00382d5057a3b62005c0110c9a004c005401180260044014801300020a5401e400b8022002c951401380260f9c008401380260c949068073003a09741598063253e550c06b82790059004e1598063253e08e413f814d00820b7c1708023229205940f7803d006e004c3cc876f02d63a42020c14d04b609fc02080110aea193494f80632a8649c4906836903560124a04890f053e2882024c10d054e102a020c063253e09fc0c39542805b00cc00cd29f041e3cbc4228f9e8023018c008814d00964a7c1d4401180224a7c00c802d00020d9c01e804100924554497827317a9012600082d5052a014c01b40418646006201ed29f000d00de94f8056805b0c9400cd29f008201ac00c801500910066020920d253e009c00882b3005a0b8c010953b04d60064470915b25b6167401e844d010900660088041005a0b8c94f953b04e609c4016920d00d6129408680850a6a19bc038847500320332016c2b3241a01cc843929f00d60bbc01a802d1d4207bc3b88731004254ec57c89bb01ae09ac67692db006e249a020c27f00230104008802f00b203ac02e80bf042603e202ec0410022016400a93e7027d01660318011024a0104000929f044a0b5402bc8271dd1010619280118a6a0104008801500ae0cd48aa40578082004403180150d550046031805700824a7ca9d81ff0022546202bc04105c6018c4664041a53e01fc32680e100920104906805710a604dc0b94057a53e01fc070814900920acc0a6908702261dbc3db8055a41a0acc0a480e1253e0084a9d8af922b6558c10080810b1e0c9c1ad8359010a0ef496d91d109c601744f04049a53e0004167822105aa2be2020c07f01c2193494f82a1003a4834a9d927127ce01fc94f8049094a01a43378fa3016a023a010d29f00b1007e033803b001e0084267801f0bee481440c88150e9a47bc18a803b0a2e01cc07c821704ce06740a0849b0109008628b807307ea00ec00785f700ce00840288041102a481407c807328124c340bd8115064a0c8c6f140418076003c2fb851700e600848f7804104c901467d3915c8043145c039800f0076019c010915d0e6a47bc020920a8043003c00f803b03e6094419181ba803f00ec0338021015652640078021007602ac28b807324163a8c10b801d01f2008401d806725e200341918ad526fa0284542400f801e01545b0400f80aa145c00f80550a2e003c0008325021e0e02007c00f00aa00ec019800d00da031428b832301721fac3d4881d021e019ca408078801f015428b800f00a203b4006801f0246025c1c0832500be0002007c055003a00ec0338517001a007c0198323001d007e18a801f00c6112c9f38201021e410a007d15d0e76206c0078057278a4df403e88630121015602a806100ca09d4006803b253e02bc24f803306ce2b2c78b81f3016604d402b40658d020c5403186a880c3015401d806700f202bc006806500c20c6c059805701561c5c67b4061801a00ec01983250d3e000400a80a5012e018402b406580ce01540578065001a0c8c04b91ad262200cc29a829124e20c7406f853d1f4600043d780f680cb00ec8ae80ab19ee1cd437a91ef0646188202fc46f00f10156057803b004202ac03380c70e76206c006806d19ae1482020c21701f100fe13f803a80330434202801880770014006803b1806015438c8ab9008200cc1918be3007e51c2020c00d00762ae418a831b063a2f8c04980008077017c0798089000a2ad42a284dd251e20643fd80670076007400680631a5e01ec03283150a6a2a040208aab1d0e001c368816b08ca107455684670b3a140c7cd406580be001455a80f30112151426e928f00f61c140cc8d2f010620543d68033064a0d9c19180011552078c555806501f64a14069407b99ae2ab2032c033064a000432d807b00be019203dc69f002a2552032c0f300c64a7c556859d1f29017e02f8033064a00042a2810500ca1c5c26e8d8e80cb022402f8033064a00042a2810506460d9c00e800d000a01cc0318bdf00f6048443180a100ca04e460087490f5a0a645f48151118a25d4147802d2ab212745f7407b800201ec594405f8112001418a831b063a14d4000809301162c9402f8bde81270da40d581a9000a018c46693e70546178c7be866f054249c43ac8439021a023e1538ad680770014039806300760c8c019929f0fb100ee047809d001a001401d8bdf16520c6c0198325000201ee03d8101064100ee047809d0e2e00ec045809306364c5c2a2403b811e022404e81c5003a08e4002807300c600ec270937d0082026c0dc92a51a5e1c1440c86590dfa06743a6929506aa1d140008139064a061c57d403b964a048418d803a811f0034002807300c6073429a95890646000404c822f21760d240538be90e2a023a04ec00500e600740318ab500ce027454085352b12218c19180010132) (q (ReplayFast.packedGroup 4 0x550c57c81f1002217dc010804d06aa03740098a868043167400c4001a53e00b40068087241a00fc0319543021a0da440f80230356008400082a715ae00ac28189ba805b00bc014c063000d008e12e81868003199c00040218cde000200fc2730075002e0058ef0803b09ac01d401980163c1200bc00b1df9003e0058efa800f4a7c006800b000e00641b380050646000c782859d004e09fc01d8479001e3bbc0f980ee800f00340058019002e000c0028007008a0046008802704fe003a00cc00d001602bc00b804d003e00141918019003a3c1a00cc00b002e0064026801f064600141b380cb02f644e4117827f175a2eac2698f02803f002c081835320f900660068003064600640268005015e005c00a801d8b92002c1f5810d07c60f541408efd2a5e1e6477c806f06aa37e200cc0050072002c781401580163c1a009c1c500a1004602d835501e1002e0a6800b253e004400e825d002601ac0218077006a005432c80e10566013c1358018802f0c940004013864a00040f28011007a0014000800b253e2f0c04640118472002c94f801704a6025404f8011008601dc32c80e12956004c1598af90042013c96d800d003e48344c985e3008e325200fc2b307e61dac8be800b253e09740d0915b072624ac05e892680230c9400b80010142) (ReplayFast.packedGroup 3 0xc016920d000a01cc014800100660c740068022800b00040398063000e14d401c835500790006016920d0006018c01b800900024a7caa1801d004e008403980052a86009c01087190916006400a83291a12002c054801b0e521e0c00b87d32656204c0074009801a0044013802b0e2a000494f80312a860c6c00f8013119a00940438659077a00d40178039010a1ab4452400180020022013c001004d00e60008110806f00041bd403580023de2017c0011bdd00ae0008bce80470004552401380022e5a008c001154100160d6800180024a7c01682390a6a0034002803f00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33028 : (runProg 6 (evenMask 217) (s33028,get4 s33028 0) p33028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7096 u94 94),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R (R Z4741 u76 76) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2004 104),Z5499,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2837 127),Z6440,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3993,(R Z7251 u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1211 88),(R Z4906 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2236,Z5702,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6620,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z471,Z4176,(R Z7693 u94 94),Z471⟩,⟨Z1366,(R Z5047 u76 76),Z1366,Z1366⟩,⟨(R u102 Z2394 102),(R Z5992 u4 4),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R (R Z6759 u4 4) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4454,Z710,Z710⟩,⟨(R Z1733 u38 38),(R Z5330 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2621 113),Z6156,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R Z6854 u4 4),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,Z7135,(R u65 Z27 65)⟩,⟨Z1045,Z4767,Z1045,Z1045⟩,⟨Z2095,(R Z5547 u100 100),Z2095,Z2095⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6495 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z293 102),Z4038,(R Z7290 u82 82),(R u102 Z293 102)⟩,⟨Z1264,(R Z4948 u76 76),Z1264,Z1264⟩,⟨(R Z2263 u60 60),(R Z5785 u100 100),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3117 124),Z6684,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4282,Z7762,(R u15 Z518 15)⟩,⟨(R u124 Z1424 124),Z5087,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2479 u40 40),(R Z6028 u4 4),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3321,(R Z6780 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z737 15),Z4504,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),Z5359,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u124 Z2678 124),(R Z6199 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3566,(R Z6882 u4 4),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R (R Z7177 u82 82) u94 94),(R u65 Z65 65)⟩,⟨Z1084,Z4818,Z1084,Z1084⟩,⟨Z2139,Z5580,Z2139,Z2139⟩,⟨(R u49 Z2927 49),Z6536,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4092 u76 76),Z7394,(R (R Z375 u4 4) u40 40)⟩,⟨Z1295,(R Z4973 u76 76),Z1295,Z1295⟩,⟨Z2340,(R Z5844 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z6720 u4 4) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4318,Z7845,(R Z590 u4 4)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5124,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z6817 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4634,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5402 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z6931,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3878,(R Z7223 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R Z4865 u100 100),Z1142,Z1142⟩,⟨Z2155,Z5644,Z2155,Z2155⟩,⟨(R Z2989 u60 60),Z6580,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4136,(R Z7583 u94 94),(R u1 Z421 1)⟩,⟨Z1318,(R (R Z5017 u76 76) u100 100),Z1318,Z1318⟩,⟨Z2364,(R Z5959 u4 4),Z2364,Z2364⟩,⟨Z3208,(R Z6739 u4 4),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6112,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R (R Z6835 u4 4) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4680,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),Z5440,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2790,Z6311,Z2790,Z2790⟩,⟨Z3665,(R Z7040 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,Z7106,(R u1 Z8 1)⟩,⟨(R u20 Z972 20),(R Z4746 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z2013 104),(R Z5514 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2847 127),Z6455,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z4000,(R Z7256 u82 82),Z261⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4914 u76 76) u106 106),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2241,(R Z5764 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z6655,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4188,(R Z7725 u94 94),Z481⟩,⟨Z1375,(R Z5055 u76 76),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6000 u4 4),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6763 u4 4) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4466,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1737 u38 38),Z5335,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),Z6164,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,(R Z6869 u4 4),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7159,(R u65 Z31 65)⟩,⟨Z1051,(R Z4792 u106 106),Z1051,Z1051⟩,⟨Z2105,Z5560,Z2105,Z2105⟩,⟨(R u104 Z2891 104),(R Z6503 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4050 u76 76),Z7306,(R u15 Z305 15)⟩,⟨Z1282,(R Z4953 u76 76),Z1282,Z1282⟩,⟨Z2300,(R Z5819 u106 106),Z2300,Z2300⟩,⟨(R (R u124 Z3122 124) u128 128),Z6695,(R (R u124 Z3122 124) u128 128),(R (R u124 Z3122 124) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4287 u106 106),Z7767,(R u79 Z550 79)⟩,⟨Z1452,Z5098,Z1452,Z1452⟩,⟨(R Z2503 u128 128),(R Z6036 u82 82),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3326,(R Z6784 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4564 u100 100) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z5376 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6211 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z6902 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3832,(R Z7190 u82 82),(R Z87 u82 82)⟩,⟨Z1094,Z4822,Z1094,Z1094⟩,⟨Z2143,(R Z5591 u106 106),Z2143,Z2143⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4100 u76 76),(R Z7435 u94 94),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1299,(R Z4978 u76 76),Z1299,Z1299⟩,⟨Z2344,(R Z5851 u106 106),Z2344,Z2344⟩,⟨Z3177,(R Z6726 u4 4),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R Z4342 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z6821 u4 4),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),Z4646,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5409,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6256,Z2764,Z2764⟩,⟨Z3639,Z6942,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3884,(R Z7229 u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R Z4883 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z5665 u100 100) u106 106),Z2189,Z2189⟩,⟨Z2998,Z6591,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),(R Z4150 u100 100),Z7623,(R u65 Z437 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5031 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2372 u38 38),(R Z5967 u4 4),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z6745 u4 4),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z686,Z4408,Z686,Z686⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5179,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R u49 Z2551 49),(R Z6128 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z6839 u4 4),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z877 20),Z4696,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5450,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2796 102),Z6335,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3680,(R Z7047 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R Z7118 u94 94),(R u65 Z19 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4752,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5522 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2855,Z6464,Z2855,Z2855⟩⟩,⟨⟨Z281,(R Z4012 u100 100),(R Z7281 u82 82),Z281⟩,⟨Z1235,(R Z4918 u76 76),Z1235,Z1235⟩,⟨Z2246,(R (R Z5771 u100 100) u106 106),Z2246,Z2246⟩,⟨(R u124 Z3100 124),Z6664,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z502,Z4260,Z7738,Z502⟩,⟨(R Z1392 u95 95),Z5076,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6012 u4 4),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6768 u4 4) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5342 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6175 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R Z6873 u4 4),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7164,(R u1 Z40 1)⟩,⟨Z1071,(R Z4803 u100 100),Z1071,Z1071⟩,⟨Z2122,(R Z5567 u106 106),Z2122,Z2122⟩,⟨(R u88 Z2898 88),(R Z6515 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4062 u76 76),(R Z7345 u94 94),(R u15 Z318 15)⟩,⟨Z1287,(R (R Z4959 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2313,Z5824,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6704,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4298,Z7791,(R u79 Z557 79)⟩,⟨Z1471,(R Z5105 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z6791 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4574 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1832,(R Z5381 u100 100),Z1832,Z1832⟩,⟨Z2724,(R Z6219 u82 82),Z2724,Z2724⟩,⟨Z3593,(R Z6907 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7196 u82 82),(R u65 Z116 65)⟩,⟨(R Z1102 u24 24),(R Z4831 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2147,(R Z5614 u100 100),Z2147,Z2147⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4110 u76 76),(R Z7442 u94 94),(R u104 Z392 104)⟩,⟨Z1303,(R Z4987 u76 76),Z1303,Z1303⟩,⟨Z2349,Z5859,Z2349,Z2349⟩,⟨Z3195,(R Z6730 u4 4),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4356,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z5152 u100 100),Z1517,Z1517⟩,⟨(R u113 Z2538 113),Z6088,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z6826 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4654 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1923,Z5416,Z1923,Z1923⟩,⟨(R Z2777 u38 38),Z6272,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3645,(R Z6987 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3934 u100 100),(R (R Z7238 u82 82) u94 94),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R Z4888 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,Z5683,Z2212,Z2212⟩,⟨Z3009,Z6600,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),(R Z7638 u94 94),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5037 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2377,(R Z5980 u4 4),Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R (R Z6749 u4 4) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4419,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5187,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6136,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R Z6844 u4 4),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4718,Z917,Z917⟩,⟨(R u102 Z1968 102),(R Z5470 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2801,Z6411,Z2801,Z2801⟩,⟨Z3697,(R Z7052 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7131,(R u65 Z23 65)⟩,⟨Z1025,(R Z4761 u106 106),Z1025,Z1025⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5531,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2880 u40 40),Z6484,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z288 102),Z4028,(R Z7285 u82 82),(R u102 Z288 102)⟩,⟨Z1248,(R (R Z4942 u76 76) u100 100),Z1248,Z1248⟩,⟨Z2253,(R Z5778 u100 100),Z2253,Z2253⟩,⟨(R u124 Z3107 124),Z6675,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4273 u100 100),Z7756,(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,Z5082,Z1397,Z1397⟩,⟨(R Z2475 u40 40),(R Z6020 u4 4),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3272 63),(R Z6775 u4 4),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4490,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z5349,Z1789,Z1789⟩,⟨(R u20 Z2654 20),(R (R Z6191 u82 82) u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3557,(R Z6877 u4 4),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,Z7169,(R u1 Z44 1)⟩,⟨Z1076,Z4810,Z1076,Z1076⟩,⟨(R Z2134 u106 106),Z5573,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2917 49),(R Z6524 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4072 u76 76),Z7358,(R u79 Z344 79)⟩,⟨Z1291,(R Z4965 u76 76),Z1291,Z1291⟩,⟨Z2327,(R Z5839 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R (R Z6714 u4 4) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4310,Z7837,(R Z586 u4 4)⟩,⟨Z1493,Z5111,Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6060 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z6808 u4 4),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),(R Z4588 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5397 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6227 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3603,(R Z6916 u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7215 u82 82),(R u65 Z127 65)⟩,⟨(R u88 Z1118 88),Z4845,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2151,(R Z5634 u106 106),Z2151,Z2151⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4126,Z7484,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1307,(R (R Z4995 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2355,Z5870,Z2355,Z2355⟩,⟨Z3200,(R Z6735 u4 4),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4372,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u32 32),(R Z5165 u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2543 49),Z6100,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R (R Z6830 u4 4) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5427,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2782 102),Z6283,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3658,Z7029,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R (R Z7244 u82 82) u94 94),(R u65 Z227 65)⟩,⟨Z1168,Z4898,Z1168,Z1168⟩,⟨Z2219,(R Z5692 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3036 63),Z6612,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4170,Z7648,Z455⟩,⟨Z1357,(R Z5042 u76 76),Z1357,Z1357⟩,⟨Z2384,(R (R Z5985 u4 4) u94 94),Z2384,Z2384⟩,⟨(R u63 Z3236 63),(R (R Z6754 u4 4) u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z695,(R Z4432 u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6148,Z2594,Z2594⟩,⟨Z3512,(R Z6848 u4 4),Z3512,Z3512⟩⟩,⟨⟨Z960,(R Z4733 u76 76),Z960,Z960⟩,⟨Z1989,(R Z5488 u106 106),Z1989,Z1989⟩,⟨(R u63 Z2820 63),Z6420,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3708,Z7062,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7097,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4743 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2006 104),Z5505,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2840 127),Z6444,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3994,(R Z7253 u82 82),Z247⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4907 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2237,(R (R Z5761 u100 100) u106 106),Z2237,Z2237⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6623,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z472,Z4178,(R Z7694 u94 94),Z472⟩,⟨Z1369,(R Z5050 u76 76),Z1369,Z1369⟩,⟨(R Z2397 u106 106),(R Z5995 u4 4),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z6760 u4 4) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,Z4456,Z715,Z715⟩,⟨(R Z1734 u38 38),Z5332,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R Z6855 u4 4),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,Z7136,(R u65 Z28 65)⟩,⟨Z1046,Z4785,Z1046,Z1046⟩,⟨Z2096,(R Z5548 u100 100),Z2096,Z2096⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6496 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z294,Z4040,(R Z7291 u82 82),Z294⟩,⟨Z1265,(R Z4949 u76 76),Z1265,Z1265⟩,⟨(R u124 Z2274 124),(R Z5787 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3118 124) u128 128),Z6688,(R (R u124 Z3118 124) u128 128),(R (R u124 Z3118 124) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),Z4284,Z7763,(R u15 Z519 15)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5088,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u104 Z2491 104),Z6031,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3323,(R Z6781 u4 4),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z739 15),Z4510,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),Z5360,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2684 124),(R Z6200 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3572,(R Z6883 u4 4),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R Z7183 u82 82),(R u65 Z66 65)⟩,⟨Z1085,(R Z4819 u106 106),Z1085,Z1085⟩,⟨Z2140,Z5581,Z2140,Z2140⟩,⟨(R u49 Z2930 49),Z6539,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4094 u76 76) u106 106),Z7395,(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1296,(R Z4974 u76 76),Z1296,Z1296⟩,⟨Z2341,(R Z5846 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z6721 u4 4),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4320,Z7848,(R Z591 u4 4)⟩,⟨(R Z1499 u95 95),(R Z5128 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R Z6818 u4 4) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z5404,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6248,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,Z6934,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3879,(R Z7224 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1150 u24 24),(R Z4867 u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2156,Z5647,Z2156,Z2156⟩,⟨Z2990,Z6584,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R Z7584 u94 94),(R u1 Z424 1)⟩,⟨Z1324,(R (R Z5018 u76 76) u100 100),Z1324,Z1324⟩,⟨Z2367,(R Z5960 u4 4),Z2367,Z2367⟩,⟨Z3209,(R Z6742 u4 4),Z3209,Z3209⟩⟩,⟨⟨Z679,(R Z4396 u106 106),Z679,Z679⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6120,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R (R Z6836 u4 4) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4690,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5442,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2791 102),Z6312,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3666,(R Z7041 u82 82),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R Z7107 u94 94),(R u1 Z9 1)⟩,⟨(R u20 Z974 20),(R Z4747 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2029,Z5515,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6456,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z7263 u82 82),(R Z269 u38 38)⟩,⟨(R u88 Z1224 88),(R Z4915 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2242,(R (R Z5768 u100 100) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z6656,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z483,Z4254,(R Z7726 u94 94),Z483⟩,⟨Z1376,Z5073,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6007 u4 4),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6764 u4 4),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4468,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5336,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z6870 u4 4),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7160,(R u65 Z32 65)⟩,⟨Z1058,Z4796,Z1058,Z1058⟩,⟨Z2107,Z5562,Z2107,Z2107⟩,⟨(R u88 Z2892 88),(R Z6504 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),(R Z7321 u94 94),(R u15 Z308 15)⟩,⟨Z1283,(R Z4954 u76 76),Z1283,Z1283⟩,⟨Z2301,(R Z5820 u106 106),Z2301,Z2301⟩,⟨(R (R u124 Z3123 124) u128 128),Z6696,(R (R u124 Z3123 124) u128 128),(R (R u124 Z3123 124) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4288 u106 106),Z7768,(R u79 Z551 79)⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R Z6785 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z4566 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1820,(R Z5377 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2707 49),(R Z6212 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R Z6904 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3842,(R (R Z7191 u82 82) u94 94),Z88⟩,⟨Z1095,Z4823,Z1095,Z1095⟩,⟨Z2144,(R (R Z5610 u100 100) u106 106),Z2144,Z2144⟩,⟨(R u113 Z2946 113),Z6551,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4102 u76 76),(R Z7439 u94 94),(R u88 Z382 88)⟩,⟨Z1300,(R (R Z4981 u76 76) u100 100),Z1300,Z1300⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨Z3182,(R Z6727 u4 4),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R Z4344 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R Z5149 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6083,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R Z6823 u4 4),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z786 79),Z4648,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z5411,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,Z6260,Z2768,Z2768⟩,⟨Z3641,Z6944,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3885,(R Z7232 u82 82),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1156 88),(R Z4884 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,(R Z5668 u100 100),Z2191,Z2191⟩,⟨(R u124 Z3002 124),Z6592,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u100 100),Z7626,(R u65 Z440 65)⟩,⟨(R Z1338 u82 82),(R Z5032 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2373 u38 38),(R Z5968 u4 4),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z6746 u4 4),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z688,Z4410,Z688,Z688⟩,⟨Z1659,Z5183,Z1659,Z1659⟩,⟨(R u113 Z2568 113),Z6131,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,(R Z6840 u4 4),Z3488,Z3488⟩⟩,⟨⟨(R u20 Z878 20),Z4698,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5451,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2797,Z6344,Z2797,Z2797⟩,⟨Z3683,(R Z7048 u82 82),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7123 u94 94),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4753,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R u104 Z2065 104),(R Z5525 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,Z6472,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),Z4020,(R Z7282 u82 82),(R u102 Z282 102)⟩,⟨Z1236,(R Z4920 u76 76),Z1236,Z1236⟩,⟨Z2247,(R (R Z5773 u100 100) u106 106),Z2247,Z2247⟩,⟨(R u124 Z3101 124),Z6667,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4262,Z7745,(R Z506 u76 76)⟩,⟨(R Z1393 u95 95),(R Z5078 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6015 u4 4),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6769 u4 4),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R Z5345 u106 106),Z1786,Z1786⟩,⟨Z2645,(R Z6176 u82 82),Z2645,Z2645⟩,⟨Z3542,(R Z6874 u4 4),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,Z7165,(R u1 Z41 1)⟩,⟨Z1072,(R Z4806 u106 106),Z1072,Z1072⟩,⟨(R Z2130 u106 106),(R Z5568 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6516 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),(R Z7350 u94 94),(R u15 Z320 15)⟩,⟨Z1288,(R Z4961 u76 76),Z1288,Z1288⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6708,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4300,Z7833,(R Z562 u76 76)⟩,⟨Z1490,(R Z5108 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6055,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z6792 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R Z4576 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5390 u106 106),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u113 Z2727 113),(R Z6220 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R Z6912 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7197 u82 82),(R u65 Z117 65)⟩,⟨(R u88 Z1105 88),Z4835,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2148,(R Z5616 u100 100),Z2148,Z2148⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4112 u76 76),Z7474,(R u88 Z393 88)⟩,⟨Z1304,(R Z4988 u76 76),Z1304,Z1304⟩,⟨Z2351,Z5863,Z2351,Z2351⟩,⟨Z3196,(R (R Z6731 u4 4) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4358,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5153 u100 100),Z1518,Z1518⟩,⟨(R u113 Z2539 113),Z6091,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3451,(R Z6827 u4 4),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R Z4656 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5418,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2778 u38 38),Z6275,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3649,(R Z6988 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3974 u76 76),(R (R Z7240 u82 82) u94 94),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4891,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,(R Z5688 u106 106),Z2214,Z2214⟩,⟨(R Z3016 u106 106),Z6607,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4163 u106 106),(R Z7640 u94 94),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5038 u76 76) u106 106),Z1343,Z1343⟩,⟨Z2378,(R Z5981 u4 4),Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R (R Z6751 u4 4) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,Z4420,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6139,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R Z6845 u4 4),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z922 20),Z4720,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1970 102),(R Z5472 u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2806,Z6412,Z2806,Z2806⟩,⟨Z3701,Z7055,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7132,(R u65 Z24 65)⟩,⟨Z1031,Z4763,Z1031,Z1031⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5544 u100 100) u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2881 u24 24),Z6487,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z290,Z4030,(R Z7286 u82 82),Z290⟩,⟨Z1259,(R (R Z4945 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2255,(R Z5779 u100 100),Z2255,Z2255⟩,⟨(R u124 Z3111 124),Z6676,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4274 u100 100),Z7758,(R Z510 u106 106)⟩,⟨(R u20 Z1402 20),Z5083,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2476 u40 40),(R Z6023 u4 4),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,(R Z6776 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),Z4494,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z5351,Z1791,Z1791⟩,⟨(R u20 Z2660 20),(R (R Z6192 u82 82) u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3559,(R Z6878 u4 4),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7171,(R u1 Z45 1)⟩,⟨Z1081,Z4812,Z1081,Z1081⟩,⟨Z2135,Z5574,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6528 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4074 u76 76),Z7361,(R u79 Z346 79)⟩,⟨Z1292,(R Z4967 u76 76),Z1292,Z1292⟩,⟨Z2328,(R Z5840 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6715 u4 4),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u4 4),Z4312,Z7839,(R Z587 u4 4)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5112,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2527 113),Z6063,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6809 u4 4),Z3395,Z3395⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4624 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1885,(R Z5398 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6228 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3604,Z6917,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R (R Z7216 u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4846,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2152,(R Z5635 u106 106),Z2152,Z2152⟩,⟨Z2984,Z6571,Z2984,Z2984⟩⟩,⟨⟨Z406,Z4128,Z7487,Z406⟩,⟨Z1308,(R Z4998 u76 76),Z1308,Z1308⟩,⟨Z2358,(R Z5910 u94 94),Z2358,Z2358⟩,⟨Z3201,(R Z6736 u4 4),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4374,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u32 32),Z5167,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2544 49),(R Z6103 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z6831 u4 4) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4664 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1955 102),Z5428,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),Z6287,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3660,Z7032,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R (R Z7245 u82 82) u94 94),(R u65 Z232 65)⟩,⟨Z1171,Z4900,Z1171,Z1171⟩,⟨Z2223,Z5694,Z2223,Z2223⟩,⟨(R u63 Z3037 63),Z6615,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4172,Z7674,Z459⟩,⟨Z1362,(R Z5043 u76 76),Z1362,Z1362⟩,⟨(R u102 Z2388 102),(R (R Z5987 u4 4) u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),(R (R Z6755 u4 4) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z4440,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5320 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6151,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3514,(R Z6851 u4 4),Z3514,Z3514⟩⟩,⟨⟨Z961,(R Z4735 u76 76),Z961,Z961⟩,⟨Z1990,(R Z5490 u106 106),Z1990,Z1990⟩,⟨(R u63 Z2824 63),Z6431,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3710,Z7063,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7102,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4744 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2009 104),Z5507,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),Z6448,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z258,Z3996,(R Z7254 u82 82),Z258⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4908 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2238,(R Z5762 u100 100),Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6624,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,Z4180,(R Z7696 u94 94),Z475⟩,⟨Z1370,(R Z5051 u76 76),Z1370,Z1370⟩,⟨Z2401,(R Z5996 u4 4),Z2401,Z2401⟩,⟨(R u63 Z3247 63),(R (R Z6761 u4 4) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4458,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1735 u38 38),(R Z5333 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R Z6858 u4 4),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,Z7140,(R u65 Z29 65)⟩,⟨Z1048,Z4786,Z1048,Z1048⟩,⟨Z2102,(R Z5550 u100 100),Z2102,Z2102⟩,⟨Z2886,(R Z6499 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z300,Z4046,(R Z7292 u82 82),Z300⟩,⟨Z1268,(R Z4951 u76 76),Z1268,Z1268⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5817 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R (R u124 Z3119 124) u128 128),Z6691,(R (R u124 Z3119 124) u128 128),(R (R u124 Z3119 124) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4285 u106 106),Z7765,(R u15 Z525 15)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5089,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u104 Z2495 104),Z6032,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3324,(R (R Z6782 u4 4) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4512,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),(R Z5374 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6203 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3575,Z6891,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7186 u82 82),(R u65 Z68 65)⟩,⟨Z1086,Z4820,Z1086,Z1086⟩,⟨Z2141,Z5583,Z2141,Z2141⟩,⟨(R u49 Z2932 49),Z6540,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4096 u76 76) u106 106),(R Z7423 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1297,(R Z4975 u76 76),Z1297,Z1297⟩,⟨Z2342,(R Z5847 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6722 u4 4),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4322,Z7850,Z618⟩,⟨Z1505,(R Z5131 u106 106),Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z6819 u4 4),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z5405,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R Z6252 u94 94),Z2753,Z2753⟩,⟨Z3635,(R Z6935 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3880,(R Z7226 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R Z4876 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2159,Z5649,Z2159,Z2159⟩,⟨(R u124 Z2992 124),Z6587,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R Z7587 u94 94),(R u1 Z426 1)⟩,⟨Z1330,(R (R Z5020 u76 76) u100 100),Z1330,Z1330⟩,⟨(R Z2369 u38 38),(R (R Z5963 u4 4) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3220,(R Z6743 u4 4),Z3220,Z3220⟩⟩,⟨⟨Z680,Z4404,Z680,Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6124,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R (R Z6837 u4 4) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z875 20),Z4692,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5444 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2793 102),Z6315,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3668,(R (R Z7042 u82 82) u94 94),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,Z7114,(R u1 Z12 1)⟩,⟨(R u20 Z979 20),(R Z4748 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5517,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2850 127),Z6459,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4004,(R Z7278 u82 82),(R Z270 u38 38)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4916 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2243,(R (R Z5769 u100 100) u106 106),Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z6659,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,Z4256,(R Z7729 u94 94),Z484⟩,⟨(R Z1389 u95 95),Z5074,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6008 u4 4),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6766 u4 4),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4474 u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,Z5337,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6171 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R Z6871 u4 4),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7162,(R u65 Z34 65)⟩,⟨Z1064,Z4798,Z1064,Z1064⟩,⟨Z2108,Z5565,Z2108,Z2108⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6511 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4058 u76 76),(R Z7332 u94 94),(R u15 Z309 15)⟩,⟨Z1285,(R (R Z4956 u76 76) u100 100),Z1285,Z1285⟩,⟨Z2303,(R Z5822 u106 106),Z2303,Z2303⟩,⟨Z3124,Z6700,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4290,Z7773,(R u79 Z555 79)⟩,⟨Z1465,Z5102,Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6043,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z6788 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z4568 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,(R Z5378 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2712 49),(R Z6215 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3589,(R Z6905 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7192 u82 82),(R u1 Z104 1)⟩,⟨Z1096,Z4825,Z1096,Z1096⟩,⟨Z2145,(R Z5611 u100 100),Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6552,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4104 u76 76),(R Z7440 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1301,(R (R Z4984 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨Z3186,(R Z6728 u4 4),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R (R Z5150 u100 100) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6084,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z6824 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4650 u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1906 102),Z5412,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),Z6263,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,(R Z6971 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R Z7233 u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z4885 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2199,(R Z5669 u100 100),Z2199,Z2199⟩,⟨(R u124 Z3004 124),Z6595,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,Z7629,(R u65 Z441 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5033 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2374 u38 38),(R Z5972 u4 4),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z6747 u4 4),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z689,Z4412,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6132,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z6842 u4 4),Z3491,Z3491⟩⟩,⟨⟨(R u20 Z879 20),Z4700,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5466 u100 100) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2798 102),Z6404,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3684,(R Z7049 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7124 u94 94),(R u65 Z21 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),Z4754,(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5527,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2860,Z6476,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z283 102),(R Z4022 u106 106),(R Z7283 u82 82),(R u102 Z283 102)⟩,⟨Z1242,(R Z4938 u76 76),Z1242,Z1242⟩,⟨Z2249,(R Z5775 u100 100),Z2249,Z2249⟩,⟨(R u124 Z3105 124),Z6668,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4264,Z7754,(R (R Z507 u76 76) u106 106)⟩,⟨Z1394,Z5080,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6016 u4 4),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6770 u4 4),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4486 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,Z5346,Z1787,Z1787⟩,⟨Z2647,(R Z6184 u82 82),Z2647,Z2647⟩,⟨Z3543,(R Z6875 u4 4),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,Z7166,(R u1 Z42 1)⟩,⟨Z1074,Z4808,Z1074,Z1074⟩,⟨(R Z2131 u106 106),(R Z5569 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6519 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4066 u76 76),(R Z7351 u94 94),(R u79 Z341 79)⟩,⟨Z1289,(R Z4962 u76 76),Z1289,Z1289⟩,⟨Z2319,Z5834,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6712,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z569,Z4302,Z7835,Z569⟩,⟨Z1491,Z5109,Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6056,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z6806 u4 4),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R Z4580 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1843 u4 4) u40 40),Z5393,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u113 Z2731 113),(R Z6223 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3596,(R Z6913 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7198 u82 82),(R u65 Z118 65)⟩,⟨(R u88 Z1106 88),(R Z4839 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2149,Z5628,Z2149,Z2149⟩,⟨(R u113 Z2956 113),Z6560,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4118 u76 76),Z7479,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1305,(R Z4990 u76 76),Z1305,Z1305⟩,⟨Z2352,Z5865,Z2352,Z2352⟩,⟨Z3197,(R Z6732 u4 4),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4366,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5154 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6092,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z6828 u4 4),Z3452,Z3452⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4657 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5421 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2779 u38 38),Z6276,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3652,(R Z6990 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3976 u76 76),(R (R Z7242 u82 82) u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),Z4894,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2217,(R Z5689 u106 106),Z2217,Z2217⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4164 u106 106),(R Z7642 u94 94),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5039 u76 76) u106 106),Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R Z5983 u4 4),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),(R (R Z6752 u4 4) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,Z4422,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5191,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3508,(R Z6846 u4 4),Z3508,Z3508⟩⟩,⟨⟨(R u20 Z925 20),Z4726,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u102 Z1975 102),(R Z5481 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2814 63),Z6416,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R Z7057 u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7133,(R u65 Z25 65)⟩,⟨Z1032,Z4764,Z1032,Z1032⟩,⟨Z2083,(R Z5545 u100 100),Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),Z6488,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z4032,(R Z7288 u82 82),(R u102 Z291 102)⟩,⟨Z1260,(R Z4946 u76 76),Z1260,Z1260⟩,⟨Z2257,(R Z5780 u100 100),Z2257,Z2257⟩,⟨(R u124 Z3112 124),Z6680,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4275 u100 100),Z7759,(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),Z5084,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2477,(R Z6024 u4 4),Z2477,Z2477⟩,⟨Z3318,(R Z6777 u4 4),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4498,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5353 u100 100),Z1808,Z1808⟩,⟨(R u20 Z2666 20),(R Z6195 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3560,(R Z6880 u4 4),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7172,(R u65 Z62 65)⟩,⟨Z1082,Z4813,Z1082,Z1082⟩,⟨Z2137,Z5577,Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R Z6532 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R (R Z4082 u76 76) u100 100),Z7387,Z349⟩,⟨Z1293,(R (R Z4969 u76 76) u100 100),Z1293,Z1293⟩,⟨Z2338,(R Z5842 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6716 u4 4),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,Z4314,Z7841,Z588⟩,⟨(R (R Z1495 u94 94) u95 95),Z5114,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6813 u4 4),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1886,(R Z5399 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6232 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z6921 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R Z7217 u82 82),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z4861 u100 100) u106 106),Z1129,Z1129⟩,⟨Z2153,(R Z5637 u106 106),Z2153,Z2153⟩,⟨(R Z2986 u60 60),Z6572,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R Z7567 u94 94),(R u1 Z414 1)⟩,⟨Z1311,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1311,Z1311⟩,⟨Z2360,(R Z5955 u4 4),Z2360,Z2360⟩,⟨Z3202,(R (R Z6737 u4 4) u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),(R Z4382 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1524 u32 32),Z5168,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u49 Z2545 49),(R Z6104 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R (R Z6833 u4 4) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4672 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1956 102),(R Z5436 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2788,Z6288,Z2788,Z2788⟩,⟨Z3661,Z7035,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R (R Z7246 u82 82) u94 94),(R u65 Z237 65)⟩,⟨(R Z1181 u95 95),Z4902,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,Z5698,Z2224,Z2224⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6616,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z460,Z4173,Z7680,Z460⟩,⟨Z1363,(R Z5044 u76 76),Z1363,Z1363⟩,⟨(R u102 Z2389 102),(R (R Z5988 u4 4) u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3238 63),(R (R Z6756 u4 4) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R Z4444 u106 106),Z704,Z704⟩,⟨Z1712,Z5326,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6152,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3515,(R Z6852 u4 4),Z3515,Z3515⟩⟩,⟨⟨Z962,(R Z4736 u76 76),Z962,Z962⟩,⟨(R Z2001 u40 40),(R Z5491 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),Z6432,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,Z7067,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7104,(R u1 Z6 1)⟩,⟨Z969,(R Z4745 u76 76),Z969,Z969⟩,⟨(R u104 Z2010 104),(R Z5511 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),(R Z6452 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z259,Z3998,(R Z7255 u82 82),Z259⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z4911 u76 76) u100 100),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2240,(R Z5763 u100 100),Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z6628,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4186,(R Z7723 u94 94),Z478⟩,⟨Z1371,(R Z5053 u76 76),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5999 u4 4),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6762 u4 4) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4460,Z719,Z719⟩,⟨Z1736,Z5334,Z1736,Z1736⟩,⟨(R u113 Z2624 113),Z6163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3527,(R Z6860 u4 4),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7158,(R u65 Z30 65)⟩,⟨Z1049,(R Z4789 u100 100),Z1049,Z1049⟩,⟨Z2104,(R Z5559 u106 106),Z2104,Z2104⟩,⟨(R u88 Z2889 88),(R Z6500 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4048,(R Z7296 u94 94),(R u15 Z302 15)⟩,⟨Z1280,(R Z4952 u76 76),Z1280,Z1280⟩,⟨Z2295,(R Z5818 u106 106),Z2295,Z2295⟩,⟨(R (R u124 Z3120 124) u128 128),Z6692,(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4286 u106 106),Z7766,(R u15 Z531 15)⟩,⟨Z1447,(R Z5095 u106 106),Z1447,Z1447⟩,⟨(R u104 Z2498 104),(R Z6035 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3325,(R Z6783 u4 4),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R Z4558 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),(R (R Z5375 u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6204 u82 82),Z2700,Z2700⟩,⟨Z3577,(R Z6901 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R Z7189 u82 82),(R u65 Z70 65)⟩,⟨Z1093,Z4821,Z1093,Z1093⟩,⟨Z2142,Z5585,Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4098 u76 76),(R Z7434 u94 94),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1298,(R Z4976 u76 76),Z1298,Z1298⟩,⟨Z2343,(R Z5849 u106 106),Z2343,Z2343⟩,⟨Z3175,(R Z6725 u4 4),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R Z4332 u100 100),Z7852,(R u15 Z621 15)⟩,⟨Z1506,Z5134,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6079,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z6820 u4 4),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),Z4640,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,Z5408,Z1897,Z1897⟩,⟨Z2755,Z6255,Z2755,Z2755⟩,⟨Z3637,Z6936,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3881,(R (R Z7227 u82 82) u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1153 u24 24),Z4878,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2162,Z5651,Z2162,Z2162⟩,⟨(R u124 Z2995 124),Z6588,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,Z7596,(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5029 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2370 u38 38),(R (R Z5964 u4 4) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3224 u128 128),(R Z6744 u4 4),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z685,Z4406,Z685,Z685⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5177 u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2550 49),(R Z6127 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z6838 u4 4) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z876 20),Z4694,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5447 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2795 102),Z6316,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3670,(R Z7043 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,Z7117,(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R Z4750 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5518,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4010 u100 100),(R Z7279 u82 82),(R Z272 u38 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4917 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2244,(R (R Z5770 u100 100) u106 106),Z2244,Z2244⟩,⟨(R u124 Z3099 124),Z6660,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z491,Z4258,(R Z7730 u94 94),Z491⟩,⟨(R Z1390 u95 95),Z5075,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6011 u4 4),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6767 u4 4),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4476 u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1770,Z5339,Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z6172 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,(R Z6872 u4 4),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z7163,Z35⟩,⟨Z1070,Z4799,Z1070,Z1070⟩,⟨Z2109,(R Z5566 u106 106),Z2109,Z2109⟩,⟨(R u104 Z2897 104),(R Z6512 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4060 u76 76),(R Z7343 u94 94),(R u15 Z315 15)⟩,⟨Z1286,(R Z4958 u76 76),Z1286,Z1286⟩,⟨Z2304,Z5823,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6703,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4294,Z7784,(R u79 Z556 79)⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6044,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,(R Z6790 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R Z4572 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,(R Z5379 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R Z6216 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z6906 u82 82) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7194 u82 82),(R u65 Z115 65)⟩,⟨(R Z1098 u24 24),(R Z4828 u100 100),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2146,(R Z5613 u100 100),Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4108 u76 76),(R Z7441 u94 94),(R u88 Z391 88)⟩,⟨Z1302,(R Z4985 u76 76),Z1302,Z1302⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨Z3194,(R Z6729 u4 4),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5151 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6087,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,(R Z6825 u4 4),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z788 79),(R Z4652 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z5414,Z1911,Z1911⟩,⟨(R Z2776 u38 38),Z6264,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3644,(R Z6982 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3915,(R Z7237 u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z4886 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2211,(R Z5671 u100 100),Z2211,Z2211⟩,⟨(R u124 Z3006 124),Z6596,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4161 u106 106),Z7631,(R u65 Z446 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5036 u76 76) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2376 102),(R Z5979 u4 4),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R Z3229 u94 94) u128 128),(R (R Z6748 u4 4) u82 82),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z690,Z4418,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6135,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R Z6843 u4 4),Z3493,Z3493⟩⟩,⟨⟨Z889,Z4712,Z889,Z889⟩,⟨(R u102 Z1967 102),(R Z5469 u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2799 102),(R Z6408 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3686,(R Z7050 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7127 u94 94),(R u65 Z22 65)⟩,⟨Z1023,(R Z4758 u100 100),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5529,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2870,Z6483,Z2870,Z2870⟩⟩,⟨⟨Z287,(R Z4024 u106 106),(R Z7284 u82 82),Z287⟩,⟨Z1247,(R Z4939 u76 76),Z1247,Z1247⟩,⟨Z2251,(R Z5776 u100 100),Z2251,Z2251⟩,⟨(R u124 Z3106 124),Z6672,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4266,Z7755,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R Z5081 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2454,(R Z6019 u4 4),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6774 u4 4),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,Z5348,Z1788,Z1788⟩,⟨Z2653,(R Z6188 u82 82),Z2653,Z2653⟩,⟨Z3553,(R Z6876 u4 4),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7167,(R u1 Z43 1)⟩,⟨Z1075,Z4809,Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R Z5571 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,(R Z6520 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),(R Z4068 u76 76),Z7356,(R u79 Z343 79)⟩,⟨Z1290,(R Z4963 u76 76),Z1290,Z1290⟩,⟨Z2326,(R Z5838 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z6713 u4 4),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,Z4304,Z7836,Z581⟩,⟨Z1492,Z5110,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6059 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R (R Z6807 u4 4) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z753 79),(R Z4586 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5394,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u113 Z2732 113),(R Z6224 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R Z6915 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7200 u82 82),(R u65 Z126 65)⟩,⟨Z1112,(R Z4842 u106 106),Z1112,Z1112⟩,⟨Z2150,(R Z5632 u106 106),Z2150,Z2150⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4120 u76 76),Z7481,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1306,(R (R Z4992 u76 76) u100 100),Z1306,Z1306⟩,⟨Z2354,Z5867,Z2354,Z2354⟩,⟨Z3198,(R Z6733 u4 4),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4370,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5156 u100 100),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6095,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R (R Z6829 u4 4) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4658 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5424 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2781,Z6280,Z2781,Z2781⟩,⟨Z3654,Z6998,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3978,(R (R Z7243 u82 82) u94 94),(R u65 Z226 65)⟩,⟨Z1167,Z4897,Z1167,Z1167⟩,⟨Z2218,(R Z5690 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3030 63),Z6611,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,Z7646,(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5041 u76 76) u106 106),Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R Z5984 u4 4),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R (R (R Z6753 u4 4) u82 82) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4430 u100 100),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5313,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z6147,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3510,(R Z6847 u4 4),Z3510,Z3510⟩⟩,⟨⟨(R u20 Z926 20),Z4728,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6419,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,Z7058,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7134,(R u65 Z26 65)⟩,⟨Z1038,Z4765,Z1038,Z1038⟩,⟨Z2084,(R Z5546 u100 100),Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),Z6492,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z4036,(R Z7289 u82 82),(R u102 Z292 102)⟩,⟨Z1262,(R Z4947 u76 76),Z1262,Z1262⟩,⟨Z2260,(R Z5783 u100 100),Z2260,Z2260⟩,⟨(R u124 Z3113 124),Z6683,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z512,(R Z4276 u100 100),Z7761,Z512⟩,⟨(R u96 Z1421 96),Z5085,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2478 u40 40),(R Z6027 u4 4),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R Z6778 u4 4),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z736 15),Z4502,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1811,(R Z5356 u106 106),Z1811,Z1811⟩,⟨(R Z2668 u60 60),(R Z6196 u82 82),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3564,(R Z6881 u4 4),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7173 u82 82),(R u65 Z63 65)⟩,⟨Z1083,(R Z4816 u100 100),Z1083,Z1083⟩,⟨Z2138,Z5578,Z2138,Z2138⟩,⟨(R u49 Z2926 49),Z6535,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,(R (R Z4084 u76 76) u100 100),Z7389,Z353⟩,⟨Z1294,(R (R Z4972 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2339,(R Z5843 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z6719 u4 4),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u4 4),Z4316,Z7844,(R Z589 u4 4)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5120 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z6815 u4 4),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),Z4632,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z5400 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6236,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z6922,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R Z7222 u82 82),(R u65 Z130 65)⟩,⟨Z1141,(R Z4864 u100 100),Z1141,Z1141⟩,⟨Z2154,Z5639,Z2154,Z2154⟩,⟨(R Z2987 u60 60),Z6579,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4134,Z7577,(R u1 Z415 1)⟩,⟨Z1317,(R (R Z5015 u76 76) u100 100),Z1317,Z1317⟩,⟨Z2361,(R Z5956 u4 4),Z2361,Z2361⟩,⟨Z3203,(R Z6738 u4 4),Z3203,Z3203⟩⟩,⟨⟨Z669,(R Z4384 u100 100),Z669,Z669⟩,⟨(R Z1526 u32 32),(R Z5172 u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2546 49),Z6108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R (R Z6834 u4 4) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),Z5439,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2789 102),Z6292,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3663,(R Z7037 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3992,(R (R Z7247 u82 82) u94 94),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z4905 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6619,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z470,Z4174,(R Z7692 u94 94),Z470⟩,⟨Z1364,(R Z5046 u76 76),Z1364,Z1364⟩,⟨Z2390,(R Z5991 u4 4),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R Z6758 u4 4) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4450,Z708,Z708⟩,⟨Z1726,Z5327,Z1726,Z1726⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z6853 u4 4),Z3517,Z3517⟩⟩,⟨⟨(R Z964 u84 84),(R Z4737 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5493 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),Z6436,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3718,Z7095,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33028 ok33028)
