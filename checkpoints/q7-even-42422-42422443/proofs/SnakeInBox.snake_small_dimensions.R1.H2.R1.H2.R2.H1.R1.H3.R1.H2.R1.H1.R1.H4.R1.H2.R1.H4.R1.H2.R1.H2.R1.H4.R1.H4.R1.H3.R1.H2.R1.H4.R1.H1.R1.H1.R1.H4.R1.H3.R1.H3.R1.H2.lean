import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s26948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 1135017067461705752) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 1117005970976735310) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7231889363602151653384) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740061023700435124228) (lf 1135014318951071772) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 100059182366760) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761433) (lf 1044957718224109576) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 7305658340891777351716) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 136352529055808) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 1116992771199516716) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 882810541465698342) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8117459198623085019178) (lf 3293443) (lf 3293443))) (node (node (lf 10805780617) (lf 9150666003643397701648) (lf 10805780617) (lf 10805780617)) (node (lf 1728707) (lf 9298140897932261146678) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1004423676470984774) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342661))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 8855446045267516456984) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583948817) (lf 9150548944137946316878) (lf 7583948817) (lf 7583948817)) (node (lf 13724936103172250566708) (lf 8117459179931387346952) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 2885902347) (lf 10939269164) (lf 2885902347) (lf 2885902347)) (node (lf 1425552) (lf 112162400288808) (lf 1425552) (lf 1425552)) (node (lf 51133398212635) (lf 882786897200971796) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599029) (lf 801730900873592868) (lf 16980599029) (lf 16980599029))) (node (node (lf 1220629) (lf 138552156323875) (lf 1220629) (lf 1220629)) (node (lf 4362510377) (lf 113263388508204) (lf 4362510377) (lf 4362510377)) (node (lf 1990885) (lf 1004400584847409194) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9003056040948131495986) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 109961363652632) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 113263388508224) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664621465800) (lf 1099000918181838922) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260753))) (node (node (node (lf 1122437) (lf 878300893584719896) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 900815593455075356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 9150666044325327929434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 6567779561946705330196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13758505093) (lf 98966985769012) (lf 13758505093) (lf 13758505093)) (node (lf 102816485367955) (lf 117661166649384) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057693) (lf 765702100834664484) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 8560199067492894195748) (lf 2056431) (lf 2056431))) (node (node (lf 10268876933) (lf 1080987066810892384) (lf 10268876933) (lf 10268876933)) (node (lf 16845856947) (lf 112162266153012) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 1004411580500721714) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1098999263142969436) (lf 3309861) (lf 3309861))) (node (node (lf 1810589) (lf 1134990677302935576) (lf 1810589) (lf 1810589)) (node (lf 13490512069) (lf 1117024657037197376) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 1099005865245966440) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244381))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 2751766537) (lf 1008916278163537948) (lf 2751766537) (lf 2751766537)) (node (lf 14832672917) (lf 1004392885984198664) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710259515496) (lf 9002893894868871446548) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956871) (lf 107214866481210) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 1135020364117164072) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101304989) (lf 990882084351082532) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 7231925408891845099558) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 109960826814480) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 927841584031465526) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (lf 3326259)) (node (node (lf 1564827) (lf 9150404799263056248856) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 981902379933450326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 7231862342004387381256) (lf 7584211053) (lf 7584211053)) (lf 3260777)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 1008918476918358040) (lf 15100813465) (lf 15100813465)) (node (lf 7449731143) (lf 1117010369023246422) (lf 7449731143) (lf 7449731143)) (node (lf 16846315731) (lf 8117333079141820743688) (lf 16846315731) (lf 16846315731))) (node (node (lf 84122371432583) (lf 10939269160) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 123151745122344) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 1098953083654496264) (lf 1843353) (lf 1843353)) (node (lf 16846250171) (lf 8560036937906308562980) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422740499) (lf 13691846851) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 119852807749676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564941984) (lf 1004413778718703654) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 909820590465564714) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 6715317487938654404632) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 9298276005921082507318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860028456) (lf 122608834936902) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260743))) (node (node (node (lf 1335435) (lf 107212047908880) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 9298239960631389061144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 184725470298128) (lf 9150593980134220103758) (lf 184725470298128) (lf 184725470298128)) (node (lf 16980549875) (lf 8117477194329896861704) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171595) (lf 136350381572140) (lf 1171595) (lf 1171595)) (node (lf 16107552912) (lf 1116992771199516712) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139083) (lf 1004418175557320724) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050845) (lf 7748515306650433257508) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182836929063844724740) (lf 1008919579315667022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120606761) (lf 138552156323884) (lf 8120606761) (lf 8120606761)) (node (lf 1990887) (lf 1004411579963850794) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 945863681135755332) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1008889885857480728) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027736550504384708614) (lf 131955086458944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 1044957723190165586) (lf 7315742763) (lf 7315742763)) (lf 3195219))) (node (node (node (lf 1220741) (lf 89620398735384) (lf 1220741) (lf 1220741)) (node (lf 127005875298439) (lf 8855256896282189807644) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728661) (lf 9298240000213807661152) (lf 1728661) (lf 1728661)) (node (lf 7986798679) (lf 8117306064141126238228) (lf 7986798679) (lf 7986798679))) (node (node (lf 918820095555354756) (lf 1008913530995081268) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 8929061900174174208146) (lf 136352864600104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1567320846489067548) (lf 882795691482013732) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2023647) (lf 8560235096289913225252) (lf 2023647) (lf 2023647))) (node (node (lf 12147925125) (lf 1135030262339436640) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 1008916279774150708) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1044957721042681906) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 778273) (lf 918833290231054360) (lf 778273) (lf 778273)) (node (lf 13490512009) (lf 117661436018774) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 134155384815724) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1008918477186793500) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 1004396184519131144) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 8117477200926966628372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 13423370304) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 1117015860944044072) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353229) (lf 1044957720103157796) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 9002893904764476096550) (lf 17249050865) (lf 17249050865))) (node (node (lf 13745439023113) (lf 112159850233872) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 1116992771199598646) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1044957722250641476) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 1826967) (lf 927825091357048856) (lf 1826967) (lf 1826967)) (node (lf 129207314784459) (lf 1008926176720978010) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194345) (lf 8117306057544056471560) (lf 16175194345) (lf 16175194345)) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 319523) (lf 7896134288639582126104) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 1080987069562355808) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 7231925392399170682888) (lf 2007157) (lf 2007157))) (node (node (lf 7379382255801213173892) (lf 13691543592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 109962840096808) (lf 11745452199) (lf 11745452199)) (node (lf 16711950489) (lf 1004392886789505044) (lf 16711950489) (lf 16711950489)) (node (lf 68727732084845) (lf 7305676355290286866468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 131954818441328) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 138546787123244) (lf 3691421721) (lf 3691421721)) (node (lf 942183) (lf 1044940128051331110) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 1044928579286925354) (lf 3326217) (lf 3326217))) (node (node (lf 10537361555) (lf 8264843990133075312664) (lf 10537361555) (lf 10537361555)) (node (lf 125907840344261) (lf 1135019268766662714) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 1004418179181199434) (lf 136905372803301) (lf 136905372803301)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 85766202261532) (lf 98967120789636) (lf 98967120789636)) (node (lf 63228026216531) (lf 8265123247394833252438) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028021) (lf 945830695786921992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476787339) (lf 927837191689322542) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 13690732584) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191345281055680184474) (lf 105013293449236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 9002893903664964468772) (lf 909407) (lf 909407))) (node (node (lf 99516071190675) (lf 1008923975214694486) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705049) (lf 6715425586424339398702) (lf 8120705049) (lf 8120705049)) (node (lf 1925283) (lf 1004423674591936554) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 990900776921169990) (lf 3440927) (lf 3440927))) (node (node (lf 1279072873654468628) (lf 819738698689380376) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 127008023109831) (lf 1080977167783411776) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 1099000918718709842) (lf 16040943787) (lf 16040943787)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 112163273506840) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 112160655540252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161584277) (lf 122608834625599) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775))) (node (node (lf 112160656195716) (lf 109963377926198) (lf 112160656195716) (lf 112160656195716)) (node (lf 3557187605) (lf 119860458373160) (lf 3557187605) (lf 3557187605)) (node (lf 123709890977949) (lf 891817740586237988) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 9003001990056021557284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 684626310882066448) (lf 5838921751) (lf 5838921751)) (node (lf 16980074677) (lf 963882482523619380) (lf 16980074677) (lf 16980074677)) (node (lf 15638241477) (lf 1099000916571226162) (lf 15638241477) (lf 15638241477)) (lf 3506477)) (node (node (lf 86441664369572614215221262) (lf 9297969744653746339864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595131529) (lf 136353133691000) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 7453151213295266594824) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 927831143905607708) (lf 11208417415) (lf 11208417415)) (node (lf 32438747488267) (lf 8043708243428550230044) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134471) (lf 1004410478170505224) (lf 14430134471) (lf 14430134471)) (node (lf 1153058410315284712) (lf 9002956945263654748180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7600842263877932630150) (lf 117660831105088) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154581) (lf 819750793317302316) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 122606553235492) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 7231925411090868355114) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797333) (lf 981894679593959440) (lf 2214797333) (lf 2214797333)) (node (lf 1441222253865320480) (lf 1008916279908368438) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 2214830105) (lf 1116976278525181976) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 1080987069293920352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 6272640657369000624136) (lf 7986913395) (lf 7986913395)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 8265123213309972791320) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 1135039061183922288) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681444) (lf 7748515291257270468616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 900803498022609028) (lf 136350381572136) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452263) (lf 1116991671687872552) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 765702103854563364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 123158993854560) (lf 12013756563) (lf 12013756563)) (node (lf 8120705079) (lf 123158724870188) (lf 8120705079) (lf 8120705079)) (node (lf 876579) (lf 1098983323579875366) (lf 876579) (lf 876579)) (node (lf 3195157) (lf 9002902918560800620594) (lf 3195157) (lf 3195157))) (node (node (lf 12550627475) (lf 83565836828696) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 117661166649408) (lf 13758931077) (lf 13758931077)) (node (lf 9150666052579048063176) (lf 1044957722653294666) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 878287699444989976) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 1116978477548240924) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470512453668770955282) (lf 9150593984532266614870) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 9003001974662858768392) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279627) (lf 1080959579020197934) (lf 10537279627) (lf 10537279627)) (node (lf 92487031319406406267060242) (lf 136347495432232) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810525) (lf 1098959680724262932) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8560181053094384680996) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 1008926176385433690) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909018) (lf 6863008549512073887796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1098971775352168490) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1044946171472969802) (lf 3178789) (lf 3178789))) (node (node (lf 10805813397) (lf 981868287690637336) (lf 10805813397) (lf 10805813397)) (node (lf 7896134315035445444742) (lf 1135026961187029056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764498567338) (lf 122610311331932) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 1134992876326354972) (lf 57727112241189) (lf 57727112241189)) (node (lf 2007237) (lf 860268901815189512) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 1008913531129298998) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 138552156323880) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766861) (lf 945860936114782244) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 7305676356389798494246) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 79169132494864) (lf 14429659287) (lf 14429659287)) (node (lf 16912957620) (lf 8265123228703135580212) (lf 16912957620) (lf 16912957620)) (node (lf 15369543845) (lf 1004413780731969604) (lf 15369543845) (lf 15369543845)) (lf 3162419)) (node (node (lf 1564833) (lf 7600878297068635340824) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 1008919579651211342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023)) (lf 3309923))) (node (node (node (lf 1122313) (lf 1008895937198424092) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9150666010240467468316) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 1004413776705437704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956873) (lf 123158389325888) (lf 9731956873) (lf 9731956873)) (node (lf 3691405351) (lf 100059853537324) (lf 3691405351) (lf 3691405351)) (node (lf 778319) (lf 860280998456541222) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 8560172049193664806954) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 1135017066924834832) (lf 10268893321) (lf 10268893321)) (node (lf 680003) (lf 8043744286519220420662) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 4362346521) (lf 963880281621315608) (lf 4362346521) (lf 4362346521)) (node (lf 13758980293) (lf 1135039060915486832) (lf 13758980293) (lf 13758980293)) (node (lf 8255332435) (lf 8560036922513145774088) (lf 8255332435) (lf 8255332435)) (lf 3195253))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 927853683625541656) (lf 10805813393) (lf 10805813393)) (node (lf 5302214727) (lf 1135020369486250062) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 7305676339897124077576) (lf 16443662515) (lf 16443662515))) (node (node (lf 9740061028098481635332) (lf 10939105320) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 164929764409380) (lf 4295327784) (lf 164929764409380) (lf 164929764409380)) (node (lf 14430052505) (lf 105012488142856) (lf 14430052505) (lf 14430052505)) (node (lf 16846315739) (lf 7453232293481722200100) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 138549404860480) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 1135007169977434156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 882796792805621798) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8560181056392919564330) (lf 3318163) (lf 3318163))) (node (node (lf 720660063086346376) (lf 9298275985030361579536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 1044957722384859206) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 24741763391493) (lf 9150593950447406153752) (lf 24741763391493) (lf 24741763391493)) (node (lf 7584096273) (lf 8265123242996786741326) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028083) (lf 891787500258377736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033385995) (lf 13086752812) (lf 5033385995) (lf 5033385995)) (node (lf 1966254) (lf 927841584031383592) (lf 1966254) (lf 1966254)) (node (lf 104576584825608357357961242) (lf 1004410478975811604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 9002812838871671652388) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944596496403) (lf 138552156905596) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362510361) (lf 119860458373164) (lf 4362510361) (lf 4362510361)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 1098976173398786098) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 112160386908184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504854511682) (lf 117661435084864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117024664621449416) (lf 990907373118521426) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293521))) (node (node (node (lf 10000343173) (lf 819744752580083736) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8043591149838238384156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810643) (lf 9298239996915272777818) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 13758603409) (lf 107214463828020) (lf 13758603409) (lf 13758603409)) (node (lf 6863008549520194945170) (lf 119860189937704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1567320846489067610) (lf 1004396186398179364) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056415) (lf 909817291930681380) (lf 2056415) (lf 2056415))) (node (node (lf 12147957909) (lf 1080987068958376032) (lf 12147957909) (lf 12147957909)) (node (lf 12550758555) (lf 1116991671687970868) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 1004413779524010034) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1099005860212736104) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 6715425574329711493144) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 1135039055815114816) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1099005860212703327) (lf 1957999) (lf 1957999)) (lf 3277149))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 4765048839) (lf 4765048839)) (node (lf 7046766629) (lf 1135017067730141212) (lf 7046766629) (lf 7046766629)) (node (lf 16443285653) (lf 860278797419986952) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 8117459186528457113620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745239183) (lf 1116994973108994106) (lf 11745239183) (lf 11745239183)) (node (lf 12148170917) (lf 1080983764853276712) (lf 12148170917) (lf 12148170917)) (node (lf 139103322218701) (lf 1004423674189283364) (lf 139103322218701) (lf 139103322218701)) (node (lf 8657969217) (lf 9002812839971183280166) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 900818891184701456) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 981884780365217846) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 1826971) (lf 9297978751853001097240) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 1008923977697722454) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194665) (lf 7305649318299359805448) (lf 7584194665) (lf 7584194665)) (lf 3309929)))) (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 1080976070956417048) (lf 15100813457) (lf 15100813457)) (node (lf 5302181903) (lf 1008926176989413466) (lf 5302181903) (lf 5302181903)) (node (lf 16846315699) (lf 8560054936911655288840) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122371432581) (lf 13422100515) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841409253391) (lf 131948911886376) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040009) (lf 1099000913752653832) (lf 2040009) (lf 2040009)) (node (lf 16846119099) (lf 747687705345048612) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 113263120072739) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220062870) (lf 123151745286188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 945860936248999974) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8117513241818613563434) (lf 3227913) (lf 3227913))) (node (node (lf 6107144219) (lf 702645109048705048) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 112162668806202) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803303) (lf 1098987168514957382) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))) (node (node (node (lf 1597579) (lf 109962102702096) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9298275989428408090648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1513271053890732048) (lf 9298167932724164952142) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16443662517) (lf 909801898767892488) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269899) (lf 95668450885678) (lf 1269899) (lf 1269899)) (node (lf 1966224) (lf 1135007169977434152) (lf 1966224) (lf 1966224)) (node (lf 138003407855819) (lf 990873288258060308) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 8117450188125295378468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182836931262867980292) (lf 1080977167783411747) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120606745) (lf 1008919572671741996) (lf 8120606745) (lf 8120606745)) (node (lf 1892547) (lf 909832139498405930) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1044942872938086468) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875818004) (lf 1080947480969150488) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118211393167559) (lf 136353133035584) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960491) (lf 115455969452114) (lf 7449960491) (lf 7449960491)) (lf 3227987))) (node (node (node (lf 1351813) (lf 107212584779800) (lf 1351813) (lf 1351813)) (node (lf 819750800901554310) (lf 9150404801462079504412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443482323) (lf 9298276029010826690656) (lf 16443482323) (lf 16443482323)) (node (lf 7986667575) (lf 738671709997269012) (lf 7986667575) (lf 7986667575))) (node (node (lf 112159850840196) (lf 837769597188259894) (lf 112159850840196) (lf 112159850840196)) (node (lf 8929061901273685835922) (lf 138551887888424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 882810541331480612) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 945846088949710884) (lf 2023615) (lf 2023615))) (node (node (lf 6641530511650192507012) (lf 1135030264486920288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260109995) (lf 1080973873812209716) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 105015306715186) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 221199) (lf 8043591147639215128600) (lf 221199) (lf 221199)) (node (lf 128106595147913) (lf 119860459274330) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 6051198663690790535176) (lf 16175194347) (lf 16175194347)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 89620667170844) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1080976071224852508) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834326425623) (lf 1004400582565707784) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018101) (lf 9002920916466635718676) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222791) (lf 13691805760) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 1117024657037197352) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832738461) (lf 90167201751076) (lf 14832738461) (lf 14832738461)) (node (lf 17249050849) (lf 891803992932794406) (lf 17249050849) (lf 17249050849))) (node (node (lf 1677910037) (lf 1116971880478670864) (lf 1677910037) (lf 1677910037)) (node (lf 1564859) (lf 1135007169977516086) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 107764958199876) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 1564815) (lf 981868287690801176) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 1080983770759037018) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 8560027915313891016712) (lf 17248952553) (lf 17248952553)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150512885654113337368) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 1117015866581385312) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 801715507710803976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900799099506311300) (lf 113260637044776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 819754091852234792) (lf 11745452175) (lf 11745452175)) (node (lf 16711753881) (lf 860278798225293332) (lf 16711753881) (lf 16711753881)) (node (lf 68727732084829) (lf 7453250307880231714852) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161191059) (lf 136352865214584) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 13691846700) (lf 8120623157) (lf 8120623157)) (node (lf 843843) (lf 1044957720237375526) (lf 843843) (lf 843843)) (node (lf 3457291) (lf 882803390747803698) (lf 3457291) (lf 3457291))) (node (node (lf 10537361547) (lf 8855139800492854706200) (lf 10537361547) (lf 10537361547)) (node (lf 15369576645) (lf 8855446063959214129210) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 990902975072010314) (lf 132506789388489) (lf 132506789388489)) (lf 3244363))) (node (node (node (lf 1089541) (lf 1080953530431176720) (lf 1089541) (lf 1089541)) (node (lf 125356406513826) (lf 109961632088092) (lf 125356406513826) (lf 125356406513826)) (node (lf 12470512453668972421186) (lf 8855419057754612645974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 9002956938666584981512) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624270987) (lf 981880387217866798) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 113254932676648) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675162) (lf 81371108990996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 7453376408669798318116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876947) (lf 1008923977362178134) (lf 10268876947) (lf 10268876947)) (node (lf 8120508441) (lf 112163609231406) (lf 8120508441) (lf 8120508441)) (node (lf 1990851) (lf 1044928579018416170) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1044943972449714246) (lf 3473695) (lf 3473695))) (node (node (lf 1279072873855819796) (lf 83567179038744) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 118211393151111) (lf 1117005965339246656) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1044956066809110620) (lf 16846250187) (lf 16846250187)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 981891931351760920) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1008892084880932892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810629) (lf 122609103093823) (lf 1810629) (lf 1810629)) (node (lf 16712130743) (lf 8117333085738890510356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 927841589735833654) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 123158993305640) (lf 7852171315) (lf 7852171315)) (node (lf 14832853197) (lf 1004411579561197604) (lf 14832853197) (lf 14832853197)) (node (lf 8658067577) (lf 1044925280752042020) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 684626312492679184) (lf 10268893331) (lf 10268893331)) (node (lf 16980074653) (lf 1008918478797406260) (lf 16980074653) (lf 16980074653)) (node (lf 15638241445) (lf 891820484734795844) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 1319067) (lf 819738699360550936) (lf 1319067) (lf 1319067)) (node (lf 15638012041) (lf 138552156946556) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 927848736091652124) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 8265105201110486532124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577650887) (lf 891787499385962504) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 990873289130475540) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 119857706909760) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 819754091852234796) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 1098983323445657636) (lf 794719) (lf 794719)) (node (lf 1157563659344281824) (lf 9002812842170206535722) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1677893641) (lf 1008916277358231568) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 1117002670965456950) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1098986069003329604) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 4362346525) (lf 1134990677303099416) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 1117015866312949856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 7231871349203642138632) (lf 7852679251) (lf 7852679251)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 8855419023669752184856) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1135043459230433400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 882780301003620360) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1138699) (lf 138549404860456) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 837769590141796392) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978131) (lf 860285395295158292) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025499227619420) (lf 7231925407792333471780) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 123158994116704) (lf 14161240211) (lf 14161240211)) (node (lf 3691323417) (lf 131954818023468) (lf 3691323417) (lf 3691323417)) (node (lf 106994141370981130044981282) (lf 1098969576328912934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 9002920932959310135346) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 810731499300388888) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 123158724870208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621465828) (lf 111057922941002) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 89620398571544) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 9298167937122211463254) (lf 14698602707) (lf 14698602707)) (node (lf 139104664461493) (lf 1044909887589253128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758505099) (lf 1135002774548742190) (lf 13758505099) (lf 13758505099)) (node (lf 102816619602099) (lf 138546787123240) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057755) (lf 1099000914557960212) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 891802893421166628) (lf 2105567) (lf 2105567))) (node (node (lf 99516339658901) (lf 1080983768276009050) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751532957843482) (lf 819754092523339828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 990907373990936658) (lf 3195173) (lf 3195173))) (node (node (lf 1319069) (lf 1008889885857513496) (lf 1319069) (lf 1319069)) (node (lf 8486430125394151096454) (lf 1080987063388209216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 1099000919389798492) (lf 68727060930605) (lf 68727060930605)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 2751782921) (lf 112163609083932) (lf 2751782921) (lf 2751782921)) (node (lf 1613973) (lf 1004384089891045384) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 801722104780570644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 1135007172595253302) (lf 5301723143) (lf 5301723143)) (node (lf 3557072917) (lf 981897974504865832) (lf 3557072917) (lf 3557072917)) (node (lf 139103053766813) (lf 945846088077295652) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 7453250308979743342630) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 109960826781712) (lf 12282159251) (lf 12282159251)) (node (lf 138550948823196) (lf 8855274924974350483510) (lf 138550948823196) (lf 138550948823196)) (node (lf 1099005867796758692) (lf 945863686705791044) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3195187)) (node (node (lf 1826977) (lf 8043600154838469885976) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 1080977173689270350) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 6125057697579801018376) (lf 16040714415) (lf 16040714415)) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 1008913529384468508) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 9298239962830412316700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843415) (lf 1004418174752014344) (lf 1843415) (lf 1843415)) (node (lf 16980599027) (lf 1098959680724369428) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 131952334995520) (lf 10805715081) (lf 10805715081)) (node (lf 7986405427) (lf 109963377033260) (lf 7986405427) (lf 7986405427)) (node (lf 1843423) (lf 1004396186532397094) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 882798992701292586) (lf 3219847) (lf 3219847))) (node (node (lf 88520954912905) (lf 1117004867438575632) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 8265123229802647207990) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 945864779774967878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)) (node (node (lf 6509830169) (lf 1008916277895102488) (lf 6509830169) (lf 6509830169)) (node (lf 14832738507) (lf 981897982155374670) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 747672312182259720) (lf 7718199347) (lf 7718199347)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 963882480644571160) (lf 15100813469) (lf 15100813469)) (node (lf 7449731147) (lf 981902380201885782) (lf 7449731147) (lf 7449731147)) (node (lf 16577880275) (lf 7453250292487068925960) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740061028098951421958) (lf 100066497314856) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 164933992292394) (lf 13422133288) (lf 164933992292394) (lf 164933992292394)) (node (lf 1843401) (lf 74774039224328) (lf 1843401) (lf 1843401)) (node (lf 16846315707) (lf 7748380198661611896868) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 138551552344128) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 13422297132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8657838173) (lf 1004410480183771174) (lf 8657838173) (lf 8657838173)) (node (lf 3326211) (lf 891806191956049962) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 702645107438092312) (lf 1269787) (lf 1269787)) (node (lf 178127595151426) (lf 9298167919530025418806) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196222757368004648) (lf 108858899480639) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591))) (node (node (node (lf 1597575) (lf 89619861667856) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 9298167903037351002136) (lf 55528357437477) (lf 55528357437477)) (node (lf 184725470445646) (lf 8855419053356566134862) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712114419) (lf 9002902895471056437256) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 119857706909740) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 1008906378532012072) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 7305793448880598712356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182728842672787832836) (lf 981897979403911246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120705077) (lf 123158993305644) (lf 8120705077) (lf 8120705077)) (node (lf 1876131) (lf 882798991828877354) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 891820485607211076) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 927825091356852248) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 119860458373184) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 837759151089598488) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728709) (lf 9298276025712291807322) (lf 1728709) (lf 1728709)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 13758603397) (lf 981883685752750132) (lf 13758603397) (lf 13758603397)) (node (lf 8929061901273753084066) (lf 123158724870184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1567305453124927516) (lf 860285396368900132) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056383) (lf 9002920925262728740900) (lf 2056383) (lf 2056383))) (node (node (lf 10537312389) (lf 1117015863829921888) (lf 10537312389) (lf 10537312389)) (node (lf 16845856939) (lf 112163609280564) (lf 16845856939) (lf 16845856939)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 270351) (lf 810731500105793560) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 1135043453861691456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 1099005867393450088) (lf 7584211023) (lf 7584211023)) (lf 3293533))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 927853683893977116) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269451923604) (lf 1004393985495842824) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130805) (lf 891794097328144404) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892722831) (lf 1116999922454822970) (lf 13892722831) (lf 13892722831)) (node (lf 12148170901) (lf 1117012562409111592) (lf 12148170901) (lf 12148170901)) (node (lf 123709890863261) (lf 1044940127917113380) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657838145) (lf 7748515307749944885286) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 900819990696345616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 1008906378532094006) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 1044942878508122180) (lf 7449927751) (lf 7449927751)) (lf 3473723)) (node (node (lf 1237135) (lf 109961363849240) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1080981571735781462) (lf 129206509478091) (lf 129206509478091)) (node (lf 8657969261) (lf 7453223270889304653832) (lf 8657969261) (lf 8657969261)) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 1008894837687255184) (lf 1117004867975446552) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 131405532717255) (lf 1080983771027472474) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 765686710691774472) (lf 16309182643) (lf 16309182643))) (node (node (lf 110511187435657) (lf 13423108136) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594852366) (lf 136347495268392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1646745) (lf 860277698713649172) (lf 1646745) (lf 1646745)) (node (lf 9298289549712696230074) (lf 9002758795676143108132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 113263120769102) (lf 10134659219) (lf 10134659219)) (node (lf 4362526773) (lf 131948912050220) (lf 4362526773) (lf 4362526773)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 8560280135584721895466) (lf 3260681) (lf 3260681))) (node (node (lf 3959644171) (lf 918820096091324440) (lf 3959644171) (lf 3959644171)) (node (lf 1459221259480481796) (lf 112163609329722) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404873) (lf 1099000917913403462) (lf 132506789404873) (lf 132506789404873)) (lf 3342663))) (node (node (node (lf 1335443) (lf 927831143100301328) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 85764860084252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 184725470445584) (lf 9150666037728258162766) (lf 184725470445584) (lf 184725470445584)) (node (lf 139104933028069) (lf 9002920909869565952008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400971) (lf 107214061174830) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 109963645501480) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 1004423673115541524) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 8560172045895129923620) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931263069331460) (lf 1080977171206242382) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4362412057) (lf 1135020364117164076) (lf 4362412057) (lf 4362412057)) (node (lf 1892515) (lf 1004413778987139114) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1098986069003436100) (lf 3359007) (lf 3359007))) (node (node (lf 10478164982626875818004) (lf 1116976278524985368) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127007486189767) (lf 138552156323904) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 122609640243282) (lf 7181262891) (lf 7181262891)) (lf 3277139))) (node (node (node (lf 1613957) (lf 109964250251288) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652258) (lf 9297978754052024352796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832787605) (lf 105014367084580) (lf 14832787605) (lf 14832787605)) (node (lf 16712130803) (lf 9002749779680795328532) (lf 16712130803) (lf 16712130803))) (node (node (lf 112160656195722) (lf 100066497396790) (lf 112160656195722) (lf 112160656195722)) (node (lf 1482805) (lf 113263388508200) (lf 1482805) (lf 1482805)) (node (lf 123709890977997) (lf 882795693293994020) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958111) (lf 8560280132286187012132) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 1135039060579942512) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 1117002670831239220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 122607492759602) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 778267) (lf 8264952076524132401176) (lf 778267) (lf 778267)) (node (lf 15638012101) (lf 123158994157664) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 6124985639985762959368) (lf 16175194343) (lf 16175194343)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 107212853215260) (lf 11208351879) (lf 11208351879)) (node (lf 25841543503883) (lf 1117004868243882012) (lf 25841543503883) (lf 25841543503883)) (node (lf 12618104422856248672278) (lf 882810539452432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 8117513229723985657876) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706439) (lf 113260637044800) (lf 13892706439) (lf 13892706439)) (node (lf 12148056213) (lf 1135039055815114792) (lf 12148056213) (lf 12148056213)) (node (lf 16980353181) (lf 105014367191076) (lf 16980353181) (lf 16980353181)) (node (lf 17249018097) (lf 909818391442309158) (lf 17249018097) (lf 17249018097))) (node (node (lf 1677910025) (lf 112163608985616) (lf 1677910025) (lf 1677910025)) (node (lf 1564855) (lf 112163609296950) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 107759388057668) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 1826959) (lf 1008889885857677336) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1117012567778066522) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 738665112927502344) (lf 140753663541480) (lf 140753663541480)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 1135030265090900064) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867109) (lf 9002812823478508863496) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 900803497552822404) (lf 123156241842216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452267) (lf 98960341893160) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867253129368) (lf 1004393986301149204) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889558109) (lf 8117333094534983532580) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013723795) (lf 113263389204558) (lf 12013723795) (lf 12013723795)) (node (lf 4362526761) (lf 113263120072748) (lf 4362526761) (lf 4362526761)) (node (lf 843811) (lf 105014501408806) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 9002893911361545863218) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 9150287705672744402968) (lf 12550643867) (lf 12550643867)) (node (lf 13490495621) (lf 13691846720) (lf 13490495621) (lf 13490495621)) (node (lf 136904835899593) (lf 1004423676739420234) (lf 136904835899593) (lf 136904835899593)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 1116982327450206224) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 112160655343644) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205941) (lf 8560280116893024223240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 1008901984982138926) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 123151745286184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 122605479493652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 7748524313849688014884) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 1135024766928781398) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1008918478394753070) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1044957720505810986) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 8117513259410799607882) (lf 3490079) (lf 3490079))) (node (node (lf 10537361557) (lf 109961363685400) (lf 10537361557) (lf 10537361557)) (node (lf 127007486173319) (lf 981902372551442496) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 1044957723861254236) (lf 16846250155) (lf 16846250155)) (lf 3490135))) (node (node (node (lf 1105927) (lf 1008895936929988632) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 1080949679992602652) (lf 2751782949) (lf 2751782949)) (node (lf 2007261) (lf 127558314950719) (lf 2007261) (lf 2007261)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 981884785264377910) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 131955086458920) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 909817291058266148) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 1098968476817391652) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 9150269686876188377104) (lf 10268893319) (lf 10268893319)) (node (lf 16980025501) (lf 1080976072835465268) (lf 16980025501) (lf 16980025501)) (node (lf 16443547845) (lf 1004411581708681284) (lf 16443547845) (lf 16443547845)) (lf 3408175)) (node (node (lf 1319063) (lf 900819991233216536) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 963883583377424462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 8559955857719852957704) (lf 16040943791) (lf 16040943791)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 9150566931048665137180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430036119) (lf 1004411577682149384) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 9003001981259928535060) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784712) (lf 119859854393408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098977826827436180) (lf 109963242799148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778331) (lf 1098968476817285156) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7305793452179133595690) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 1080973871396290576) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 1008918478931623990) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 6509830173) (lf 112163609051160) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 1135030264822464608) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 7748380183268449107976) (lf 7852679219) (lf 7852679219)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 9150566928849641881624) (lf 1466531) (lf 1466531)) (node (lf 7584096335) (lf 8043744299713359953998) (lf 7584096335) (lf 7584096335)) (node (lf 13724918087124272316468) (lf 9002893888271801679880) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2885804043) (lf 95668450738220) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 100059853537320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 1004400583371014164) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227553884) (lf 7305712384087305895972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 131955086876784) (lf 14161436819) (lf 14161436819)) (node (lf 8120623145) (lf 136352864600108) (lf 8120623145) (lf 8120623145)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 9002956961756329164850) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 819738698689347608) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 131954818023488) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 122609103372362) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 107212584615960) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 85766202294300) (lf 30239724216359) (lf 30239724216359)) (node (lf 16309248211) (lf 8855446081551400173658) (lf 16309248211) (lf 16309248211)) (node (lf 16980549813) (lf 1098953083654602760) (lf 16980549813) (lf 16980549813))) (node (node (lf 13758603403) (lf 1135014320159031342) (lf 13758603403) (lf 13758603403)) (node (lf 100617462112403) (lf 13691846696) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555816989) (lf 860278799299035172) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 9002902910864219226148) (lf 2105535) (lf 2105535))) (node (node (lf 10537345173) (lf 1117012567442522202) (lf 10537345173) (lf 10537345173)) (node (lf 12550824107) (lf 9150404814656219037748) (lf 12550824107) (lf 12550824107)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 1044950569519480914) (lf 3227941) (lf 3227941))) (node (node (lf 14832378013) (lf 1080947480969183256) (lf 14832378013) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 1117015860944044096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 127550597431391) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178845))) (node (node (node (lf 2617368583) (lf 89620666974236) (lf 2617368583) (lf 2617368583)) (node (lf 7046766631) (lf 927851484870721564) (lf 7046766631) (lf 7046766631)) (node (lf 2007189) (lf 860277697908342792) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 7852171301) (lf 1008919572671741992) (lf 7852171301) (lf 7852171301)) (node (lf 15101305037) (lf 1004418176631062564) (lf 15101305037) (lf 15101305037)) (node (lf 8658034785) (lf 8560054953404329705510) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 112159850037264) (lf 14429642899) (lf 14429642899)) (node (lf 16912957596) (lf 109963377115190) (lf 16912957596) (lf 16912957596)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 1269911) (lf 8264961083723387158552) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1117005970708299854) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 6272631650169745866760) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 1080953531236483100) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 9298275991627431346204) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761481) (lf 1004423672310235144) (lf 1761481) (lf 1761481)) (node (lf 16980599019) (lf 6272640672762163413028) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187977) (lf 131954482479168) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 981884780365135916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 9002893906963499352106) (lf 3252619) (lf 3252619))) (node (node (lf 10805780629) (lf 9150512881256066826256) (lf 10805780629) (lf 10805780629)) (node (lf 1630403) (lf 8855419040162426601526) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 4362346513) (lf 1080973871933161496) (lf 4362346513) (lf 4362346513)) (node (lf 14832738501) (lf 1008919579919646798) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 9002758780282980319240) (lf 16577896691) (lf 16577896691)) (lf 3309941))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 981896879154085912) (lf 10805780625) (lf 10805780625)) (node (lf 5302214671) (lf 1008923977966157910) (lf 5302214671) (lf 5302214671)) (node (lf 16577880243) (lf 7748398197666958622728) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740061028098951421956) (lf 102265520603176) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 164933992292388) (lf 13690568744) (lf 164933992292388) (lf 164933992292388)) (node (lf 2040033) (lf 122604674187272) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 8117315080136474017828) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 13691846819) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161190) (lf 113254932676652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 8560199070791429079082) (lf 3178761) (lf 3178761))) (node (node (lf 1946378259) (lf 702645107706527768) (lf 1946378259) (lf 1946378259)) (node (lf 178125514752004) (lf 9150666024534118629430) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860044840) (lf 108858899685446) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227975))) (node (node (node (lf 1204363) (lf 89619861864464) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 9150666008041444212760) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 184724396556304) (lf 9150566958536455831630) (lf 184724396556304) (lf 184724396556304)) (node (lf 136905641320629) (lf 7748542312855034740744) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9814001136677396004875) (lf 123156241842220) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 16107552912) (lf 1080963973643681832) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 1004413777510744084) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050869) (lf 7453367401470543560740) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182836931263069331474) (lf 1008919577168183374) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3557105689) (lf 131955086458924) (lf 3557105689) (lf 3557105689)) (node (lf 1925351) (lf 891817740988891178) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 909834884116725828) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069845) (lf 981868287690604568) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736546106338197510) (lf 123158993305664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 1044950569250971730) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 878304192119652376) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 819740898383806492) (lf 127005875364007) (lf 127005875364007)) (node (lf 2007251) (lf 9150666047623862812768) (lf 2007251) (lf 2007251)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571773572) (lf 1008905283517022260) (lf 85771571773572) (lf 85771571773572)) (node (lf 8929043885775664726162) (lf 131954818023464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861148) (lf 1004400584444756004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 8117513238520078680100) (lf 2023663) (lf 2023663))) (node (node (lf 12147990677) (lf 1117015865977405536) (lf 12147990677) (lf 12147990677)) (node (lf 16845856923) (lf 927851486481334324) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 1004423675128807474) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 516129) (lf 900818891721572376) (lf 516129) (lf 516129)) (node (lf 15638012103) (lf 113263389507662) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 134148204101727) (lf 7584210991) (lf 7584210991)) (lf 3342685))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 981896879422521372) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 860280996443275272) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 9002902902068126203924) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745222795) (lf 1135014320964337722) (lf 11745222795) (lf 11745222795)) (node (lf 16443154611) (lf 1080987063388209192) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218653) (lf 1044925280483532836) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 882796793678037030) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 109960826978320) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 1080963973643763766) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 1564823) (lf 112160387104792) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 1117010368754810966) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 7748371176069194350600) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861)))) (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (node (lf 303139) (lf 1135019266484961304) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 1135026966556016730) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 9002776794681489833992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 684626317392527492) (lf 13423370280) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 138546786959400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2039961) (lf 738671709124853780) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 7231889378995314442276) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 123158725419104) (lf 10403094675) (lf 10403094675)) (node (lf 3691421737) (lf 136347495432236) (lf 3691421737) (lf 3691421737)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 990885383758381098) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 8043483061248158040088) (lf 6107389979) (lf 6107389979)) (node (lf 13758963909) (lf 1008918479200059450) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 945866978798223434) (lf 136904835915977) (lf 136904835915977)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1008895936393117712) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 819740897712603164) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 8117513223126915891208) (lf 16980582645) (lf 16980582645))) (node (node (lf 1663115) (lf 112161864310830) (lf 1663115) (lf 1663115)) (node (lf 32439284441139) (lf 13422297128) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 1044957719029415956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 882795694166409252) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657363) (lf 1135020368882270286) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705065) (lf 981902372551442476) (lf 8120705065) (lf 8120705065)) (node (lf 1990891) (lf 1004418177033715754) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 909835983628353606) (lf 3408159) (lf 3408159))) (node (node (lf 1279072873855819802) (lf 1134990677302902808) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 113812943986823) (lf 963883575726948416) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 1098993765584724050) (lf 16040943819) (lf 16040943819)) (lf 3293523))) (node (node (node (lf 11074183301) (lf 112161126023192) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 109961632284700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443400389) (lf 107764958093380) (lf 16443400389) (lf 16443400389)) (node (lf 16712130791) (lf 747678909252026388) (lf 16712130791) (lf 16712130791))) (node (node (lf 112160656146564) (lf 107214598045750) (lf 112160656146564) (lf 112160656146564)) (node (lf 3557187621) (lf 117661435084840) (lf 3557187621) (lf 3557187621)) (node (lf 139103322218715) (lf 1004410480049553444) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 990882085223497764) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 1135043458626453624) (lf 5838675991) (lf 5838675991)) (node (lf 12550840477) (lf 927853685504589876) (lf 12550840477) (lf 12550840477)) (node (lf 16443580645) (lf 1098983324385181746) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 778255) (lf 9150395792063801491480) (lf 778255) (lf 778255)) (node (lf 13490495625) (lf 131955087179888) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 7305577260705321746440) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 109964250284060) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 1135019266753396764) (lf 58827026571307) (lf 58827026571307)) (node (lf 12618104422856248573974) (lf 882780300131205128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 945837292856688660) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892968591) (lf 113262784528448) (lf 13892968591) (lf 13892968591)) (node (lf 16443154597) (lf 1135043453861691432) (lf 16443154597) (lf 16443154597)) (node (lf 9298167940976811278492) (lf 90167202013220) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249018081) (lf 1044926380263669798) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619751945) (lf 927851484065415184) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 927851486615552054) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 122608700719172) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 8191210140627507527822) (lf 1080947480969347096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1135026966287581274) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 9002749773083725561864) (lf 1990771) (lf 1990771)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 8043744270026546003992) (lf 1351843) (lf 1351843)) (node (lf 1071978770998050958) (lf 1117024662674407536) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 7453367386077380771848) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 900803498022609030) (lf 131952334995496) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745419407) (lf 109963242799144) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 8560054952304818077732) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161207443) (lf 119860459233370) (lf 14161207443) (lf 14161207443)) (node (lf 4362526745) (lf 119860189937708) (lf 4362526745) (lf 4362526745)) (node (lf 942187) (lf 122606687453222) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 891810590002561074) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 9297861658262689251352) (lf 14698127515) (lf 14698127515)) (node (lf 15369609413) (lf 113263120072768) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803273) (lf 1044946171204460618) (lf 136905372803273) (lf 136905372803273)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 1135014318145765392) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 1080949679992406044) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470512451469747699730) (lf 8855446079352376918102) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 990866692060708872) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 1008913530592428078) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 131948912050216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8117459195324550135844) (lf 2105591) (lf 2105591))) (node (node (lf 12147925139) (lf 1008926174237950042) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 8265123225404600696878) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 93465736896554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 990902975944425546) (lf 3522847) (lf 3522847))) (node (node (lf 1286299) (lf 927825091356885016) (lf 1286299) (lf 1286299)) (node (lf 8486466157489772093634) (lf 1080983764853276736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 120953527591004) (lf 15772246187) (lf 15772246187)) (lf 3539287))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 1116978477548437532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810581) (lf 134155384815679) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 7231925398996240449556) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 1008906383028650038) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 136353133035560) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832853149) (lf 1004413778584485924) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 7231889380094826070054) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282175639) (lf 9297843639466133225488) (lf 12282175639) (lf 12282175639)) (node (lf 12483723420) (lf 8265069185507607035956) (lf 12483723420) (lf 12483723420)) (node (lf 16443547813) (lf 909834883244310596) (lf 16443547813) (lf 16443547813)) (lf 3522863)) (node (node (lf 1319055) (lf 918834389742698520) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 981897981886939214) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 666607518889443336) (lf 16040911055) (lf 16040911055)) (lf 3260771))) (node (node (node (lf 7305658333200028598407) (lf 981891931620196380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 9150593952646429409308) (lf 102816082649227) (lf 102816082649227)) (node (lf 16577650839) (lf 909801897895477256) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 1044916484659019796) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187983) (lf 123156241842240) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 837769590141796396) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1099000915631702052) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 1117002668415320080) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 1117004869988712502) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 2214797329) (lf 927851484602286104) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1117024662405972080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 8117315064743311228936) (lf 7986896979) (lf 7986896979)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9298140881439586730008) (lf 1351717) (lf 1351717)) (node (lf 6510206993) (lf 8265105228598277226574) (lf 6510206993) (lf 6510206993)) (node (lf 13724936101522781798452) (lf 7748524298456525225992) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5033287691) (lf 100066497314860) (lf 5033287691) (lf 5033287691)) (node (lf 16174669969) (lf 109963377033256) (lf 16174669969) (lf 16174669969)) (node (lf 67626206978123) (lf 882810540257738772) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 7453286336677250744356) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7748434236364146507923) (lf 136353133650040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623129) (lf 138551887888428) (lf 8120623129) (lf 8120623129)) (node (lf 1925349) (lf 860285396771553322) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 9003001997752602951730) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 83567179005976) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 136352864600128) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129425608) (lf 1098989367538212938) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 783715955561054232) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 109961632120860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 6125057704176870785044) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537279621) (lf 819754099167117364) (lf 10537279621) (lf 10537279621)) (node (lf 133602945179827) (lf 113263120072744) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 1004393987374891044) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8117477209723059650596) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 1135026965952036954) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824091) (lf 109963242897460) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 1004410480989077554) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1044956067077619804) (lf 3260709) (lf 3260709))) (node (node (lf 1286293) (lf 1116976278525018136) (lf 1286293) (lf 1286293)) (node (lf 8486466157489704943750) (lf 1135030259721961536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 127558314983528) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195229))) (node (node (node (lf 4764852231) (lf 89620667007004) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 981894680399265820) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482309) (lf 738665112055087112) (lf 16443482309) (lf 16443482309)) (node (lf 8121131113) (lf 882786898073387028) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731956875) (lf 102265520652346) (lf 9731956875) (lf 9731956875)) (node (lf 7852171285) (lf 1117005965339246632) (lf 7852171285) (lf 7852171285)) (node (lf 16980386013) (lf 990896932388569124) (lf 16980386013) (lf 16980386013)) (node (lf 8658034753) (lf 765703203366191142) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 1116971880478474256) (lf 12282159239) (lf 12282159239)) (node (lf 16912908444) (lf 112162400370742) (lf 16912908444) (lf 16912908444)) (node (lf 7986815079) (lf 1004418178778546244) (lf 7986815079) (lf 7986815079)) (lf 3309875)) (node (node (lf 1269903) (lf 8855256894083166552088) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 1135020369217814606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 6567779555349635563528) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 1116999920441557020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 98959536521256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2040023) (lf 1044909887320743944) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 7231871364596804927524) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319057) (lf 136350381572160) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 1008906378532012076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 7453376411968333201450) (lf 3285391) (lf 3285391))) (node (node (lf 10268876937) (lf 9150593946049359642640) (lf 10268876937) (lf 10268876937)) (node (lf 1663171) (lf 9150566945342316298294) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 990900776048754758) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 6510092321) (lf 1117002668952191000) (lf 6510092321) (lf 6510092321)) (node (lf 120960038027460) (lf 1080977173957705806) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 6567806576947399835656) (lf 16846332147) (lf 16846332147)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p26948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfde1bf83f687e30dfc1f843ef86fe0fba20ac5010829104e28084128833140420c430786da0c1a185c36d06150d361b5834c84a30864128424d84320932129c21904a509fe10d827e8587087416142c7843a0b1a220c3810881092e10c824a877b0df41de447989fe11e2182c36d06090c261b683088597087416542c5843a0b12164c21d05910efe1be83be87770df41dd43b786fa0eda1dcc37d07710fce1bf83f287eb0dfc1fa4f538b9e3d4a25bc4fd096d12ce27e84b2896313f425844b589fa12d27a5c37f1e95142627d850881d70df4075500984364022179c55705e508de10b82369f7b08747de478f86da1e3a127c579049d1cbe39781d0a08b00f41c650439ff20e32820c54f0b3614a432047b58fa21ed281fc61d207b0e3481dc77f0ff940e6082838aa06f0a4c058827ca06b1c743fe40eb80ea15e41df40e781d6039c01850338a5600947e8502f89e61b942835013a05e404c4d08317153d404e1969012a0630cb418a8988a05f27945ae831b155d40b610b8045202e147411a41ad83e606240d6472b8eea1caa7e3c1ff1f8d40ae10381829d933b241e68ea8a05315bc2cf50278b9a172c29b502586da055c1824805900e2012811d023204a267c18c899ca04b0cc418f8a9ca0470ccc18e832f13a540862b7859a9feb15647fa501f8eb21dda554c6b70d7e1aaa1c5c373007a04a47fc838a93c32aa44f04fc789e61b942838fc71ea140760248f8296d3074c0ee81828e971da43a54aa996d20cb418b8aa896d32ae418d8b68a037076c0f4818293c327844d6831513e14066010808ea02f01a412842b5842a0ad280ac2010305404e4ea831513c940463f1870f8f921c3a807c04302fe0252806c30b02ae057c04a500b843215bc12650098b6e02dc13f4239842e155c1748238a00f14fc2c245d98bb2175429b4f4d8a7e0e2a59ecf4d200e402459d83311679402618b831f1685401e7a689cf13860c644e24c19981a306425d8c10a00b0dac2ff860306993fee10b8ffa8eff1f243bf42378ab2014c11b5003820e00ec1708f910e3604a238ec7c90e3940062f585e90da108c602582309fff08740aa811504a214a416347ad8a96083c3d687a70fe2202439f87f704563ff6199861c9ff7012c11c4ff98f021c7e3b4871e9fef154c2f64ff580a608d27f9c5270a521a327f2c51f0a421a327aac5791ea90dc636b836303fe0dc2179c21705e63f921c4c3730a8a0e227f8c7490e713fbe2a98eae9fdb034437386d09fd70df428084ff077d02ce14e80b301de0fca7f4c0a504e51d6640487589fcf2c942dd8c149fcb013c11b4fe384c2096c73f4eb19d62152c2a38f2c9d633abc2a18eb09fc304742204fdf80720e2403f8fdd8e121de27edc03907113f661be806f01de0efa127c21900ea0a641274fd7815e0fc27eac19703260fc27e9c4ff02ba00c40c881ee8ea71dac391c81b0ea519f63e6867b90221c8a068c67d0cf614da066c0cd002e03427e8c219049d3f3e05783f29eab08647aa4fcd8b660fcc1f780290d0614da20bc50101de105a7e5c0af07e93f26341843d09653f1e3b887cf8fa21f3a7e2c5531f87012c11a43398cf2063c19c4fc186d61a242e586d09f7f13f41b5868b0da10146028839a9f7b183408e82c69f770b64082812a9f730cb418d8b5e9f6f15041154fb58ace018c1d44fb384ae08a47d8c0811f5f1cec384c80b0e113eb634086d09f571ba43554fa981e6032a7d3cf970e791fae13282288dfb1dec2f186fd0fd616fa7d2c6f70eed0e161b983849f471a6430f4fa18b4e16fa7cfc04101fa032a7cec1a502550e361b9838c9f370e242e08f998ef63e5e40087ea81f706ec07d80c68dff1bfc3fd861e8f1f19640b1830882f71e3c404877682eb05ec0ba81ee9f2b152401e838c9f27041c0954f918a960b841164f8f83ea0744283872d10361f2a7c6c3790be6041c21c4f8b82561c6e39f86698fe21c6a331c6630cd21b427c4c04d07353e1e1e980969f0b19fc25942338aa608ca7c1c0ad018d026610b821b1bb9025e04c8015012d3e06333866f0da11fe6203840b1e5d1c0e2d385c08df714f4384870f0df61c0c3fc87e30c3a14442c24f7d85de0b8c72e4007800e00147be4f7f815a0a4413e410f8296009c08680ff018d0436087810d03dd3dc63ac88090fed1d167b88744882f176c20b4f6780e600c2004c00900063d9a7bec5f505693dee0ab81829ef3140420b478b8f921e2a7bbc29105493dd6404878e8f07155c0b046f78dee1e0a7b9c0070002158c11f4f7190121f72749c5a90b4e3a4a3a4c8090e913dbe3c287909def16a42d38ef69edb1bfc3d64f6b801200047b4c561074d1f7e37d87de8ebb1bfc3ae47858df61e127b3c5a707b93d963c988010f553d8e2a982348e8f202c3a34f618a9e15447584f5f842e08c23cbc7030f2d08d610b82349ebb20243a24161842e08e20aec15d02c200c27adc15f02b600c27acc15502a600c27abc67f032e12ca7aac07504a13d4e27e83e3082d3d461b183709e9f3d3c192830d06422aa27a7cf4f16d20c3c55c4f4f86260ca454e4f4d9e9a3d3c195831313a53d3e7a68b69062227c27a6c325061a0c8c4f04f4b8326065c1fa4f498a7a197c30c4229841e08a27a3cbcd084625b242cc323064a21627a2c06d00e207ba1c3c373070d) (q (ReplayFast.packedGroup 6 0x1b2c32f89ce8d971af4365867092eb25cc67e8975059e32f24bac97319fa25d41698d1892eb25cc67e82f305a2324a3c1c0450f0525ce1b5836d058a0b0c86185210c06006464981611a320b8465e467786ca19dc3ea496f92ea25bc5ec842112e525be211841d12dd25d64ba8bdb083e2fc2871c03f21170e1484582288c0f182c30350e18cee1a7286fc6f120a1437631486390bb1429e01b82610a960b747d7c0831f5e08aa7b3c0590072020c54ccfdd070d064e0f781171ecd06460d0868b0965037e36b8a988117037c07080308113064c0c8808b011200c2104c2090dd6429a86dc38f08c9436626081aea1af053c322846c8e6b1d0c39a49b7883a26da849c54d0719168e0c485a3212542a67ad8031057a0c2282bc1f5031612f482b85069fcf3f9c6084c2f82c611e208dc4bb132d045e08d811703dd30a61b5819503dd13462688508930703b42e790a89303260c20f8c2e92ff28ac25d8a1c92fb25f46238981083e30b24bec97d08461084614497d92fe10744be50d58bb603bc20c50d388462fca868c33b21a23d4282dc1ff04d619e40c7905b067643463b1876ca19f1d4c146507783fe416a3b3cbf312ee107c5ee45a38ece06ba2d0c38f09d241da0a0c5a10a3a168a099c133028200c2866c041018d432e02c8240a19316d413f50c78cea1a72862cc13098229b2861c11105852a662838a990d35430621d86bf09653e8e1c0837f0961054e0aa8153018a3e8a85fc3e3217b1ad435c90bb896a42e60ef8f78902f205c0d747678e521d9a85bc049018d42d60ef84b4a16717bc39b50b18fbe1de2848c205212142be0218067006142b6033808ea09f07cc83687710f9e130480b420b84161bac82750ab8aae3fea854c3af0831429e2718508a14b0814378904aa14708142729090a1433d440d787290ee1427e845838c9fa702fc7e9509d8322064c018509b83de0bf414e46078c0e1b4284cc04f02c1425e2c290958fbe1cea849c1890cee0cea848c6f10a11423e7a8869d0ff61db209cc139025e00c27a9cf5307c603b407484b1087e00c2273c6eb09cd423637584e320a1422e3a18780a11307940c150879eb60c2a842c68b096d420e325815108dd42060ab8308902f1cac40b507f8c521aaa83ec0c306bd41ee0ab830aa0f315bc83a507787c60ffa83ac0691fa141ce1408e36a0e317442f6506f8ade3f42836c6d91ea141ae0cb84b4a0d315e41de44a5831612fc33a84a4a0cf0f8c20b50658416418e26e8508a0c3068434584b49efb3df440a505f83e641363718f5089cf139c826505d9ea20a1c3a7876ea0b71b947a850598c721aaa82bc67d035d41562a7859ea0a702bc067505184161422827c4df0a11400e0229002a09b0814284504b83821422824c0670125411e23d83bca06f17241474b4d8ade3fba5a1cf6d0ef9128e33a84a295331fec3e649cf969a273c5a1832d1531408e3bf8732a01b013c801c55302c1273e24689ce9fff019c020808e80cf019403381ee9fd31c043994fdf8b760a1a7edc1d10fb13f362e784189f7701040638fb7803e023a7d9c549207d3e8e05e80309f37173c2f64f91808a3d7a7c7c6d70982141a7bfc14f1ed13df63e78506821f01240874f6989e63e3a7a6c3731f3527861b6900c8f5b0b743d6482386e63f7a059c37f0165208601b8fb2903f150c7d1481d80723d3240dd02313c120660ab8ffe9023083c801480f86e63f6a405c5ad1fd120261ba8f68900f00ec7c84801841e3eda07dc04101f51fce1bf8fcc8fa300f47dd47c985da3df23bac21b1efd0ac610a82b0851b0da41464275842609d2139c21304e50f861bb83e087470dd41d143a986ea0ea2120c211048108fe108823e84870844121428f86d20a3a1eec37707b908ae107822a844f083c113422d841e08b215cc21505710ade10a82b6856708541594773807a0e1a21bc379086d0e961ba83a4874f0dd41d3443386f210ca21ac3790869129627a84a48e5b1dd439647698eea1dca3abc7750ead07463e881d08e531f4439447158fa21c52009c76900251d0e3b487428e231da438847618ed21d82380c7c90e011f163e487c48f471f243d147af8f921eba053c7f3014d1d3e3f9874e8f67201c3d947fb9022203a3b1c8110ec51d36408874c8fab206c3ea470590361c123dcc81b0f711fc63f887fa8f871fc43e147c190021f023cfc8010f3d1e4e40087928f3b202c3ce473790121cda37ac8090de91e9e40487a68d67208c35947db903a1aca3ecc8210d651f5e40f86b28fab2064359451b8fae146a3e9c7d50a351cde3e9851a8e6b1f6c28d47338fb2146a0e8c73503a11cc639981d08e5b1cdc0e847138e620742382c72d03a1029e38980a680271c1400947018e02004a37cc6f900251bd637a801286770d9419d44a389ea128a236c4f708d911be27b846e87b70ddc1ed43df86ee0f7a1ecc37707b110e61bc84388a0f13cc283502f843640da80bc1ff205d3e1627e8f849fdf086480b4fe18aa23fba118c21704613f561bf8fd49faf0dfc7eb4fcf8c1a3f827e5c37f1f953e561b98f9486730d9419c4233842e08ca7e4c37f1f9d3ed61ba8fb480a30dec0284f8986f63e227abc4fd1f91136e26d8f569ec3154c7b0429d86de0a7220dc501083509ee10d827a84fb086c13e439b86f60e6a257c4fd095d) (ReplayFast.packedGroup 6 0xf2489050cf81ba17248674c3389fa14047eb4c1d89f613fc27e8501186230cc20e8c1ca2a3044c220514f8e3e04aa89cc3811f9d44be170822aa24301ac1dc508f8db219d4847506980ea41a208dc98f023626427d6c6e91f59443e8588582a2131bbc82850fd866a09fa87ac063047d43ae1488fd0a18715b41dd5095867a40226b5c6c1095d35963d7875e9ab71b1c2f64d1f8cfe12ba680c5271fa133ce29d9141212a08a2662c5a70bc616fa658c33d0591327e2b0805b074d326e2b190ca992f15842c24c8d8f6231b638f8128985f196461747ed807e08b23a3c22b04821d1c39d475d8eba001c16190fb18da153401f909f0a9a00fc3f64c6d98da32c416a8d4a98db153401f838d0f021d0c6368c9b192e0a046624c6d85aa347c1408c8c8ebb001c16186cb1a76327c17c86cb06de1d7412b90fd18d91d7601d82d5020a337c6b884471ab617ec15a875d0e7e35ac1154cdf8a9617d411582b50eb21ce266cc1f30dbe4282668c1f3214131660858c58998b153401f82cf045932362a6803f071a1e043a182db045931662fd8438989b34043ec47ed86de08ac116913905410ac63f887ec84e30fec87540078586001c665405d8422027402e8012800f001c2a28cec814f126421c4007998a029c646800706d606361668af2800f3234003810b08923362003cc8d000e063422e8cf2831b1b2c17c85f518b1001e897845d19e643d436582f90bea001c3ac87f70c3a197c67283d302fe025a053ccc50d960be4082803d05a2337c66c90f5014e04a438b8759056a17d42238cf2814f0b4401e81050d960be4626817102d605cc62e8041031a35941e48cd100c6029a0c6cc4d00aa01ac66880a78d96159c1b9821106c20e343bb86f71eba1d6437a83a704860ac40c68403081609c4053873099bf0b4401e81050d960be42fd8c59856a443c3af42c398b20b0c8618cdf05ce33ca87ac6cb01e603f462e805904b644a26b2c16702e6024462e4cdf98b20b0c6b290c31996337c6764cfd8dea1c5a66fccdf05ca323266fd10919b217cc16690f50ffa187c347836b0d3233f466f50c3a2120dac1b690c3058a180c1b583570382119287ac77f1f2937060b9838a85870b8c1614d6598b2370429e85491aca3f146654dc198b243d429f912119e63f146e051218a8a0dac1b68603058a0ba467650f5855a332c87a82e91ae1316662c854d1ad7151c6b54c5998b244828a4c019004e032a8a3c5a90b7d445e00f80ca98b345248a386cb04aa31648a486cb007e095416d9116a29b006401380ce98b303cc36580fd18b2452e02c9128a27343ec365825701fa44e28a4d147193e448407982ad229200ec365825504561d04387807d01fa31b203ec05902e601f28a4c2cd05c243d28a3c36b06da0b9486151458cbe18728a1d09f10013e9e2b0805b0b06020421083a69a173e9c2df46cb8d9e1af43658d0aa283158489fc5e30b0544f6040913ba022160a89ccc670502320a89bcd23050235aa7b7c40300123dbc7b551358ac2160a899cf6f07b944c60838128997b1a6465e4f4d8d323d32897c03f00723172896c1bf019d44ae3368598a25300e41c68fdd01011e2e3c58732a24f099c01c87810ef21c443ef8083063e401a892c7110105448e18f833115f144861b782a09a233444549511f80b6020a88ec03b02e609847d7511b8a5e1902876c7df21d9446601f9117a13e08aa88ac05b02e6020a87ac36b06da35c487a8d3aa22716a439b46cb99261b2a888c5ad07b91e2621b8f6d0f11425e2a090971001340627c80dd03a11c6e08282d50e351c06380874099270db41b7900a98c700ec16d81730e351b2e6318c930d96116c6804cf98d1e187a65ec547045a3e9c38146cb99f243e465e86cb059a153401f909f0459443e3bf838ca21b15841d150eb894e3f2a872c06b0779345605285ad07bd33e687c8cf9197933f60e0835c98c733f487c8cbd00761b2c1668d1518c643943a0871d02e604a2872cc6321f232f401d90eb21c9442e1e68140a1cb43e465e86cb059a09841154d1586de43f2685c36f21c933e687d8cf90502345267ec107020a342c67e910986d60db4883c11d0c1a0b2a882c551079a3e22881cf970b8144065e0831f16cd43fe2ab8234a1fb03f415050fb86d60dbc5f84b01961e0c5c58050f98d9e1af41b78fc521c93ff67fe8128a1ef04a481a861ca1eb180c162471b82521c6c40050f38ac243c602d83a8a1df00ec094871b045543b62b09006a12700fc84950e98bf6042c21b4b39939a272c25d89d092eb2ce411549738fe21872365c6cb19fa25cc4ba4d19845a2ce630e8b318fe21cfa365c6cb197a0dac4ba82d519262bce0df835692eb0db41b7897516620dac59c8af304d633e45f8c0ad04f51b2e85582c319fa08dc68090e912ea0db468c86cb19262fc401e90ed167617d415a875f0eb21c743fb812906621872161c36b06da0b14161852100320582876c97305b233f2365cd1906d60db486186cb05a633f2874d0ed1a32152c2a490e8a1db43bc8768cbca1df14e47fd50ed8a9a116468050eb8a8e3452874ccbd046e3402873c5f50c3943962f682a297e30dac1b68101020a0b0c67e497592ea34442478bf09a23344418a831b138934464cd831715292fc64ba89cf06320c7454a46cb9a32013c0b085531a22))) (q (q (ReplayFast.packedGroup 6 0x844051849900c23664324805d0f6e11ba051c50109fe360c0758d1304221df43e187770f4e3dd43c0812500be053c6198d6902f61174657803d08aa36d42238da9020e0dcc62a84f10872145c2fc85f708de1edc3da805d1b320f641ef80d9080a028c3ec872d0a0a07c4262405d8a0213fc0758d130422049402f814f186635a40bd845d195e00f42238da9020e0dcc62a84f122c6274469a83c900ba32040b780590e5a0284009406180be05ec22a8db5088e36a46198d6906e612642188d9922c634d46df85a90a8a1cda02fcc331ad205ec22e8caf007a11546da84471b52041c308812518aa1b3435d84fd0a0233a46cc80af1b7e0fdc2f683890a4e30743bb849d09361bdc3d384370a2217dc02f8d831fd601ac0b98c8080bf13ec27f84f107520e8c030805f08122f942458d49187230dc2f28661100a1f5a6a4c1fb0e5a29c25f2c4fb09fe2f8c20e8be499d330cc6b4817b08ba32bc01e84551b6a111c6d48107093210d47b6877d070d30ce22c817a94e3102428286b292af018c2b383a689df17cc4ab8f9282f7371436186bb09fa05ec6b484531b6a11146d484ef07f20e3c6cc916f1b7d13be27e85011fae366424c84fd0a022fec2018d8307822f2a175c4fd0a02100c24c8a7082f73714175803d195e11246d485f30a92049422b8db5070a1df43f8817b1b7d0bae6e28549071a1df43f8915f0be640d4175915b0c390bae6e2915f206a048421782eb0706119416f84ee8a330fec61944ef897213ec27f812502ce19742f98549071a1ddc3d38107086e12540a7877d0fe21e043a1871f1eea1d641b98c5509fa3e4c30f81a503161a3c36984ef02e60ccc18f8c8104560ad41e48ce91a92360c8b084fb0a02100c28c8f6905c62d5a28cc09f00be0f7428c8012a06b37148af85f30a920e343be87f1195e457481a861ea2bb45741958124a2cb017c37a515d995e37148af85f30a920e343be87f10c3240d681a915ca2bf37142a4838d0efa1fc43bb8759024a13fc27e8da907023f3c6a490d7089232ba86bc5f50a920b64389c1050c3a0c7c15a42eb9b8a15241c6877d0fe21e0438f87770eb20dcc0928c5509fe13f41758da907023f3c6a482150bea110c6da8449195e0b643e881050c3a07c40d382b50e26130430f471389f613fc27884fd0a0230c4611815121ae03643d9871285d737142a4838d0eee1e9c2f98439020e32bc175915d88ae36d2175c1251b8a15241c6877d0fe217cc1758dbe8c2f197424a42eb8a9205ee34c861f06561862092d1651b3236fc2d386171ad2457c6da915d1b52126400181251b8a17cc21c8011000a0f7c0bd8388824b45746d4915f1b6a45946cc84990c2e35a46df800318b235240928caf05d645d48b98ce88007169c3d58f6d0f261df41ef8003071145d609282f3195d45ce0928caf0c2e35a48af8db522ba36a48b28d99093236fc2d3803f07121ddc7ba87a707be31640528d491a6a180c0888cb0824b185c6b4915f1b6a45746d491651b3212646df85a7007a041c1c487770f023dd43d3871f07be31640928129014a35240d282cd139a34d28aecdbf0c2e35a427f84fd07023f3c6a48449195e00f408283890f021c7c09482cd05b20b548ae8dc4a2e301ac7f54617888a36a422c8dc522ca36646df86170d861aec27e8453091a36d48b7c6ab09321a645f7516d8b4e12641ec516789fe14048b346ff8dfe1df28b3c06b078a0ee28b2c4ff09fa14048b28da922ce32bc08984410a5e45ae05783f687df13fc27e850107e20fbc013852f088145a66368780a2cf13fc27e837f22ca36a47e78d49020a14047eb80af1b7e0fe41fb8d690a3e151401e838d0f021c7c09482cd05aa459a8b2c4fd0a023f5c0578dbf07f20fdc6b4851f0a8a45946578107007a0e343c0871f02520b347fd82db19d1459628084fd1fae0fe405783f71ad236fc2a285310d9a1aec2f6837f0c2e05fc8b28c80a2cf3fec674516589f61404099848d00aa25bc0798822a2c713f428080b70b6e0fda8b0c3fb1b31185e30b915f88ae32bc22a8dc5088636a408384531ad200f47ca87810e3e04a48adc2e119d20b341184a0b803e031a06dc41d1415036606c80db0de940d634c8dbe967313ec27e8b38942b13fc27e913893a313fc27e8501076e0ee4293801f07ed273619e8356939712f4503497f84ae3d9a4abd0350c3d185e8ad86c30d761aac35d86c922b619c46e28db509f613f44ab89cd12fe274425d8617139527464e88329135d273651289cd0c2e288a4abcdb509f613f408d86bb0d92456c33881e909fe457c4ab8857144628240a3849521b627b47e78319061227724abc4fb09fa046c28084bb142a283c061841f12ad457e6da84fb09fa046c35d86c922b619c40f484ff10a628745038147092a436c4f58fcf06320c244ed515b9b6a13ec27e915b22be458431e811b8236458c50c84c1143d458e25e84bf144945868ad915f1b6a07a436484fd06aa0b9c184916113b627ac18c86371439458627d84fd22c227b44ee83190c6e288a8b0c4bb13e6278c18c863712fd457e6da86c30d7613ec27e89cd139612ec4e8905908ba11642238caf1ad236a47fd8107071636fc2a38ce8a2bb42ac674515ba2b633a416d845d195d456e16690aaa2b31b0c35d91578c7a1aaa8aad13908c908e60228238a2a7) (ReplayFast.packedGroup 6 0xf481f47198afa1c6416d82dd17ca117a38cc2ad02d645c435d86c90afa2cc46aa8c2d1af21c6422f8463074219c432f82e5139d2cc6131872d8a8200fc8a14719855a05ac50a82e922e21c6422c85f307411c661318541007608ac39c820f142a0ba41bc80d90e6e169c6c442ada2e2341c03481e90d920ab41848250842b1d6410a8737056e169487e46fb8082198607e80928a2704440df814a82d713fc280816a81b315842b1857d0a260e843eb85610ac6144c1d080d9059a0b6c85586608a2703642be82dd05be144a2fbc26504551456598822a8a2717c433044c58c5e0d7a237c7090e3110de01d812882d735040758cfe81b3158c2b08cb1142a0364657816b006a0ba40838ce885d313fc2808d0d01d635f20b5c16b034f15f43eb416b8afa05ac640845e82d7158c2b083a10cbe03646578267006a05cc674800d0df6020a06cc5630ac2142c28886bb09f613fc364857d190217dc69a8d4901b20e84338865f092a0f3c81f84c481b332c464085f71a6a142c22c84c5213e28542b085651afa34d40838c510abe142c28885130a2a13c41c6838b0eee1e040b8816b0f4e1c7c21c8437025611bc0c587b70e5a03640d382e90cc2098c11541a789f614045ab8455097a069a6a4ccb1142a15842b28d7d190217dc69a81070ac6142c0b381290cd21c743be87fd1a920e8422c838d098935262858511228934d669a803b0cc134d62be85f1007a3fd42624cb18ac615842ae81e90d920c2464085f71962341c69a80351fde31d269ac5630ac232042fb8cb11a0e07a436483090aba3fbc64085f70ac2158c6588d41020a32bc674c1730ac2158c28585111b8204a4262871d08b21ff48a283a09963158c285855d09fe140407583b70aca33fc63283c1020a05cc1c584c4995f13fc2808c7501d63192640c45d0afa048461e86610ac6158428585110742197c22d84c5007e40fa62acf5d0e0d198627f85010cc13126056827c988713fc2809120984b03f404747d788ba117a392c0591f5d117e65a80130be232442a084fd0a02309422f8cbb0e4a329c8b18fd7185a32641fd8ca3050232b401f8f4c8e4b17c4648820f08be004c2a08c250bee32ec39283770fa63e5c2f185bd0fae1a6465184531959310627e850122d530962d385a9194e458c64c445f88be30262238ca897d70a44150445f8be2324400986cd0d7613f42808c091946117c6568c2d194e12642f685e3184a2fac20183c1194930b627e850107f23f5a37ec6fd071930262a085f7007e0e343bc87df0bc6098c2c145f1986617c23ebc7330f671dfc1c2472589fe13f42f985f5195244e464e45f1802630f465d853d0bee1f5c36686bb0d921404338865f0be20fec1fe8ca7194632d42f685e3188230b462d84030aca32922f8ccbb0cbe14f42fb804b097213ec27f84fd0a023f5c6538377196a070406780ad19323fd46518c0914da2f44609838503ea06cc24687770e4a283449087b3029e17cc2f8846c9883099c40790b1227d2f6e2018bda987b115c3eb4c378b4e1cda490c2130a76444a3ebc7d7124129ee163834c9303367424c8dac9243004c36186bb09fe13f428085f7196a32b429d8c3319761aac34c89811fae329c1bb85a71242248c607849919523f3c64e85f50a361fc47a44981995a32d46198cbb0d321b0c35d86ab00261b242808a7b186e12f461e80c30ce2197c4c04c3d9976004c35d86c90ce2197c53e4c379976004c35d86c909fa19c432f8c4494f732ec00986bb09f61b24338865f189527464e88a7a9867012c87f4c27a162401a30cc6990c31307622e8d7497cb11741d04a718be61872179c2f31b91208602c882093a3310c25e8c48900b100c4ab48038ac6016412f823e8fd715043f547ed8a7e0e323ebc04f05da3d7a34bc2f91a0919862b185610c9332fc0758cd28bf30e3c5ed45f789fe14042b18561192a03ac652456589fe14048a944c589fe14042b18561094334140758d54893f3d74120449d8942127c7ed440581d636221d0c4ff0a0234740758d8c83ef13fc27e9150834f13fc28085630ac205ee68780eb1b0104962358fda814715343f640618c0632c202ec0192031004e6198d6902f61174657803d08aa36d41c387770f4e3dd42238da9020e01740098d9900bf126420184390a2e0f62009cc331ad205ec22e8caf007a11546da838700ba1de43ce87770f4e1e04092805f029e111c6d4810706e6315427891631a6a084c05180610a220e841cf84390026127404e872d03f607dc2134061814630cc6b484fd1b7e15148b18d350b52084c36686bb0bda05ec2238da900be1174657803d08aa36d41c3805d08d21df43e18777024a053c08383730c22315427d84f10a02018439b85f9080a15942628c2303e2069c06c872c8acb13c427e85010a0a1f5440186610aca10745eb848b184d1596620848b17d5101627e850108121592051cc331ad213f46df854522c634d42d482130d9a1aec2f6817b088e36a402f845d195e00f422a8db5070e017423487790f3a1df43e187770f4e041c1b98c5509e2140405180610e6e17e4202850514e21acc2b2c5e11849101627d84f109fa130c61e86970bc21aca051c4690a2215941cf843909361acc28285e5084901763c08777024a017c0a7817b08aa36d42238da909fe14046c180eb1a26)) (q (ReplayFast.packedGroup 6 0x461619989eea30701c41284aa793562adc18b8aa6a30302ac8af517f83820ffa8bec3ff019545ee2dd8bd2a2f31364355517783420d32401c0751fa11d162b188030e8a160a26fc6c10d72137a8bac07308ea0ef2164c33f059145ce36086b909c61aaa8b7c5830e8a09028b5c647029a3f6a505c0151415458600a915ca2bf06dc0635145809245128aec0ab036e033a4d8c3191361456e0e080cca2a713a427680cca2a3404404044df89be1aaa8a2c1bf0296009c0635143822e1102811d0231f2945061e5806b21853f767ee880ea27f0fec7e45121815a032a67eccfd0255447608a82c6a22b17d408282b6a21f443c1c65113820a345a87fc53d228918662a1861880fb096c03e50fd8a7644fa66fc2d719bd1c6e01d871aa1b30b6c88e504b83ea4362102c205209502ce1b780b28f8307d43e04d49897a35222fbc5410bed43ae07e90cca08b14fc8224fad86d63eb286bc53b2281331629d8cc4a0b313a482c47eb806e1faa64dc25f1935134610284d0a16307cc836480b8426202a403c20f100d42860228f62987b048461e509f81ca3f3226dc4fd09b5344e0078d12a0a700fc1c6503f86b20d7c0ca834ca06b14fc4075019809a0fe48294ff1959a107c5694fef8a9e19b41e990289fd715a42b586d09f9f15bc8754faf8aa23e227c5c4d708763d7a4b8cbe912e2107c5eb4f5f832e12ca307c6c70d82183c81343b980e60ee27a6c5af07ed371603781ee9b83080c07081ee9b7f09543654db58c0e0b226d4c50101ca07ba3e0c4bd0a0d1eae3e087aa9b33174c29b4d83899a0f8c85f84b58a12074c0eb84b50d823de2372c1f50dca42826bcc0ad04fd35a635c86c10d5535260c58d3583ea06ba5ffc40317fd34a601d82e109dd345e2fa82b49a1313ec27e8be914be13045f74cfb85c20b646634a0f8976283a053c107014d33a620e8b149963041c0828d44995f13fc27e860108811e0e2d385bc834f11640d387831add3206301864098c700ec7c5822a92fb0b6c53f47838afa1f5c0d3878308b2333c2a0816b18c645043f28743103b00ec4be478388b215f42f8855718c6069c223816b1abe041c3c18c71006a05cc88a870d0cd220740944c63834e318c22c878304ce31c2631c1a704c611646674b57820e17ec168838b06360ad2249c33d0611069e29f84470926069c01e838d0f021d0c6198cdd04c625f2249c57d0fae30cc2498b5704c633c25f2c1670c912d5e29f803d071a1e043a18cf112fb0b6c115464980821922490c6dd20ad19260348c24892714fc00786cd0d7613ec280857d0c92098c1338c3318c2010403480fd0126023c249816702fe17b422f897d020e0ca41c5464982d614fc2be845d08be00f41c687790fbe450202fc29104f5003e2be800f08be17c465f84491a1a1504107816b06ea036402f8d1d0be6116c6828649071a1ddc39b8c631a2d017e2be87d7001f345c5ab8d0d02d62f94682857d0c9214fc1c6877700be343c22a8d1d0be6248468486f706ea03642d38737001e2cc62018808924305ac1ba80d922c633ec4908d1680bf2f945ab8121097211940b58be51a0a15f4324853f071a1ddc3d38f7516ae34345988c8100be3422640cb571a1a2f942be8d050c9205ac29f838d0eee1dec7cb87790fbe0dd406c9163188233ec68b85a50a3e14bc49085e30b7a17ec2c0868f19fe1974173864097cb2d5c686845908a6343c090816b17ca30b46844be589fa1404201849917ae436c5fd4b5796ae11146824b578afa14fc324838d0efa1fc43bb875909fe13f41c08fcf19fe2cc42238b571a392cc627f84fd020e0414686913919fd1c660138019018d192601e803f0be232fa174c20f100e3fc440541f7806a44520b5c16b0a7a0e8429f8459094105ae0fb8caf0afa0ba432485f102e62cc41748649046e2cc41bd8be507421c642be82e90c9217c40b581f7195e00d416681290e3a1ff48a24be588b22cc6250857d05d219242f8816b16620e845f282df07152f960fb8caf0afa0ba432481730be12d5e16c90d707152cc625081f7195e15f417486490be2155c0b9816b071620761668ffa8c9313fc280864885d315f4598845f103a1124174481d83ee32bc01b8541041e03641bc881d074217cc5f28d0716ae1cdc39c82dd0bed2d5e2d28c4116ae35e25f2c4ff0a0203ac40e83a10be60de42a0820f01b2345c63187370fba2f92631c5a50b4e3104684481d86f22cc42be845f103a118c250481d83ee32bc132854101b213fc280881d0ef21f7c5f280eb18a344fc6c44be583ee32bc132854101b244fc68b44a189fe14042504b3182d607dc657897584ca318a0b5c107020a25d4174860d02d508e6132854105b6318c006911c83ef159468382390a4e1dd469481f70f06334c59886cd0d7615f46c485ed0502098c545478385de1e0a598c5650bc636224bac4ff09fa0404083844105d114ae0df90b683ef08e429583a10e3215940fb471989fe13f42f985f505d23f3c0b541f78e32334c1078d07074214f411c85290a4e03642be8b3112ea117c0fb8c4105d235e41bc873716af16b43ba8d2892eb1c6466983a10a7a00ec170865f04c625d2598c7f70a7a0b748a2471984721474156c045046908e62be9171055a05ac50a82e90e32334c2f8823907420b7c32f8b311fea3552598c5f30a7e) (ReplayFast.packedGroup 6 0x426e8679076834f069c009412d820e43ba093c12d000a049a4eec32d062a2772694c54b1a5101f601a807c8c77153431d45f7806e17da15fc655057d3d4e32c9196900715e4401449d89ea12720c9c37d03253bbe1b7909a9dcb3e8c7a94b778bb6173c1514b5f9dca2ddc5af8baa96ef0c541978b7696bf0c745af4b5d9dde485418e832f16b948565b98315173d482670b921524122eaa90ac32f0666279a7ccc5bd1f320e120d8c0fd036148261968a0c9e07006401080949d733ae41408f02a3ff15a42a8859c964f2c84592841d164d47de2a69118a07b152401e903d0c413a167428ad4a2230cbc5114fe18ae609325b2cb65063627b27b0cb67063627ba777caaf15920c6454f4ee9955e2b2419889a099d3154c2ce4aa1963633a458c49a393462ac418b8aa09dcb2b5c558831915413b267648e3b04ba37ea764c26704b63bba744cec91d1237b2764ce8904aa37ea744c26104b63a2a742cad3083a2b326fccdf91dde3b4c12b8e3a9bf337e46f682591bf537e61328df8823f11c408f49fd83fe07d451849fb93f627f270fc47f076d2e0e5c18bce9c3b0294888499184b63a3226fcf5920550e2e08382438a920e2a0d8c4df036203dc07f82430c7a264270bc9a315ae0cc455849918d821ae44c84df99d16097c7694c4780b2016c74042438c7a1b0436386cf0d9a40041ea85cf0d720d543558351048506c662381b094a7294c6fc8deb04ba376a6fcc26304aa37e2529c26704b6098474441b18d821ae40d8863d1323114c355463b8a8a14fc769457d8a82151c2a68f2a85d315cc7e841b189be122c0d891a906aa471426f83d50546176c90a41b189be0e4c35c86c10c761aac15185db01fe03dc1a8835509be06c47e283d50487485436786cd003e008403991c503de13640d141b18d721b0431d86ab08ae137c52983c70b2a147c35c86c10c761aac15185db227e0a2407f920901ee0d446bc84b906aa148429c868f059a03cc2428c470886264417b824303620ba46f68de11bce38746f14243878e165429c82cd1c2e090c2be880f1c8515f629c8035071a00d41e3857d0a723f847b08e7f1d4e3b247478ea51d26084402c8377014a17cc08391fe9c2f385c0d8cba9036247da70ecddb1bba37946f78e9306e617cc083856700c600f410880a51fd10ba601d82e9071a1ddc3c0877d0dee1d0c3f8822d1c3a187c2f98e1f1bea20147134e1d9c1e0a0471e42438eee1df47ae87f11c3a016412185110ace187c75e4e1d9d0a484c7464e17806e0b340b98ee485d3386c70e8e0105d2385a772d2071dca0e341c58781001a1c4403f4ee59dca3b9c76b8ee905022042903c257240d485e2fa861ea42b11f48eb52138be6187a902c2572409137e62384df0d821ae431e86ab09722f347e38b94a4232a247e38a82a41f2e5419689f4a41b174c7e591d4a4172b1c55f841d1589482614c82a2a40f01647d8520580b2480e2a38fb1806e3ec4115520183161b928ffc5671fd147f602d80591dd547ee01e8fb2a3f315141c551e38a8e08aa8d9c5451d613b7674482811db9311e36086b9172718f48d942e985020ba2529c63b0ab526468f182f4918726444614a4b960226ca0d8c1b10cf61db482f9077188e2e4c36f818919a11c06052870093632c044d889be9313262452548c39186294a8fbcfc714d126261988988a3db006c01480ce973b2e6c8f68b9ca3eb12f47e351f39f8e47c643e84bd127547be2a690e2970710745e34a2197060c5c51051ed883a2e5a8f5c729035147a63188670a3cf0f8c20a51e5817603047ad4991918607e40f98990a3b71b040cc91db0699292e52583171329478e8ed82caa3a712fc8634c17a3a6305a8f0c4d50d55477e20f8b96a3bb018c12051c189ee19147ed4c37986e1ce209dc13b202941fe36086b920fd26264c58319131127ee8e089fa9efb13047be51db8d9e1b3408a919aa3b312f45d251d78ae20efa8eac0e50829474e20e8c0081c3038403b510193be0c644f74b87970e4402461c1ff03ea07ec4c5485981c2057c03b4841918621644e783311081230e46189010656212a529c9ed03e2294a5d4cba9174e10745d051d18c7235a28e7c5452251473605580a903dd3fc67f8895ca397013406351c98b6209f28ddcf59237600c28e3c2e3069906d60da80cea38b005400f80cea387077c1a64f69897a062c7b4504b8702064449f467d898219f482551c1883a27da8dfc04b1f0546f62b4859ca37704c40c151b984d20d328dbc323139d46d6184830702be3f428d9c4e90d5546c609081aaa35f0204387875e829701240a544df8c7a137a8d6c219043a0c1a8d5c5b1189146a62b4859a9b33175c6cc5123803a00ac0674b03862e2c0a870c1a106b92c068918b00907b20ec41e8536857f0afc84040b1816209f27becf7d21c146968d28494a34f041c63151a5887630ba8d1c2bb0f1d3fc62818ff088db0544236467d8cfa141a8d0c06b08292e1e1988317170d467e1018da88df3020438486f8a2a3016c8a8913486930d240f7519d8c7e0e5c2ad519b823207ba8ccc43b0929465e0b1830aa32b00840485193806e00fc70050f58ace43d2164c119059146460c58817218d463e1e9809483670cf417a41b18362070c0d9518d93ea2e541988bd0a31719c424a5189867a0d728c3c6e120ad)))) (q (q (ReplayFast.packedGroup 6 0x44c6b08cdb1ace35b43848d5d0d32154c666851f006e0e8c1d282811a4a40243ba833d1a0634f412b82d723c61d043e2812e874b02bc6b6851f09f213cc1d283f7165a2cac25586eb0d550e9627a84f707c60e9458b83ab165d0e8e089808f1ac2336c6b3851f1f9235b43848d5d0d32154c66683a50aa633346b683c707450e9628f853909f213dc6a990d500b631241d28d250f0e16a4140910299b7023c226c1131ac211346b64cb989f213d42798c491af2105c8308c23090a2f5a647c0af0195113627c84f30bc60f6e21287a10f8604ba047c1130a72023c22683850eee0f6c64447ab8f56317a644c7770ef21bdc3ce843518be36ac6c38471159a1fd635883ff07c61fd262fc4f909e6178c2124acd89ea13dc2798acc959f0b842fb4acd97c2121461847f589f213dc2798bd5090a307a358c4f709e62f242428c06889b044c29c844d08663db43be8384889b044c04784f909e611347ca87790f3a10942f184431b55113629c84f909e60e143bc879d084a178c6d584491965023e089808f089a154c3588539101e321462f803f07111ac63bc879d0a7213e42798acd084a179e07985e6889b14e463f844d1b66203c3be87c3025e36f2226c53900722d0c2218da6839f129c6cb880f0eee3dd48868dbc811f044c29c81cf011e0e143bb877d0f4e1f0c219812f1b4e110c6d9408f839e14e427c84f7011e015403583850eee1df437b87a70f860e94219812f1af635fc22686b0811f14e404787770709023e3d3843301fa1ac4021817f011d1ac60e78f75221a154c28f86b119aa336c6478f950efa1f0c097827119c10a9614482a48d6303f47b585e78bbe0aaa0e7c0790d6207240e786ad159e488c7b585e70fea1c5407a4acf959e36f25a1c38d168610ca567c55319dd2b3627c84f3084e1eae2ff8384886717cc27a84f708651e360348fce8e1313d427b85f3025e1eac219412f89ea13cc09743db8be613d427b83da898702bc01843db8f4e10ca1d1c5390a3a13d4279844908e23284872906905c200ec6378d0304ae110c1158d610e821a643e284c2825f1a642614113825e35cc0898dc307b6098c5674113825e35cc1d18c89008e044c68d8cb887b70e8c644812f1ae60f3c0978d73074632240238113197213e42798dc70bc614ec21287a50e86207467a85591ec90e8e0978d73022632e427c84f3006a2b346e183db084a177c7e28cf505b60984919878d07461c2439d9230874715440fb8d8b07860e8a1edc12f1ae60f6c1308ace87b71e94388879b1eea2b346e18113197205cc01a812f1ae613e427a81f70106362c00583c307b63ebc1fc8d9ea4671d0c01a82db04c248c68f18dc6a45b02a40578f78959b13e42799233025e35cc3cd86f71eea10d46c58dc7221a367c1fc8acd04ca2b3e7fa8cf4959b13e427b8abd159a0eac567510d89f213d42d383d89a73020438887a487470e8c2ce856d1b15346e2a883d11ec910d627c84f7221904be0898cb9007a48e421a84f909ee13cc3bb87790dee1e7421292311b860f1c1e9812e886b044c65c803d086a14e41c687810e8648b46e185531b8e33d440e825505b6098468d80a3191201a47e782811a7148b627984f9022632e401e84350a7248d41c64daf84c6207221ac113197210d46d7803d09f213cc1c387770ef21bdc3ce84250bbe48b49188dc2a45b13dc27983a31b1615b42388599090e2f8a1d1c4f909ee0e8c2ae859c886b00f41c38b4308693d966e384f909ea0e6c1fc84451b3e36bc2d383d91eca10d627a84f7020e10d2089c113245948de5e78bc7179a48be3788f9a825f32246c5805b0749044e27c84f7025e33d42a692371912044c6c5805b074a1bdc3bb880ea44713e42799222822704bc67a9237191248bc68d807506fa086427c84f521261ddc7ba87a70092044c018809b015e0f6c6cf411389ea13dc0808113086a36ba91bc043025e33d427c84f321261ddc3bc86f70f3a109c079817f011e13e427b805500d60e946c55223a12617fc2134f6b89f213cc911412fa46e32247e28dc3009e085c27c84f301fa3f0c6e385230bc610943cd879d0dee3dd43bc838900123dac6cf8d8b015e01ac85b8031025e023a91cc3891b8d48de27c84f31f8a370c81a92358ef21e74919c4252463178c6e3522f80b2095c8a580f323ee0b342a68039071a1e04388808302ce45128a5c54d04ae452a916c45b1ae548ae2fd82b487bf169c1ef51278ac601643bb91271eba432a4b6c96d179a107c5e3522986da194c368522780ea48a27a2c5910b1614da129cf4504a5395e91382e105ae395a914c579077543261a290c8a44f390c16c8e9aa44b149c28f859e9a33181c16246098a963462302c6090c0a1b42631c2e118c5488e84985ff084948862b782508bff1e7c3bd45fd8bfe17f436850378d020d32327c5970bd9193606e90368b2b193c32685368b1f163c2ca521f87da106a2cac59501a1487637386aa810f08841434085810e0004042521b8aea1b4290ccfeb0b31485610c829ca32f07f47a850d186fe0dec1ff50cf80de104a826c09300ca01ac20c406f877a01bc7bc476b80d6024a3aac62f0ce11c8e36086b50bd90a362c6859301a106b609081ac839716442c580d0838b09ac37185c70e460a340e281cb21a11c8e3aa87230ec61dac19d81c32099) (q (ReplayFast.packedGroup 6 0x276a1f0c9eb063e2d8a1edc6b709ea13dc61a84f709ea2ed4265831921022de21d5c4f303d613d403386b70d72000c30084f7186207241d5844c83d7000c30080670d721ad40e683e3000618ac0f5847b091212da0f5c4f709e6301c00186250c5613cc24081cf94122d4c1958c12839b104c1f08f788393073c20c40678d621a0c03384f509e62fa423e81c880cf07240e6843b00cd07360e4868307c607340ef8411218207aa0e6c3e303921a0c0e686c107b610620e6c1c909e210ec25981dd03c210943688473083107260e4868309e613dc27a8c310006073434184f709e6301a0e6c3e3088e019a0e4c0030d0613cc27b84f51862135426b8a73187612e430886af039a072435688170d351ac622a80028d0711ec5668d830d61132e27a84f7176a0cc450b44b789ee2d445d18323140912d62a785ec83d707ac0f284f10da212d41edc3ab07b512d623c84ab082510f65108bba8867066c018442b8b9e46f21f0c1df081e12da0e7c1e508f1044e20984150d8242d2033c4af09621b0485c405183424212001c42707c213e427b84f300060e940288c1f185610ec26a8d1e80a30e94001842709ee13cc0288c3b096a16846034051890211fc03383e1084e11f41d2800309e646640288f790826077c1be84b10d0613544a44051874a109c8cc800307c213cc36084af09a6135460a4003884e13d427981cf08fa2fa421381cf08fa13e42798bd900ce0f8421381cf08fa13cc001841306fa243c341400380ce0f840e7847d00a2044c27a84f10d721b0436785cf08fe10ec90c84af1b2e369c22984331ace000c6de41cf884e0f840288067022613e427a84f709e624cc6188c1f126212d42458c390c2a073c3608d99087a10ac25b81df0829073e27b84f3084e12d427c8c1f09ea30c41f084130782073c3fa44b589ee13cc5f18427890a109a0e7c05102260f1c1e4842b1ace073c63f442788f612d42658426896b11ec27a84f717c20f843a590bd09691d2e23d84f909ee2f52341c4131ef211c41d881df096e131e34186870a6d129e2e78f7887c3131c23d84c7094e0f82263c4f309ee131c2538c06898f13dc2428b99090e12245f3833113f1129e27b84f309f20e941f184a7183e121c27b84f909e6307c5d78c2109120cc450844a788fa0e9423d84f307c613e45ec43a5874a2b32226c4f309ea2fa221ac0e5083110ae1e083c9078e31fc6b38da7007215245a1442789ea13dc5f044258d8e103423c43e188fa0f6e2798bcc87b30b8c0b043a589ea13cc23d847d17d1014621283db07c2044c02884270856355c62f879b0f4e0e9423883d88857178c3d0442588a60f6e21580510bc6044c27c84f307b611146d184330f521e7421243db80a2178c08984f909e60f6a215c11300a2109c22643e18226014421385e309f213cc1f08d530f3210d21f0c0510bc6044c27c84f3088a0f843cd8424884f14f43d543d989ea13dc1fd84a71809014608980510a7a35b41c287770dee1e9c21a84331b0e36ac2388acd08861fd2097c04b018d014608980510f2a3db4213405180a20ff41fc8d9b025e34dc27c84f507b2169465c43e18dee1e9c21a84331af50a963cf878680a30a94033811307c210ac3d887a90e861e1421a8d8707820e6c028805319662b3c677442b884e044a1f0cc85079e3e22152cd6d022614f403382a5168600fc7e18cee854b14f415284b919120e12152cdab088636da097c4f909ea02942d683e0811f0b7c87f406780ce044c04782a50a7215643a584530bc61e84263812f009a13e42798ce11b2602bc3de87410f463ea421547bd8bee0b8465581bf20311e8627c84f3221a1094384c79d0f21131e2f184f909ea13cc34c84250f361e843ce87a31eea1f0c3f487e3221a131c2de81a50a1e43f480c826519a904be2f184f909e60ff41fc84250f361e847ba87c3221a04bc6c942a5811e044c152806687231bb42f642a58e96178c2a8851d09f213cc152839107fa0fe4212879b0dee3dd421a910d18ee35dc6c990e50e1211c46c742a58bc61ef41e782a48f7b178c3de843518e60f0415247bd89f213cc3ccc7870f3e10923b0c06b078a02523a5c55919de14e422d8cb31b5e1ce43d38427886611146d542a589f213cc91b4271808e0f143b5408f80ce15642a88ce71b7a14e408984f909ea13cc026808f07fa0fe46d98d970d3244343ca87911eea1f0c3ce87e7098e109c38181a501e60a047c18d32811f019c02685511b7a044c27a84f3011e06940e08db30d3209c4263809b015e1ef46cb8f7507bd09c627c84f509e61a6426387bf0f3a3ea4213408f80ce01342a88dbd09f213d427980cf013602bc6cb85a707c21e443ce83a3084d019e033808f0226147c27c84f31ada09c439c879b084e109407985df0bc6359c2a98ccd0f8e0fec6ab910d0f321d840e082a5050234946bc901d066a0cf46508d3d1cae4452152d10d0f321d2c4038ca1203a3494152880a8f8f03cc8ad42718a3e3dd43d3910d1aae09c41d2c4331ab9019e04781131ada358434c84f909ea13cc0338d5707fe44343ca87910f861e742638427034a0e8e07980cc80cf02bc047811319b6359c2a98ccd074631bc07e80411ac235b434c8c4f0a4a148c27a84f109e643348af80fb034a06fc03384c7194200c43e3803b05c204048a743a3811e) (ReplayFast.packedGroup 6 0x23bc2e284f910da0dfc1c0805111ea062c33a84bf114616ec8638815101a1ca469a919111f2071c0f887d51096191c248890094070a7c5014a0590ee28144404a4b944200ac00e80cf14770dec1bf84e907fd288650180c311d5285e26b89b094230df41c0814d029e2364506cc2f126528164a584bd127d21de43b84bf098224e243bc87b097621da323c37d0702191c32288cf185e23c2501c8eb06fe0dec1ff84eb0056007406349db8bb6276a4fcc8e10cea014447a49db86fa0dfc077841a9393173c20949b1832e3e8a1b0c2bb06c117fe2ff8428926315d432c90e490a3107455f47558dce1d52427c4ab08c9208619183111539205e1958a9486930bf41a4455b8c6a156a31dc51f223515f62be863b1d5e14ec756414b837e052a404c5f5056d1fd629f8563221d1fbe2e791d68fd3039425347c7863a2cea3e1c15723051efe2fa82d300c11ef682181268f57309c81a47a98b6612a41fa45958b2216523d0c0b70b6e09f23ccc65320f51e5625f91908767173c1d984188f0f18bc355474b8a5214842cf46b18c0e0b2a357c5f3020e43da0cdc19b087e12c2356c2971fa11a0e5c38a268c670a44680877481b7282406d8a028c4b1b640c584bf19a11806428884f006117e62fc91b7141917e619283311391179e085922a8b83042c66f45bf9362292a2acc32f23091456513832d178113de293851f0b35132e29685250b35130e293851f0b3110e610d9214884b0dbc37885d10da110461b6815b23360d863298308866f0af4182428b8aa215b41e1859e80a7014c2ac839a844f0a2c11390f906d62bcc3ae428ba1f2332c87d9136844f0b3420890f91996313c365836106da0dbc1618d3b084a2bc457c875d21f60484691833705160bc40df8d71147609542a585f503e6089c0d487390e421d6438281090569104620884258d960b0c17c8d3a88230db41b590f919961b2c12a8a9a87b719b482a42158b5217020bdc385207643fa030c56305f209742c287dd1eba1d64120800d0569017e02f8ce3042a004c2f8806118fa01147c882cd1fea08d46b18557007a1fb46dd877d08221fc487f406187b605ec6b1805f19c608542f8803500c2004c12f8fc302d6147c21c8c411b290f6e10a801302f6358c81a87790fbe14fc03080d92252179c2c1404f809e3d8a10ac05f1f8a338a0bdc05f1fea338a02fc2150026017c0bd8d6307b636048b38c7d0fd61cf47cb8c2d1b2a33146dc43db842a1094009817b1ac630b46ca805f1b723dbc6794215842a05ec6b184fb0a0210cc6c083db18fa0f4425bc0fd12dd10ce27f8501078607321edc17b1ac630b46ca8403042a14041ed85f917fd0f6e0bd8d63185a365420184fb0a0210cc1ed838f17b10f6e219817b1ac60f6c2a8821500be108c4108d0f0ade0e3c2ce4433842a017c27d84278a022c9a10ac21507b7151c6dc42158bbe05ec6b18c2d1b2a017c10a83db18fa00dc114873d1f2e3e846dc43db82f6358c2ef821507b6004c6168d950a02459c1e88d8108062afa1edc17b1ac630b46ca805f01b2160c3ee87e50dee1d0c11487eb000231f48b38b311b010856212817b1ac6177c6168d95009a017c6dc85a70b7e1f9c3f786f71eea1e8c10a8c7d22ce0f4407e8d810126100c03489571a1d08560bd8d63185a365427f850104ae343c0758d81080610a470e80f317d634c20bdc17b18fa153402f826121c505ee2a6803f00be05ec212908a82f703f4280854d007e017c27d817b1b2a458c6988db9071a1dec7cb91470bbe0f4c4b7417b8a0245042198d8080c313fc280805900b605ea02fc05f084e31f410a84c3096e0f6c1ff826100c1130e02a8059034e3f3c687406187b6358c6dc91f7059a15342138c7d101e1e043888215007e017c04191cf02ce03cc8a29149195a0b540308d46896f458c10a443988061fb47d28808884f109c6dc44338806424c3bb86f71eea255c687856f00d23f4470e82911a61109e02083db050234c48b180ad01fa45f21edc45900bf017c10ac4271a61017e6dd843905c20f6c8b18d9506ee10442a580ad096e10cc6a384cb0eb2085415b855d09860cd402f8d0e899702b4170803b0a961c5c39c822b09ee132c3ba8d0e89ef152c170803b0e7208ac38b8433015a07a436485270996343c1488309049913561e69028899700ec1ed825718fa3e748754433815a0b8401d91631b2a0ddc208854b041e285419e8da504fe09ec2d285270522343c26187370e2e1ce47c9822b034a095c21944c389fe140406c8567002636041e183b6896f10e40908d63096e351c50a8464896f10e46dd82e100760f6c20886c30d7636e435583890eee1e043ac871f056e1f4419a81a506b911362a58515242510e66569163015a01240df80cf08b60ffa219d0eb18f9109e1408db887b7041c08283da884b098c00944118bea17cc1edcd47142a36921d5c5f3087103261fc804d01910e9626081f501bd07ae31986250a6d073e173878e839b15b41db4003884e000a0cfc19f0865019e02084c28007000c03384f909e613dc23e8c1e80cf000c27c84f317b1000e1d280670006073422a90be839b000c033866b0d060e940f586b90d6a1adc27b84f3180e246448d8447090207340e481cf07d60ec431f853683d7019c001860303d60eac377847b07b50f861f083310632))) (q (q (ReplayFast.packedGroup 6 0x10e40d8815101860d5a043c4f90186175415380e3087211e419d85070a66148c453893710f2189482f89490eda06c43a680870311175623c82a7067623b447d841d11ed14ce8f889408a0f11e4283894110fa480449d450788f20a9c19d86e30a0e148e83b8771083a1ca44388d491249141e49b852310f113e615380e3087211e406184f90a0e47cc4a0450788f20a9c19d85070a6621c420e88788a671b8c0148531054e0cec1fb847903e6417c3b887290a66249420e89368a67415c0c58949035e12e41ff84591ad113e647d886b11e6461c47b4479854e11e427c80e308721ae4832452383163342283c5bb10be189445244f9854e11e4242833b09f224344158421122113e610c821b0ba21bc414e81d720c513d60f2829c88f31214483433b81de176c21c42a7915e11e427a833b054e05441ae433b803600a427a80c71156423445a88cf003600a427a80c7211a22d44308d49116619fc0a884d906ae18f419d86aa89eb030c1504479915607e40ff8479107d0a9e45d88b31156227415385bb117213d4312886089eb22cc45590a3116a13ce25d8fc6854f22ac36c879510c2030c84784bb116a428c15344e58b2e3e6a270c21d042e050c17a4479891222d20a8c1a102a10cee84688b50dd222e433f86b9083a22c41f190ba850b175414e418f831e19e419d82850e9e1d921c0cc1718250dfe2a6920686fb0a44151437b8cca19ac368436397ea298425f8be886b741a4498907a83a3011c04941c7803a1a143448f448313219446384bd1189054610e821b0d160d3200ec151003a0624247884c835b19b452941ab8dce47a20a8c151065a223c0c4c48b0039053e329830a81ab1b5c283402f807219da015c6150c26408a00ec01d01aa28ec48f402589d2119200ec0d5003a123451d8908803b03540a7802f004a00ac00e8a3b0c01044e375905081af1e9c3fb921281ab035406b884081bf0c9c19989ce81af054406a848906fe0e0406b8051142e0d6a06bc5330a460354320837b0702035c25c8a05027a119206bcfc7128e0c9446440d581aa035c246888e81af035406b848d1225035e197815081ab037c06b891b01be035c06a887b09d6434206bc0d5090a21bc24284e121a2242206ac0df01aa252c089892281ab037c0c48857128e246c06a8831038e22dc272892901ba172406b40d581aa035c47089430faa24a42e481c7116d035e36981f114220d8c1be837f0702035c49c84d31f4612bc0c281dd0d7e19cc23c91c11265035e36981f114220d8c1be838109ea19d40c581d122d61f6446c86451419035606b80d511b906260d2802b003a033c089c4dd21a1037e0c481130356037c279815109821b5c0fa85070f9a19ec1bd837f07020cc448f893d00a2134c47281ad08c9062608981ab09821b5c0fa85070f9a19ec06f802f004a00ac00e86010312214c279c18b06cb1b5c0fa867c83130dec1bf838100a2134c4238465031246c20d5c0df005e0094015837b003a0e040d58839028e119427586008357037c1bd8381029e21fc0a3846509d6247a0a7c33102a1044e42d894f03f61b7408984b90a0e1f2c0d5888109ae24fc0a78881031e0d3c47341ab86fe0e040d5818b031224fc02888e68357216c0fd894f0dba044c25c85070f96053e42d814f129e07ec27981ab038e22f20d5c3690e0a035406e88e88227216c4a780df06f60e042328121028e220408987cd0cf606aa0a7c37d0702053c0a684f88357220434d81fb06ca06aa34dc18503163e8c49f43659102140c5028fa3030a06a2089c6dd03f613cc1be837f07021f0449f904b1f4612bc4738113030a077435f867306ca24bc23c841f083a24d441b894d029e191414f87fb1179037e06f845521a2248a06fc69b08aa184406f86d70a0613cc1be837f0702130443b883910fe01447d184af03f621a40c281dd03be1afc33986c106ca106c23c887310ea053c32287fb10c6071e19881c68ff7172462640df82a20dfc1c081ff202e037c3e686730cea1fec25788ad10a51a6e308845506f60dfc4d8869b07fe23aa34dc69b202e054234dc9b10dae1f343fd869b02a222b619888ad12791a6e4d888530cea1a6a475c4bb122d23a641b84e5125d0d8e1b18369038e22da470c5c50b8e237649489db116d233e33d876d20ed22b633a86d90d35228e14f809283c7078c368486d8ca60c1a425cf5d0c8d027e04f91648e6b083c2a385a70e6a08b2414c6d71ed1205601b85471a1608a2406c2dd23ed19de7ee80828c8f159c8ee44f991ba30bc49a44e586fa0dfc8ea415182a2292c482415191d613e447e84e511f2054443687d511de107c061882889f3139447c864706fa0dfc20e84f88c8f108c41444e582a221b447584e521a105460a888f9090a23a20a8c80d02a224043698647038e22b41b4837f070213cc0fa84c10a0e1f2c3e787d90cee27e2406c1c7115a0df41bf85c30b92104c4774151902a121c47c86d7101a23d423f88f1038e22b41b48f69029e054442588cf0ca640cc83d4815838e22b41be837f01aa037427c8828901b11fc478848711f2130436b880d038e22b41b4837d06fe0e0402884d311c212bc7d181890d82077c20d88ef01ba123c7bf884a901b069489147d586fa0dfc4e444f9a3aa23ba0e3ca4b14420d745258a21120a280c47e86d513b6) (ReplayFast.packedGroup 6 0xce450a8427183217147f38c15164a2ff46058d9d097e19d4534864516a60d3c5d38b8f038a063c59a8269053a100c20246459a9a0b3432282d5215633c22e2c4fb09fa12e419c84270b8a3062322cd4d05b237222e2c4fd0a02171425d88528b8b140442744f1897a130460744278d861aec22386aa867313f42808fd709721b0c35d84fb09fe13c4213885518a6367442686ab186618f43178cd71086301c5928bfd181630446098b530502126c36d85c50c8a0b5469687db1a861d8c19e8339171d215e41f883c9087215427e85011fae1b0c35d84b91b3a2134355862f0c7a13ec5d48843064a305a42ac42709f613f42808499181a302c429c41d17f5109e25c86c30d7613ec2808dad109a1aac6198cdd0c7a109c4218b52884f13ec21384fb0a020884742484d89f613f42808fe7183221342dd884f883a300a426cb2309762ca2424cdb105c23372423c8451976324416b8c9c908b33ec6a882d519ed210e5aa841d169d21062bf8ad2907f107453584bd181920f627d84fd0a022fec5fe84bd14c920ee02c805b02d520e600a9116906f14f42a08cf6906b17cc2fa8d5f1067285469f463589d218bc55444a98952213a267c4cf20a107f66df81fc88db192c23646278c6a189c272483183763e0a0a5c38f17e90446088814a8d5f0b7c0b986ae8dff152434c86ff071120be17382c6905b291425f8b58905719fc8bc48278052220a412c0731b891fee31786e70a651f5635a86c1038e17b23e6c05b1fd11f2e07680308f8302e405f85348f77200c20b92268f17154402683f907860e6a3b2c001001a04a23abc78b074d1d4e29685250b3d165601488888b1316440e384c7034506d605581b480a3064489f80508b0f1b1c35c86708a17162428585868ae315c490d42a7832e0314153401d803a16520f5c01d03d5019e00e8066898f0074263419f803a067a38ac01d1fa51c1600e909c8b1f00742c741cb803a072a372c01d210d0a3600e828c8daf00747a244df803a137a369c01d23c91a6e00e91ba8cfb00746cc460f803a183a33cc01d21b9022600e8088811700740454677803a42a209cc01d027104ce00e81328bb300742ec4153803a054a332c01d215d185600e90268c2700747f640d1803a034229bc01d1eb514d600e8f5882bb00740ae4031803a00c2272c01d0a6d124616f87f10cd23ff2014c029003614d429285310a5a0c6c18e883d091e22a211ec3e3031108261e3859c83c71bb427240298036227c00d8219043a00a204cc01b0432087403d823d113e00a6014883b10da006c4548331114100a610e82192049006e04c807b062a00a413581e30036054446f41e380f60a24151401b80f602640698315063a00a4135801b0c26078c47988ff11be21ac0c5849106a223dc1b28902805301ec04c823d042e086410d80291cf90266309821d04324094069801b042e086c30a82091cfa026404688d08413082403d46158c26087410c9025003601ec014820984d6232c33b834f02a21992014c0d304c203f433c401b80f60a241508613043a0864812807b051200a400d867d044203f430a826b061e232c0a888d5054623340f1835f019e219c10491f511ad19f6309821d0432409445f83151181193e2a288228c27184c0694615842e086410d80991cf9184e327807b05120874014821b00360a8c0f1835706be033c0a88615206e42343098185062a235443388d7097a1b9233bc8cb06a2236a332c8cd0cee219a327c67d00f6085c10c821b0cca39f4135864f0c260c5434d466580f60a2415082a303c608f4332835102a21854309886711b619de31288d48c2b01ec144821d043214b410d86148ccb01ec11e867d043a0864369886d0cca0264135884511be0cc4471409984b60262332c6770cc91b4e309869b865a210a33ec07b05120a8407e821704323a2414082610cf3086410d82551be119de011801b231d19ae0d885068ccb008c10b821900363094529464f80f60a2410e82190a5a086c4368305236a077435f834d11c60ccc4224615860a46d40ee86bf0699184e466831b109107f6365825d19c9078e07e81fc83c307840f141fd8432085c30981fd14a5184e0618906884307d4210460184b6449a299c67f23c10ece07683b28a4715046d740c9815e0322212c4fb08490cde0ad833688f302b486440e7803a0a2403d80e688431b5c7be42a789a63b92147d20d086907f62468597018648220c4c0e51ef103d683b8753051d034e03d82890541021e3ab87ba80f70a9c03d808701ea034c20f882481eb0cec14f8893083a225a069c33b1125021e03d8479112901ee15380870ba20a7c03d882b03120a7c413832f106901ee10c821b054e021c2e8829d03ca11e419d842111ee243c03d852312921ba432789450dbe465a03dc2a70676021c10c85d104360a7406981e5084211e447b81fd0ee21c54299885500f603d22ead03706ad14ce153833b010e08642e8821b053a07942108479091a243a291c6d9232d108620f84208a0f1ba42f64421843a086418288ed062a234a0c4c6ed0c9d021e0438479054e0cec48c8915083a2472043c0870a0e11e4153833b08420624417442188f20a9c19d84230842249a283c2a7010e11e419d8833125a107c4a04189883a20b2043c0870312054427cc0c306b9062604382a701c6)) (q (ReplayFast.packedGroup 6 0x219c82990a11921219e2fa84ff09fa1ddc3be87590fe2345c30e81010cba1d2c220486590be07a425c81ed08ca28540ed818304da090c65d8c9d0bea0b4c37f8cb48f7b0c7c18e911e8487285412182df05a23542121ca1509f613fc27e8243020204142208c6b1aa217bc0b985491f2a1ef43be81a50fe233e408d4243848621943ac8861191637240b991f890cb1c5c3bb81291f2a218e0b98c8a848731ac6a88173048521862fa91130a923e54121877d063e25ca42fc1e90d9212e40f68465142a0c246518d751a7e0b7c08285f510c2218c638817302521c743fe885e90c717d408282df169a341417c8d170eb21fdc42fc81f1add07b60f6885f10c3328c01d8fc5199d217e01e803f1f8a3242136c26d007a00e462d426d994600d463841ed83da09b442bcc33199d09b60f68ca3088e357c083866d0e2613ec27f82db04da12540b3901b086e3fbc3348d050e7e09548f18d6e84db0b6c1e98c7104c205cc42b41ed8cda111c61981ed04da153482991190eee1e043ac871f10be0f4c4308863020e10dc2a6826101be2d5c1738c6a90c7098463d485f8cda153c22381e909f613fc364849520521d2c0b3830b10be214e21b8101105e32c2136c66d088e13ec27f8cdd1922041c136849502ce214a136c3d3070e31843c0817318d907b6619866d0a9e111c41e82cd04da32441688cc719021a3c67885450c020e243bd8f970b7a177c0a0902103d909b62a690530ef63e5c16d82cd0cda153c0c784b9059e3274640868f196a08541368c98842b0a0410a486184c2316a42fc2551929216e66e913119211c4e41e885b19a630cc41e885b19a6355425c8d8d0a92217c2328ca5142a3e5416f8d410eee1df408285f50eb21fc4389824290bf154c41e84491afa17cc42f88610dfe3622430c83d0072428463a485f859a426242dc83d1aaa153401f838d0f021d0c42d881d2232329416e845d1b19216e41e84b903d213fc36484fd04aa09846838c7507a63fbc5a680690612403c8aa4857886e11bc0fb4855807a214e8b48772909f213c193832113c9213e4d08323155d213689c8d7c908f322c34c8c868eeb15bc2ce463b8c3233c2218cfc30a3e1dd2136d16307fd07b60c7838f0d9a07b427d84fd0a0232fc6488ccf19ba334c108803d06e6041c0318567070e1ddc3bd86f70dea3e5c7da8957100a026c66b83f722c633c42d2863b053a330c2a287370d1e085413684310b7a107459b4843807a04ac7fc8386908313ec27e83631a1212f425d8a62907f13f427f88472272212465443ab87be00441d5483d89fe14041e381cc85af152c16b92168fb735d434c8d6e8f0f1e1c22d8cb48f0f063c1c786bb0d8612e435584fd08b6111465d869917de32a424c8763985a329a322c5f30bea0ce619c8cdc8c03169c2d48cd722c6330a0e8c0fd03a1172627f84fd1a8644e46c845c5a1d631d2213c4ff09fa353489c8dac87df33dc009818f09721b3436186bb09f613f4280838f0d5617b4678896f0d32178c06189d08673285466342d598d640d469f42219a86100c6a041c58026069c07ac6012069037606e85c901e9063e19c84fb031e28545d381c5141213ec2468bcc838b13ec0f486c9062e0c245ba418f831e0ce427d822116a612e48ac418f867213ec1108b53031e12e40f486c9038a051c5d382d505ce18dc609830906322dd216ac6cd0d76119488285ec84430b341f790ab09fa13fc16a913909f60ce46058b250a023f5c11043ef89fa13fc16a913909f60ce460584b90d861aec28086ab182a3f5c4c086991b4212646d842d5859a13f425c850105aa0fbc2e28fd7084d171611b84652132154c61e43ef85aa0b340c783ef084e1b3435d8ff71ff50b5622382cd0c8a42ac27d84fd0672302c2808fd70b8a1d8c24c8d45037e0b5465447639a8606fc16a8ca68c8b0b3485584fd0a021d8c7eb86448ec74534657464589f613f419c8c0b164a088611085c599ae126466e442789f613f419c8c0b084e211c22485c50932368416b8d428b8b36c416b8d44884f335c24c8cdd142a11244234339884e13f419c86450b8a47645284645939626322e2c4fd065a2b4425e8a34884f0ce427e8763084e191419685c48ec70ce41aa87630bf317e45d589e706562d023b1c4b90d861aec3c346db97a612ec5e5440580b205aa19cc405067119d60209117012519165d284bb1759171656c84bb15a113c600f8092880b07a427d81db0a0204f40c1848d01fa25b219cc339091e29b4528832f14690ce627e84bd09e1063e27e818f034a20f419c883f080913c62468bca880b13ec608848f182610144208012880b123c24681408673063c0d281c509721b0c35d84fb06722e9c278915716a50ce60c781a50809063e0c781bf067113c627d83231411109e5078a06867313ec27e883d107e29a2110c22115a5071627d84fd038a305460584bf14d107162788a6f0976299a0c7c4b90d861aec27d84fd0a023f5c0c78ca7038a1aac19c842718150ce60c786c30d7612e40e286ab09fa14047eb8ca7080a0ce4606842789323022202c4fd10ad0ce636186bb09721aac6198c91196a14041a98339083a2c8219cc4fd0a023f5c6538281193202b413d8f9f0522316c64a8257088e32a424c8ad0838b063c4268cb4831f13f42808fd709721b340f684fb09fe) (ReplayFast.packedGroup 6 0x285480d8c4305d5071602180130a7e0e340e28c3d048630cc02180130a7e04ac0c784b921b62854172c2e50aca0baa16cc2d920710bae3bc87df0eee3d7406c825d0b0a197c6a88d8d05f2191a172c0430026322c635865f0f7d090e02185f1187a063c25c81a721b6123412182d783d21b240218c3d0972063c0d390db142a0c2400982d5a05a003a0e2c043002614fc1c681ed02420714115c12b18c2010c009853f071a1de43ef87810e3e1ddc7ae80d904ba161432f856519ee334c22386470626216a0f6c7790fbe010c009853f01b2117c0e2825d0b0a197c22e8cf6838b1df43f880430026069c67b865f0c8a18ea095c043031e04ac2f881ed071e08ac6678039038908ae021818f03da0e3c095845f006e07141158059214e3072115c4a1034e016c8538d74838b010c009826701b2071481a87ab1ece1e0432f82d483db010c095845f09f607b427f84950286116c2f8845d00260364133822b05ae197c16e87ab199d0b5e021812b08be116c2f8845d002635d467b9035007225fc3c082d587421c4488f422b8086004c13389cf0cbe35d48fb8cf683db010c35d86c908ba19c2095c0430d761b2409081ed04560b5409584470ce10b560c7838f024207b41158a15006a01e4021801303ee1c3438886690f020b54094c10505a204a20fbc267006a020c0fb840482570484095422b83b607a403c81830086013c0e284591abd07b60ed81e900f204840c1804300260364364842f009e069c12f81ed025619743aa86370f56116459c82db10ad07b602180130242076c0f48079030610bc0278107031e0e3c4ba81c510ad04ae0ed81e900f2060c04ac4fb09fe1252027c043031e12e435d84fb09fe1b2433890db0929010e095804308b6013c0f682e5012a05cc3b14095808602546168c78842b218c65d41ed809e0254021845b08b2211c0f6869902e632ea0f6c1731969013e02184590d761b0c25c86ab0256076c0f4845b012a060c222818f071e13ec27e85010236030c1fc81ed009e1a644c0897083db010c0c7845b03b607a404a8183071e2802095c1db03d2010c22d80950306111422c818f071e12e436186bb195231ec0b9812b0d562802095c043088a11646d886991b5902560218445012a04ac8508cdc8257025409582e503d902560c78043071e0e641cb8095088a116c22c883d042a36346528d7d1a0e0b7c01d812b04aa113210ac18f00860e3c1cc8397012a144c10a812b05d5085601d821f0d9207a41858043088a11644248db11a1a36b42a582550d3208ac39c87410e7e1cf47ae871d0fe23e5c323861f0c420b5c10a85ef063e35146978437067a04041654513808611643c3409580d240a4247809485d70b9402184590d761b0c25c86ab031e0e3c1758c2d1b410bae69481a510810b9602184590d761b0c25c86ab031e0e3c27e849917dd07b68508043185a335a06bc0d7014d04ae0f686990256428467841ed8256010c22c886a8257010c22d818f07f2013c2f98699196a3674083803b05c2029c3d887ad18d9013e021818f07f211641c7883d09f613f42808d8d1b42126420189711846030c26082ea808713ec27f812b08ba11240278d5f1aea17cc0f683d302fe010c24a865d05ca400c667854b05ba18743fb87590a261702172c4fb025607b40bf84ff07a6125432e845d009e35d42248d5f0be60b343de8ccf0a9618743fb875905ca17060f486c9061234fc5a686970bcd07b6095845d009e35d42248d5f0be613ec27e8c7103da186416681470f7a333c01b854b04c21bfc115868f0e7e046c3f882e50c3a34fc18f85c08c3304ac22e804f1aea186416e87128c33013c638812b08ba35d42248d5f0c321bfc389d00d199d1bfe01b826108991866027812b08ba1f6a0f6c04f18e204ac22e8d750892357c27d84fd027a050c0f68ccf006e0b74130844d105a130425d8a4283db04ac0a1900c809f1ecc38981ed025611740278cf70c8a31842a48039101e1df43f88cf10dfe0ca430c47bd809e04aa3d9c86702551c4e0f6812b0e261ef4422864509f605fc27f83d3092a197431d85490f661ff2422d0a10e251ef622e886a8e2707b4095845d0e26013c67b4713908a07b409584490e2615240278cdd0c8a318401c880f1f661ddc3c087590e22447c3de81670bce331c088c2e5022121160f6812b059a2114434900d18c121a61698549059a07b409587130072203c3c08711223e059c8068111198d211616681ed025611748068cf683db04ac22e87130a9a00fc82987810e22211488c82cd05ba0b3c6a8885f03da322a42fc17f02212116095845d04aa098442282dd10be219e0bf886581fa3e1a42fc45d108a1534829877d0fe2112463d8847242521166458d1d07a601a480741eda23e059c088412b8e2612e40f68465142a217c432886702560b3480188448257219c01e81e90d9228541848b4d07a604ac6a88d1d05f221a41c6854d10d7428467b4869820a13fc27e87770f021d6438f82b5025217bc0b38f03088104ae0f486c9142a0c245a683d306ea13fc27e85491f2a1df43f8886919fe018c0958101088214a42f785210c3a19742cf412b90d233fc1088f950f021c7c3bb803d0dea04ac04d81a521d521a67ca87770eb22186082886090cf07a43648a1506122d341e98cbb193a32542a482d305f2))))) (q (q (q (ReplayFast.packedGroup 6 0xe9a051c0d90252152401e838d001e017c0e0802b0ef21e743c087430252010c0b580a30b7614040c78013228201e48b185c9008202b47c185c501e608aa0b5c0131f8a0ce206cc1290a9200f41c6877d03d2041c2f98490805705ec6974013846e04a401e80130fda1de43ef853f01b200ac6ce85e30b0205ac0d3865f1b4105ae009825d03d100ae00981e9031e00ac121816b04b21594669402b825200f400987ed0eee3dd437b80d903d2010c01585e30afe09b44028403034e0e9c6e4800b23f6145c1ee426d831e15946c4402b84863f0c009816b042204a429f80d9007a1fb43bc87df0b021dec7cb8373031e14742ab91711b1236342d3802b0b79090e094803d00261fb43c0871f0eee1bdc06c818f008620142018d13074e2f943b241e983d21dcc09441e9848609b412187790fbe07a4094801301b214fc2c185e319e2004c0c780450bc608d42ab8dc884db063c85081e9009e33da121c18f04f6428413d81e904da090c678860103d2191409485490eee0dcc0c784ff0a020f4c55f8ac111160e7c39b427b8ef21f7c094801301b2197c803426d8aca063a121c1290a921de43ef81e919a6090c00980d918a1090e850818e83d30b54094412b980225ec20f8c12825304a40c785651aaa08dc6ac812b009e35d441a800f00be35bc2a181e9008203f4049801f038243aa0f4c5a70806063c36686bb0a020f4c00985ed01b2178c49587330eae1e5c00583dc83b714a4290859c831f076c0c78043025231c48fb81db04da004c0948c710486063c0278c8b0a96010c0f486c904aa3194643838d0f021d0c051828118d202b4148900b092609ea16ac04323ed09b612181db009e322c0c7804301b2197c13190968487076c0c7800f00be00fc12141db809e063c1308043001e017c22b845323ee328c6ba8173031e098402191f7001e017c2a590a703b6003441d805b21de004c250843308c232920c7c18f001e017c1368457192109b60c78c610086003c02f8173009e33dc2298443199e0e2c66e424388a631c211bc00f0a32017a115c40308510856290859a83ef0ff47d741ed84ca47da0edc03704ae1c920e2c54905b1063e027818f0d921aec7e28670831f076c007805f08a6063c0e2804f1f8a004c2f8826703ee26b4388865f0f0240d46ba41db831e05cc7e285f0831f013c6458fc5002630f432f804f1916003c02f8453088609b463d85f3031d0716007805f08ae406a0c7c04318e23ecc645417b942a3482095c37306ea3552094c00f08a6017a07ac03700b2095c0414095942a3542047c02704fd010e021808f059a08ca047c043059a004c61e85f105be023c0d382371aea41143c087111f2208540fb8c8a811f010c2f882df00260b3402782371aea3e4407a8c8a8087003c02f804f08ae010a030c00f08ae017a027c00f08aa017a021c04319ee0b7c648404385b60b7465d400f809e11740278043187a004c41b845b0892003c0308ccf19ba33dc2f9817a80c3003c027844908b6010c61e8013106e036413191191aea357c32f85f300c21612007c00f009e116c0218c3d002620dc06c8327065616143f1877f070a333c16e8d7480c3010c0278c3d002620dc3f187e10efe1fc41c290ff1ae9013e0078167011e013c021845f088a02546ba82df00c10256007816709f6010c36486bb011e19c427f8495012a013c50a845f02e6004c29f9045007a0b941214061801e059c27d80430d921aec047867109fe12540278445012a285422f8173002635d46388d3f0a7a197c16b85f500c102560078167011e013c50a842f00861b2435d8671002620fc17a883701be273c32f8cf7088a44646ba408f801e010c22f8173002603640d3825d08b2023c188831f186602542b28129199e00ec84b41298086004c29f904522321de48768cd2812b010c0098c710e5a3182047c4590086004c0d3825d001e117c0b98c33011e333c6388541103a159439c884b1aa9023e619808f0086004c0d3825d001e117c0b9853f208a44643bb8c611eba15943238cd2811f11640218013034e097422f800f01b20b6c1958ccf184e4112007c043011e1f5c36481e90086023c0d3823b0616004c00782590a82207416d90ef0e82040438e8caf1962180c429408f8086004c00785410972023c131809502420b6c38d8465223220ca04ac00f0256010c22f8095059a0b741678c8b10be354204ac0430026003c131808f0d921aec338854109f613f488c8d750cbe273c0a18147132a287425e8a22811f063c1c7808f031e0e3c02186cd0d7613ec28085ed096d023e02186c90d7619c4007812b0026322c16e865f139e02540a1901a801f04ac021818f03d21aec27d84ff03b61b240078129187a023c6388183071e11648c5408f811e30cc094408f808604a42f88c3d001e004c25c81e90d923fd42328d75142a0b7c1848d3f0bea023c3fb875922260be416a4129801e010c667845907dd003e007803d008617c4009853f03da0e12007c043002614fc1c6877d0fe207140078129034e117411541298086004c35d84fb0d9213f43388cf70cbe19145f68bf309763d22007c043002614fc1c687810e3e0e0c09584b903d21b2461e85f105d6003c0d3846502522854635830920590bae0218c3d002614fc1c6838309721aec27d84ff0d9230cc3388465092a) (q (ReplayFast.packedGroup 6 0x20fe7a98b5c80ef37c428180f718ce380c4028fb51c0a119c7e480af07ee030424a85350aca01dc0cf483d868e0ffc351835c907738041408de0906f378c1408e02906b489414f8c489067006c446407f80722a6403f47a583a20a2c1cf40098c9e3a9c752840308521e6c3d28f750e22002403f482da22227b2414c6670dda086c87d844b04a616d46bc4825955e2b1455f909b15211fb6171868a8fc30d1c355835e8f8f266c4cf832513590b9617289cf065e1f1a3edc2e323691f5e17183088fa715ac32d47d1848a00c23dfcbcb16662f345ca905b17191ef689d80848f670d748e3835e8f630cf4162852f1af1079e0ec81e70305064e10181b7017e064c30347979f7a1a2a210c88711362254210885c8f27162c22580a306b91a2606080bb09bd15262a4854d23663b52342c34d0d0a1a22320c54f03de19020dac04903691e3615d835c8f0f115c28b47658e1a46ac8ed46c586d6013c04a86c4826f04dc01847638d7e1d8a38ac0b90e291d8e2dc86b08eaf441c232468b8d1645da3aac04123020b5a39ec221019d0b0605d80c300620d740cc82c08cc7007c3314733869a0d721f3c3e71ef11cb61c783d48e4b3f0c28e91b48e37003c1de46a986e6092a351c6a30d511c4e358804e8e1b0d740d883568dff02fc3034665846246fc7e1834f0cc91b4632981aa8d9b1b9c0d346c9862e2aaa082c06102090b06160834c8d8b1a1427246c3883e2e8235dc04b22411a2634484e48d531aa402746b18cae19542724277851201ec1b78277068614d402146979c160a046f546838b66013a334c6ef0a11199628f8d788cc7009c0b241df809e0d34094865a823f077c0f280e7023e3f62305c60b0d1919167068efb1e223c1429fc0390a7e454231dc17702fa010a31bc65f0a7a1efa319c47507a902ae05580c68c3f194c338461d96d60c7c4f94619815e0fcc06785271faa07a2309c331175107a611d86cb008614dc0f4460784a21c1429b80428c0b1514301c5ff101d180623f90688bfb1afc35a86708be310a43cd85c98dee3dd4005873680a302b42db900900a20fda2e2c4030b83327c152c2a50851168e0838c628b1314fc887418180b2158c89e417982f20604021457f8442032a2b8c7050085159607f80f70085146e03291a0896f0e3c25b44c581861312068c0d10d55131631b84c48a33131c1e844fd89fa258228bc35f23120bd2289c4c7095d140608a816489ff2e1c880868289fb2c5420f8b1889f7152c01d912e896f121c4b744918042008c00f858b0b11117e2f491bc83a303f40e843d18b660fda0e8c3d1012e074403480470aa212442cf856b13c2122422f44a1895a0fda248c3d1091e025a22fc45f08d6124418a895b0927107c55f449192ca107c5b7446ba3be259a22fcac516e20c545cd414b92f22f7c20f814a88970dac0e3804e889320ac0d141d187a207421d5c5430b4e0ddc24c85f30fa6146c3c98f6d075510de5a58b47083a2d22219c4c10976297a213c19d033200c2208c36b0d8a1aac1ae439f8aa20f442158047073d10160c991c487df075c84443a186da055c021410f8406043a1cfc43520990e66563895b158a10d4428438b81ce0a721bdc2910f410dce038806d00850d260ef8fd51e96174c20c433981de3f32195cb1322f62f3a179c3f307e216cc25942eb95b612ec57042e59e9e2a4c4e783191529003e007882485b3003c85642d7801e3ffa16ac00f0ae10ade007837a84f7003c68c426d801e0d22129c00f1f01090e00786b0846f003c208422b801e36d2110c00f239907be00785fc83d3003c12941c5801e41220d3c00f245105d600781748327003c6e0418f801e3faa0bdc00f200105ae0078fac8253003c3034117801e064a087c00f185104360078116820b003c33240d9801e3bba051c00f0c25027e0078662812b003c7e04061801e043202fc00f021d013e00786d08087003c0f7402b801e18148a140138806016c69c8428801f08dc007806102521534009818f0a02117c6539141194a414c20187770dee3dd44028e1d192a1e3464c400f802604a400785450a9232d41798cf0801f004c007805f0056115c22f402b8a02063c8a08237025200ac0348fc519a6335c1c284030eee3dd470e8633198500ae280818f2282010c0158fc519a5010e7e28cbe805708dc7e2812919ae0e147d28804802708dc04a8107025200ac280818f0026450401e83730086003c02f84fb09fe13f40278da118ae3634201838710861ddc1e98bd717aa2f1c5ec890b08d613a404f882917bd0256280818f00264504094803d001e017c06c83890eee1bdc11b8095089635f46c888051fde343204ac237025200f406c83890eee00ac6d08db10146025206cc02b001e017c6e4844b1b59028e082802b0a02063c00991411b1a100c02186f70eb23dd4402800b1a3a028c15a400b8a2e144400540a385ee2d32015c0d90056028c213402b8252152401e838d0eee3dd4280818f0026450406c802b014608dc27f84fd0b92387411084031099028e0948549007a0e343bb875900862182015c1290a9200f41c6877d0fe21e0438f87770eb2010c007802b0bea071408287d1056e187c0f885a2805703640948549007a0e343bd8f97031e004c021802b22c617242d380a30b7a40f42ef865d07a60502005c3dd0016) (ReplayFast.packedGroup 6 0x6c1c7889081330384160407980ee0f1c03c407d800a0ae203ccfc50e620c0484f85311d1e39fc752883f1d4e02bc04c83010a623f143988e8f1cfe01dc752883f1d4e02bc2b380dd00f2311c84f80f30bbe17ac2f480070b26163428c817b03321e5c3a383570d1e14d475882e705e23a6c7218fe305f2127c03e45359cfe159c1ba85a9042616f43f386f71eba1cdc2f78fe3075114c603b80dd00f20c047e28c47213e03cc2ef87310bd617a400385930b1a151440791cf0ef6006c7cb8531015e14640bd85350b5216f434781990e8f1e5c1ae4199815e066229ac25b1cf914c62ef8c470e8d03761808fc501ba11de07e8de081bb0c04398807701ba0f1c7e280fd1bba16a405784a1000e164c2c6909f08ee0266298821d00f602641fb826b0d16221a23bd09f0bd617a407e80af0bbe14640bd87970a6a06660cc81df8aca11dc0ef4797815e02fc06181b71f921594297864188ee14dc3e945358a8a0d743478f9881bb3f14180873100ee3a4c07e83c701b9128607e8dda8603151c14087310bbe03cc1808ed701fa464c700920504ae016416680810e0e1c2c7ae879f1f2e10a42008641018602ec1ab835f0d1e16f428785a51dee432c89f83f705ee1e5c0c843018e6201dc0798301078e211a180c077078e1cc4140875301e601dc2ef90930ef21e7421484010ef63e5c3c087430eee1bdc01f85930b1a03f46338e030bd217ac1528fb51c0a119c05785350a3212840bd81df033307740cc81a101c200c40608fd683bf15941a6830103bd14d604c859511320c948fb44a1815e0a042f585e918ce151c03b85930b1a177c29a8565036e0d7434785bd0b4a13940f784a08a6b02bc41280bf018614d4904482586ae0b3412a91e28ea703f46f847478c0a473c12d8e8108063a0a152c80508060a92398c29f189216d487d817b01fe03dc624852f17e243ec10d83430aca11dc3e983a10c9f1b4c90443a98ace0ea4323846705ee1f4a320cab1064a2b5a0fdc0371dbe3c147848257002501de3a980770aa2167c2b590291f5e02ec02686e516b903766f18ddd1bb61d1c6f240858502095c4124077853e3f140798077010a41e4814906f0a72015406e8eaf1bda44a40b6882281bb0a7c042856f20de01b4038801f002a200c84f90290a9e3f1403b80070ea6489406e8ea50aca06148ae819309423a9c1ff840309722e5c5ee8cd914b903760428835053e41bc0368071003e0154401909f2052153c29c90790ade3f1403b80070ea648942ef80f30c821814327880f0ef21dec3ce8f97085a15940c280dc82db0ccc1968b9e81bb200c0fd85390476064c0b685a90b7a0d9452080dd149d05b60018cc11d220a0c205816d0e9e1cc2320cde31bba37bc2d488511bd244fc6f28403172e2afc1978bdc810b3f1403b80f3010a3abc07e86410ada167c29c8e8b1bda0164420ce892251190603b8fc5010a3abc07e8ded00723a2c0798ebb0ace190241fc5ad0e8d19067458ded00b23a245648aaf01020c6424fc49f0e0d02167e28077000e20d414f80fd01fe1904747883b010a15b47f18b5d15922a445578f53066209ac38d89a1155a0cfc812408580ee20d43208fc51cfe03f441d80f31d4a159c73f80591fc62d745648aaf05ee0cc41208c55010919067e280070bbe03cc320856d107e18142008840907f15b42cf854f01fa3f142ef8ddd1bde16a44288de9038220fc1de884d076d19062a285eb0bd203f47e285df01e6427c42b8605188e473c41181671f8a217c2a7859f031e15ac350864105ce0c1c5ae485f84b639f47468e810b522144201920f1d0e0fec7414857a44a3f146f18ddd1bb616a43a38de51f9202bc89f83f7018637a44288def0a9e167c2b5818f1f7e1a841ae48518a8a1a647cc4747814a100c899880480ef0a7c03b874710a240a483785390a9e015442b485d8806216e2ff909290af03cc42b8f2d04c20b747d8485781e6214e130912890a321442b6859f0a7203cc7e280770e8e01e47448ac9155e214c7738325240d214e03c8fc51d1215b42cf853901e62d747a983bd00aa44a2428c0f31f8a01dc3a391fd006e01e47448ac901022abc38387111eba1e044288f251dce0c6432348518a9a203a3a3c077053e1d4c91285df01e61d1c11d856f20f240a4401906f0d96386c2a7909f1c46007c038806d01fe010c0c990930ef21e742148403094238aa3a3c07701fa1d1c70d484da38a0fec3f447479f8a1d1c2b6859f0a9e203671e8e8910191d1e2a6803f1f8a388c6fd856700c63a245ae8ac9155e0bdc1928746909303f47064077906a0a7c079828101fa464c03b8849205241bc2a78055109a3bf413082dd240521364248835053e41bc14080fd232601dc02a80f3108920f611d86cb032620f48ae48498502177c41a80fd232601dc07988490ada167c2a7884d1dae3bf416e9204909b03cc302838908021e04861871100aa09840404849850220d407e919300ee03cc4248ed7240a095c425cac9064a2aba424c0f3108f211c421c0591085211e1408ed900b6211613091ce9087095c8e74077906a0a7c3a992250bbe03cc7008c6701ee03fc1c487770ef21bdc3ce842d0852100403b856f2052402c401906f0a9e057c701801f06e6064c2018e05094344fc1fb84a11f56438203bc753244a01dc2b68841876e))) (q (q (ReplayFast.packedGroup 6 0x17a400585df01e63b0c0a888291d3100262f480111f8a002c2cb800900f2001c06e40098bd2002c2c885970dda20cc0048faf03ee030c41484c5082200b2015c0f31bc6379415284a08013002c37685971066004414f85910b163f142ef80f3000e00ac00486bf098e1f543c980c3040a1efa004c1a72016311c0048167202500ae07f80f701fa427c14f85970bbe03cc6f08de31bca100c1528343178e376c01980c3017609b200ec0350d5d00462f48199003a1e2c005829f0056165c2ef80f301fa027c2008011031a0db41b586cb044e0b0c12b837f1a962a7c1578aac831b002c2c5859103321bb42cb883300ef094c35f85b3098e01dc7e5409f8b2e20cc057878b100616442c586ed1f8a0edc28c8651013e05ec22586cb044e1d740c6837e8333002c173801c824b162c70f401d8056002c14f85910b16165c3768fc501e6427c07e85e9003a02bc03c88330a32069c805809f024a1b2c8a58226824b002c2f48597003a03762c580af213e164406e409f9c36320c04f880c803b03fc2f480f70056066407e800b053e165c37685df01e620cc0f0804d1f5e030c05d826d024a07ec1788257152209ac556844b038e0072136c58b0dda09b20f0c00b0b2e20cc07f85e901ee0a7c2c586ed03c2402c8378653034e005400f8071107a07a20f0c5df005603f407981e084db402c83781e90922069a0ccc00b053e02b48e48828805b1e4c35f801d8b720072015c00b053e03cc140802b05fe1e2c3d080fd04da03fc2f4802d03310d0e2ff8388805b02bc2c8858b0b2e1bb4333825322ea36a41a381b7095a1e4c01681a285ff00ac00582e78b16165c3f48e1e833303fc2cb858b076e1944861800f02f606dc248402b8016165c0158079050203f4079829f0f420664136c6cb18ce210c11341998016427c0158597015e16442c585e901bb20cc042c51904a501e61fc8fae80570a0400585910b16165c37685df01e603dc14f85e901fe01e40158219201641bc32981a7002a007c0388373089612445f880c307360b9a03cc6cb21f6349c1528d2a805717a407e800b0b22165c37680f3005619b4333882900f220cc04280771f5d02162a382811dae3bf416e920680f3427c14085910b2e1bb470080130ea609547d7889300ef030c3c9402b8bd20a7c14080fd213e002c2cb85df01e600fc41483890ef21e74214842d002600ac281808480573b642018eda802738142018e02801701dc1e3800a8023216c70d400b80f201dc2c9858d1f8a177c079909f01fa03dc14f85e90bd603fc0098ced1bda3aec02d80dd0432402c83782f7002a007c010837300163b0c0cc86190a323abc061817b00720bfc32c86b11d420fa40d1802b066a3b2c08585fb06860e1a005c40305ee33b4214879b0dee1d647ba83a7001638742878e9907ba2fc41368011066a0ae475040dd80f23f140098e8b1d7633b484f80770b2616342ef80f3054a3b0c05783a9009a0fe43f98fc907e203740bd852f07090ea67e2801300f203cc75d80fd1bda3abc744803900b62a640404385819e19040cb8564860300548ae8372802701dc1e6801285e33bac7768151880610a43848e1c802703fc2f585e9053e03dc07e909f00f201dc2c9858d01e6054410c823b201641bc36582f7002a015400f80130c3214640bd82ff0cb21ac41f4802b05e200dc1378f131e52098416791af0bcd0bc670d8e1305e238c2009c151053e41bc02a80fd00f2177c0798225006e177c1378f251e4e0984009426f8a9a214a112ce231c362174715415180ee123403c815123fa00dc07980fd1f8a0c047738f250ace095c04087071eba0e14865415181e6177c03b807901fa078411283fb21be030c14f87a1015e083c84f85930b1a386c641854d21261ddc137817b0a320f4433f801b02a21082137c0fd1c4637ec4248fc51d123d7437b837500c6159c87a83a904de42ca1c2c2f71035089603c822523fa03cc03b80fd1f8a12341808ee704ae385a180c54d1081089607985df00ee01e407e8fc503c2427c7e4852f0b2616343f98dfb1c46386c6418063212605ec3bb86f71eba3a241d441e1824a00dc8fe81e101021c443c090931e4a3c9c1528ee683c3089412b8ee71dd63bb42018602824b37ec71182a51c5501e603c8125053e200a092c077079a04920ccc21907f21862092c07903320a7c837807104761b2c03b83010aca061407f907900da008400f8055002a402c17b858d1f8a000c84f82190b26177c07981e10c3214641fd80c302f6437c32182ff0d62195432c85a507d211040d18335070a127c7528cc91d563a6c754810b0bf60ae43af87af0f4610a4216840b0812141424688c318b243a424d8124893f151440791cf10461de43bd879d1f2e10b42de836508ef0ccc1968a56870b11dc6ef8de70a8a042c2fd83850687407c15c41e1853e41bc038823b0d9615942f585e900da007c00a858d201608642c981e0860301dc1e6807903320a7c837806d00e2008400f8055002a402c17b80770b1a41e4140909f04761b2c10c85931f8a03cc2f485eb01fe159417386190a3205ec17f86b10caa19641f48441060221147788261059e480a180c281107637fc70382f1a1260b3c80f85e685cf08640f0c763107a07820ccc07904761b2c14f80ff1f9e2fc41a1837280f301dc1e6807881bb) (ReplayFast.packedGroup 6 0x30c1ae836b0d120bb452986a90342081216ac007160a2bec18b89b48587294c0fe824b22c21aa215cc1e9056712340c0881a855f2a3c26080c3145901de382807683030acc31882af000e209c0e5921d0bd2094c2298fc503010ace15785e90dda001c413866708960d7406182af0b2e07a2157c007104e09d637685ed0b96173431385868477474411d426d960a2c7418c8afa84d713a482c823ba0fe185204ac5270a5e196c04a4227836e1592112c2d50e3508461ff801f07a1081658f8b05147e189458b41fb86ee1cd20f4c007162505b60b689e5065e27fa0f0c23b0d9603fc2b286d30d51071e1b1843314c612f45f741a795962b142608a32833f067c2584199a45a0efa0c9c1b50c75060622b875c82ef2aec18d8b6a82a306dc3e08564824b26a455a83171549044615d908081bf0c047e8409981be0264190832913e1026604c89ce82173dc48734109808e1d8205ad06509290266199832f1389006e1b5804280173d3c1724007800e006c37685ed0b9a3e6c005848b1c3d021e4c289af133e18944d3401b800e0a7c005801b100600ac83d848d16b901f635e86cf0bd9006e003829f0016200c015801b10360604185402d9ea6206a015c6b71ab5004e29383be80230d741af82bb0699002e003829f0bbe427c0cc85ed0b9a03f407b80ff0026002c7998e23002200ac75d4011a3563c146c286cf0b8603cc01b854104ca02d477582191fc20ba417b801500aa007c03883730102064c39e87070e161c4438687591eea1e7c3f2833503420cfc8948429085a160c2858f4d1e2e3c943fc89fd0dba14442af8f2f07fa0ae468a8f3102121272005c00701fa004c0cc85ed053e46ac2e5909f0bbe03cc0058ff504623f0c2ab807d00221b1c2c3802c802303cc008822680fb3fd48d580f3109219141338f108017001c07e8013033217b414f91ab0b96427c2ef80f300160b9c03e8227024a07ec136407d81e63a6442481fb1e21002e00380fd002606642f6829f235603fc07b85cd0b96427c2ef80f307aa15f4419800b00fa016c04381fb0ac23abc81a815110461ddc3bc8ec302ce1bdc3ef913f21e6160486f84670c2d021e8d5857d00161b3c0798f2b010e3f84174815f003e0dcc0c9870d034205447a68f38810f016c6fc912880fb03cc71d8ded1c36158411280af1f923d3406180c1055e1c346fd81a103d1002e0798e991092002c788402b9fea08c47e183d50aae1b1c0154013800e0a7c0cc85ed01fa004c7e18557046206c410b91ab0d9e1b04363858702ee08140e381dd013100460d8801080571f6c2c38b5c802302bc7e48f4d01860042009c007033217b414f91ab01fe03dc07e85cd0d9e1b0484f85df01e6004c41b8eb90a76044410c823b1fc20ba417b815f002a015400f8373030a069c74882130b52064c8ae870d066a0cfc0d08e9d1e9a3acc1bb80a5010e0ff475b81e100561d6403e833f1d3a0cd43ac86f50566042c1668eb5089e1f820f0c5ef0bea18542aa8ebc810f3acc05283770b52084c29d8ea507fe00e4302903509721ddc3bd87491eea1bd47cb82751a2a042c2de864d010e128a0d3c2190a7603cc140803704ca02048e781a703261c2c77a868f20323e5c3c18efe8223001c0cc85ed053e46ac0098eb90a7603f441b85df01e604447408c4704be02d48e780351d4a116c72241118a760a0401b80b51db100ae3cd87e7085a16f41c784328027177c003829f213e06642f685cb01fa004c36780ff05d20dcc00f8fe102be086407b85cd0d8e064c386833f2369004e1ba91ab01e6078429d856104d60b9c00981fb1d2600ac108825f016a44d43de80350fba059c39b85c51c8e044474f84630bea3b12015c1fb0b8a3a0a009c0f3054a00ac1088281002509ae0f085610a7646ac07f80f701e60f5441982c303f60bc412f80b50a7e1d143de8abf006a3a3c13581670806390c5568ea7015e3d34088868a85e303cc0fd8e7f14a614fa161d1ab0d8220ec15282af00563774057913f1f923d342d48de90186030442887650e1a00c46f781a1069a2164802882e855f00fc15742a589420a043a941e1a35603cc34b8edd05860b9c0f08281054a3c1a0f0c1e11d810b9e1fc8fc8858746ac76e869700b603cc16182811d5a294c8e742c39d2e210c77c42c1807e158c157c2590b1109b60a88ec2824b054479c402d87aa04942be826d1da600b4757426d80b609844258fb0844f054471541fb8a82002a0d3c0f3036e45741af82c1059a01547d84199800e1adc35e86e90dda1bc407e817680270dd470280130b4e17c20bbc1a7009a05dc2b28199071e45720f0c1510806170474b41778036060440d81770d122d7a04ccfc30a3a012c11887db22ba093404c41c785c61cca0d3c3d5034e15940ccc19916b9069e1ea81a716b9006e2ca801b113246b418c8884834f055c0b18494824b04941184199861206360db833f06b906060ab864e824b0b8c3928b5c81bb11641ea400b806e002a05ac25f0301027e4d28adf010b0cc45594077884e0d72016c2670a7d0046171868b06b9002e1329150801302d40cf83f6800f17a40088009005a002c7e2878b000e165c41985910b161bb403b402d8016165c00487e902490026008800b0b22162c2cb8fc5213e002467685e9106600b40578084805b3f1400880091d76)) (q (ReplayFast.packedGroup 6 0xffa21fc989148e262c18f8a56805b11ac5cd4013802600b424a442187da00c208fca39063e28ba073c7ed06bd02560259181237e1eca009c0e7000e025435b86b905420f5408f8a530842206c7a98557060e0c2c14e82bb0025047e7e1823105da012c33282e30a3a047c14e4279887e3d7a009d00902be004c6bc409581ce11f404a82a3036e06ec2f683d5001e1fba04ac007019a282c04a872c81cf3f142f585e90132206c1509209066e001c069858d0b2609e407384eb0539039e0f280e70616031435f8b9306b913ae804847907fe2e4c22a84ea8b8b107c56f4531897e30fa275c4eb0f0d102e314863909c90c962a38d0b04590b56192832d05a90c964a9832f12a9073614f89e881bf037c5578a97064a2b2208cc30f02323442037c06f039906667aa824702c6066429b41cf804214c20bbc1770816073a2e1c5b50d190ede91383b68b83033c056850a8b7b1bc483845b9848a0a822d7c56d0e35037e06f8b9f06522cfa2d2c04f031e17722cac9bb136e26f22c0c41901da41ba09bc0ad1af204dc0d943b9831e13921dbcf53076e0ee42ba830a8acf176c2b345598ab226822bec31b06662dca2b3c0ef0539157e4a8895f06622562249c95b09262b122acca9f063e2b222abcf5303ca3f6432b830a8aab0a44150453f853a0a8229ac3ff015e0f42278c4f1216d14ce4ea831d13fd14c600f81a306e5003600688548a1f143c6f44519a36a402a28ac50f1bd209546fb450f84c2096c743450d8b7628aa285c2a1055603dc14e42cb822a0b2a27cc0ad019d13c605783fe899f1884286861a85e30bc4075446f88de049a0a4c8550f0200348924137829204da162c3e507fd017e07b805e8233046416244cd815a0a5614a91c8861f0c3c26689c5062a270a266c32d06362cea262c2551b99128e0ad814e89430dcc837449f883a276224ec00712c5126e2b6859c86df19f420942a386de0a8615182a08923402420b4285808219241c5427985761b1435f86b104f2470c142446388c60aaa151c0070545004e20b801288cf001c231442580561c8c21282a088c741c4150439f875a0f942724327882e03aa190c125154e10741cf41fd837606dc0214115822a07f2186c31b17110b164ce830d133d046619388208037046408a801b05890c3e1938321061e274a227c6e70ce1112e2669108888327a44f7841d13d910ce2d786828853114c1fa844509650ae633e843483d707ac2c3426b84d6213c15c8b3e81330264210c7c708420cc48db4421902e2ae2208c36d0e25102e196831513c5073e0e78176870b102c4d58385156d102e2ac85148813149c28f859c87e3195c32c86b107ca0efa1eec78d05e90ea67d2895687432e0c5e642158a5208521cfc9a515460c5c55941e983d2268a1cdc6c108310e5656a895d08462b4a1c2c33115d505b60b68ee886ff075418543778dda112a0fac1f51f1d07461cf81d086c71bac2674347800e034a1a1c25f0e890bfe8d6867685e3105c40142e792d21b0c5d342e59fe22b4a16ac33312d5005e00b8fb68587005c27841e99f7207a215cc32d138d0ace62c8d650bcd09f618491ad0a6d09b613e826c855f0cc4518429f865e0cb4509427d905a0cb41998bbc84db2ad45748331135109ae4278a96849b46b43724233944a0c5c5c241fd8232010a0f4c9e7062a275a0cec027033a29ea0efc6ed0ce1074e2608bd282ef05dc4f941cf8d9226ba0dac52f0b6a1f4c0274195a33211920c9c049225905461b98fd08277164c2724121817202fc018410f86be043c1ac40df86420cbc4e740958fde17b2045c5ed0b9617340f54007800e022c04a8a8314fe037c1928a8c81bf123c003808b012a29fc541832313310256045812101be17a42f58195012a030c1af835702d61a042b5848d20b2167a04ac195040e022c06f823301fa04ec04a81571ef606d42b24095832a022c06f823301fa04ec2f585e90242001c413829f01ee05441af835702d61a042b5819320562da40ac81df012a31220cac1210565037e04580df000e209c83e86e90a0e1b0413540df811608c407e829f03fa294c06f86e90bda173417340df853e022c07e81cf14a607f41af83590406065439180df0a4e312411382fd0699073e529824b049a0b0c00f80210a4e14a40e9820304fa0b1c0c0c5d506bd04ee365825b04aa3172090c08b000e122c582832115e902d62c385ec8117001c05a8181039e26641038a8d15061b7c41380fd06322a040ab813b1ef628b4090813f026207cc0458f5107421dc40c291ea839f001c5468331150502d61578181000e209c17880b50f4a07a40e782d484231b4c18541cf88b61a2205ac0fd05fe060415782f1000e209c13682b906da17ac2f4829f016a3d4c32c81cf05ca200c837817b0a661a8c84f821084db0604178800704d90c066f982551bc10bfe0f482f18302123415942e781fe037a159c00705a90abe00382af05662a12172d1a309f10ace1578181000e2c141978b1c855f001c15782b3071e2a1a159c2af071e03f41578ff514a60acc7fa836d08b2116c1ca82f522ba0bf42b242af81fa0acc003829f07aa200c1728a53090a2a1c54492110cd60aba172c2e300560c1a16ac2d5161e0cb44df42d5865e0ccc4d942b982861a22159c007104e0a7c07e82b305aa2a1415c82070cd6) (ReplayFast.packedGroup 6 0x353c32480fd230205e2093c653089d01fe01e8ea31a9e06fc02f82cd0bee07b439c8f151eea4064230845100fe3c6c78f8f1d0a56126404d83df1e45017e0df805f228901fe01e8ea3037e353c02f82cd03da116c78a403d846200f400580071e463f1407e8f211c2a099c2f189ab02e61f2201ec2ab059a0bb472e803d0096031c05491811fea3d8c78a8f21024e38540b9826700fd049e6a781791f7500f60a4804b05da460472e8f23059a353c0d281bb03be3c6c1fc8f15007a0e243c0871f024e059c0b982d91c29077e0a483d703823fd41ff41498096353c06580cd10721aec05481fd1f863d8c28e82a10ba20a7412887c30606077c904407f806a05243b9400d801a01fa161c27103a107160209181058603ec0e245f186e648821dcc6a50d3e07bc1dc45ef812e004a112c4730449170e2a887748b6b17f435545afa19248722d2c0c5017a14da2caca3f0b2a12344c34595945a0cb451e458f883a2b7a23ac00b000e036c1968ba888d710cc2d2443d8016001c21e442388ea11aa078cb1b12c2108c58c409380320084049406580ca03c2158c699099e0ac43814549960e1074586405f8016017a296c0812022325a274c45b07a9137e2748aa8892341cc70440f981f23cfa235c07302c90eae107856107550df600580070b2904a609485c3009d0db61ba805b0df10dae2c7921c843714b4292859c840f124409c419d8a923ac20b0cc8d1f19055610c8075006103e676682811e19023680c85ae811319b40a0400b82aa0a8c07c800b011a05e4235808882ab123400580b9017e04f423584de801703f400581438bb601ea099c0f30731002e0058157040e0db41108155026612340a182a1048a1e6406f41558016081c7bd400b82aa050c247800a82ab03f40b08207000e40ac5b48155033a085c025869b015a086c11a851d2306142a10dc6c103621eca0cec48f091a1224003814105420a2403d868907422af486a8f5514a5058607e835f06ae1a041b58489040e001c24083ef16d21234150828902c201ec35386890cf2089420c83a082c3001c247848d16d240ac1ab835f0d0205840a082a10912086c344819d139a206409c8a530b6906760a0818106fa294c55e4161842e012c0b084df0a4206722f3c3dd06bd1776151817889c3001c0a0421b84360874270818080870a8c02145db85120a822e6c2a303f9172e8e2819e8b8f0a8c39e44af8322402413f8687095d16d60038e84833b02b40ce428d851a1c8a278c4f101990bce17984b08b63431460d45af878210520dac6b70369092612482fe8af727745b2455f87aa200c0094405880a20e2153c347054d135e26b8278816316c4058453f81a6001c488453184061bfa26ec2190c0d052e0a5896c83c308640f043af8bb605141f3434b869629dc53e84bb14e905161d78410823f047c4c24135828a04d4018434b8696130425e8c4485372ba4552831f135102c614d80b088f7183408e846e85ab105c40182d488df076433e8f7888d700a4446442580324652208c1d908310f9e01881d907cd020e2378082869714c4625434595de2ba42608a38864f0c9c1ea42e9807200f46e542d5882a104c07682e8858f05f47f9429f97f22fd420e8bde8487256c56384231589079e2e387d883b303a43e541cd9e8e2f3a0dac6b90af5060e7088ee104ae3a6a0bec1970961006e00d82c6827343547aa8566825f04f480a4095865e2652047c5b31f91022e09c901480fb0a7c5d98333039901262da834b011e090a009c049091e004a024c049002604f416a8013009208047bd8b5c8093004c00380cd0092022c1ff8463054202bc378812f14a612340b5906702fa2b22024c013012a022c03e8049000e02ac85b80a90c750256003809522b505f65198ac512422b0a04ac00701161094045801307f60fbc253848d0e46001c23186e9012a294c249416b800e124a0acc6b120f5022e009848902d6001c0668013027a001c00985e9011605ac16a818316d20fbc0f3815908f505ae009808b000e034c20880130bd2001c0b5817d07de14fa0bed0b7015e11aa0b5c08b05aa17ac2f48013000e43ec80e81831ef605640da8d790e961f4c1a2817a8117004c10081d705aa17a4150874b053a022c1ab835f139a05ac81284810fa5022e2f481d705420a74009817d05aa48940ec85eb1f8a35e423c808b036511ee2d7841912d9104609e815303050b562468012803b197c29e801c826f0cfc18240b58bda172c2e681ea8027004c05a85bd054102d605a84870025036616a855e816b02d40098007214a033205ac0b500261bc4242874b0bd2137428481d707fe02bc851922508f6001c06982a1053a35e41af90c902d63eac31c84110fa502d600990a5016a001c06640b580261bc424285e9244a001c06984dd0a12075c0ec8fc514160a8414e8479026e022e0c783da8027004c06c86ed016a004c06c86ed000e034c04545d593822c0c588423384662efa2abc5571375170e1a585c28aaf2c2c18b8afe84eb001c069827489d71bb400380d306ee08aa06cc0130cce17a4376800701a60a8c02782a109d621b40a7812903ba07540f286d70b6a0362275c0130b22001c069858b0bd2199c15180a306ee0d6400986670b22001c06985e90b160a8c05183770cda0d747e281bf03821d5c17a446b88ae)))) (q (q (ReplayFast.packedGroup 6 0xbc7268e511eaa0bdc057804b0462055416687c90202099c15a851121f9042673381091c9a39ec0238e610a8a064c6ec880f0ef21f7c3c087110eee1bdc01c8fc51cf2099c7d341098326376473d80471cc209848f782811caa07d41bd8e5081eb09848f740c7808e398407d8dd900b63f141378e4c80b303ec6ec806904c216742a98e4c805f01642a2903504be158c3bb802f0f563d7418f8c9a80d739ec0238e6104ca03d48f7828106f63952023c047079a011c2a8806900d6011c03480c71cd6100c0fb8e7b1cea1114738916d0f221e144028108818f0fe406341098b863942063cfaf008d01ae24d8e66808f04240638dd9008e39e473d85e302f21984735806900d6146c0e8cbdb1ccd05e673c81091cf6178c03483f9179d042606380451bb1031e73c81d1018e39e47fa8e4d01ea090473d40c79cf208fc0348265151502c6167833d006501a60638e4d016239840348dd9007205e400380d30bbe3f147e1804b046239e428e82cd0b1240d43fa85110ac21ddc7288e670eb201d47aa88030f920b8c17b878f03be0ad41df906902020eba063c0691bb202c473080391cf60e243c087430a8a05e41148241049d02c611f800703fa3954026912107fa02b473d817907f239ac2d380691bb2177c40a90c91f56031c8359181106239d48518cb7048203d473c85eb02f6089473380b108060422112c3c3044908fe7fa8e4c83fb05e473d85a900d237642ef8ff504ba39320bcc1791cf201a46ec82611f8a39320bcc06904ce3762034c00701f6000473c8e4d03fa01ac0348e671ca205e412c823e83fb07f40038257047e398212bc1fd00820004726803f01f639e42ef8589058215747288045114641d20bcc0011c9a398407d8e790a82177c0fe8179226907f607d8e790002098c72641df9cf6001c0ef8dd9019a177c1448cb704ae39e4838853b0dda0d0c728829704e207f47268fc30a3a1f0c904427184ca0904543425781f63f146ec8e4d04ae09041308a8684af03ec00382571caa4484026824f1cc1095e2ef8e5101f637642d48fc51c9a095c12ec2811029093e1c1801284830a042aa8e548327011473d824103263942120c0fb1cf2178c0008e4d04b20b0473080fd047f03ec73c80011c9a150410781df04e2399c1ba856107f239ec73585a721ae100c2e487dc83bf19d4022c045079e3982022c0451cf505e63f1877f212502de1678e55212a00ca022c383008a000472682811caa02b487581c1008203f406580b707fd01160008e4d01f639e4131800123de3932000c0fd055605e40008e7b01f639e429d85df1f221f2402281df1ca2097417c916e83bf0ab428e8f91205a19243e181de808b011407d8e791f22085c11f4179808a03ec73c8f91000e085c8c08179047f15842b18e671ca201ac401824f1eaa06640efc02b0fad05e67fa8e6101f639e42ef82ad0a3a32dc2c4825d1ca201a435681790c9103ee07d90a11c9903ee0ef823f080207b4730854d007e399c86a9079071a0ea472840b7996e0a0472a80b70b6e1e8480480fb0eaa01048178276847f39ec0f68e612282399c0fa8e5107a6064a0fac03f0a9a0e343bb8f5d04aa47bc8fb864705020b3416782f71caa1ec401941ed81fa0b0a07ace5104be158c02c8e7b21fa1f743f187e51eba1c3c3a1824101ea0c442fb41d18bc639ea0dcc3bd083105fe22d845702eb06fc2784167855e28e20a4c149135e2aac18f8aee829305241868a2a82930ccc18e89e282570aac15085d1053904261758adc8163104c0588414820b051c17a40c98f9e07d2048c41d00f902060058007088101fe23a8e8480cb04ac173832f05c9018e2a7912a807b05048148012806700f40b380631cba0744790803300fe385201ec03d1d46074479081491dc609642b180331c2a03d438887e521fa3c8a031c1491dc600cc70a8059007a3a8c0e88f210a824362019cf23007a3a8c040803b1cba00fc78a80010066018c06981491dc60744790856304b215046a785e30b061f7437b8f5d1ee60a2408480911e3220141d38f1b080202bc1fc80c900ca0d240dc8104812301ac1e280908213020401e8ea3007605fc72e408180c6052477181d11e42158c01e8ea304b2150479185e30b061f943a181751001018e07e81d11e42042478c81491dc6018c0798563007a3a8c12c85411c2a00dc04092070e0e1c447ae87e521960c4c64b410983da042478a41ed81e60524771803d1d4603f40f641098016116c084803d1d46397401d80f302923b8c0e88f210ac6096470a805901021c1c7ae85db047d09ce2b683c30b3907b68a58e1483a3052477181ed1c2a016401e8ea304ae07446a782731e2a15348fb802f059a059c02f427388b607420f6c86703a3074416c81ed1c2a09cc78a83c30aa215b4145845f08fe01ba16cc1d103da3854139878b1e2909ce0a48ee300b200f47518e5d0a9a43620f6c1d103bf03f41e580410ed5074672e8f23007a3a8c2a381491dc63c64031803b04aa20743a0877f21b238540e881de82eb0104166803d1d46353c29191811cba451429580a902e9064e03486fa82930a841488ef30512052470a8f23007a3a8c13080370a8e0a042d482290e721d043a4877f101609cc78d809b03da064c72e82f512f907b601e8ea3006e0fe40efc3891e2905261508041052e) (q (ReplayFast.packedGroup 6 0x35c6eb426b8aa2117a051c1f70aa207b422d8209088a01e40d98df11c0e15bc24c80a2836706cc23c8d79049e4892035c55100f2116c0358fc504d609840008ec502e6096c74690290f760b5475e848f080627da135c55100f209ac0a0828b000e02b42498295891205b2135c079090e09ac121849308fe079a135c00723fe062490540ad8856104a035cfc508b607b471e80791c5a169c0fb8e39015a00042a8804d059a37bc01d83250bbe1dd46fe8def059a151c000803b045a1ce47ba8f5d05ea0954035829d0912121c2df82f7076e191c712406b9c5a1004035916d1c6502b60f68e3d1f8a37bc1408e0f015a11e414a824f09c2472c1a792251af1097617c82b2847f073c1284209868e086a051c51317de35a40688aa901461ba42cc402f8b5a0994140802e828f15b41044011802210c428b4063878e018a082c1051036051c7a9823f10ca004c1e6831e847f001c2c985510bdd051e2b781050bd608fc40d85e9070609742cf854f0aa209ac32c91a3009e3f9426891a5028e12a43dd426ba14a125212ec2cf020a001c242856f01ea206c06985cd0b4a019211fc099020b04142cb826a825317a400380d306ee17ac12e84a3047d04161c6800701a6162c2c885e90bd60e2402784c707060a84082886d029e04a427a4105871a3f1433681050b1603d417e85cc871b17a400380d307120ddc15082070b2e0e0c0bb858b0b2217ac02784c7090e0e34092c57b02490e3601684f312e10e262f486bf049d0e0e1c1862f071a001c1c4438d8706122c08cc38305560d541c6821b0232199c1bd837e871b0d541c1862f024e04621c4c4ed0dce1aac2da80d303960aaa1c1c35501310dfe113815b02410dee00a801f0b7209321b4ca5b06d212344c6436986d229b42458a5a86e7072c1274369866628d21a4c00b000e29244c9831714a90b1e0e0834f06aa0b1a1a1c5611c410cf600380d307cd0c7e00380d3214a125409781531f110b6e01d82da81af17cc06b42db89f61d0438e87390f4e0b842268f8d097e3e4a12bc2db04ad0c4e1f4851286230f4c187c00703890c3631686230bb21b320e8c4590025000e00181d082d3000c0b442f380061cba178c0030d650bae13d82508453055c11442e78d6a1ba481f429d89fa001c550425f8a9e07bc27242358ada0f6a096c2db02e604b20d6c65d20510576181801280ff03f40ae80b9017e03dc01482030016001c0e085cd0a6e206c0d6866f0a120c3c061834f0542081c03f41ad835a294c2c38231046a0d3c28f8d790a1506b661981ac82bb02e405f80c301ee00a4101800b22ba06fc0e085cd0aaa09ec29b815d02ca140405b829d021a14742b9813905e63f0c187881b05ea0d541a78ff304bd0b962a7866d0b350b6600580071ec2002c003832d062a277a16bc7231f550b3e1e383cd044a0f4c009404988b2012416c82d680930b9427182cf072e423406986eb0d560344284856f08b6075c7fa812b00920bd2172c39705ae423406984e30dd60b6455480d10a1215bc1bf42d9a2e6141a16bd08d05550b3e27384e30dd60b2e1ab86810d550b0e20785dc85470a8c16542c18546467a02fc2a300bd0ade15183b8856b0a8c2f84129854604a20a8c2a302a10ac6151857e80930a8c02441cf8546073a08ac2a3022902c615180b0855f0a8c21942278546089a156c2a30d4502de15180b6853b0a8c354427b85460dca13bc2a3080909ce15184dc84e30a8c2b2400f8546003a137c2a305ad097e15182b684bb0a8c13d422b854608aa110c2a3044107be15181ee831f0a8c0c7417b854605ea08bc2a3022d0436151810c81470a8c051406185460182027c2a3009d096615186e90cfe063a12bc2dd0001094e151866f08d501fe003807e849315dc124424f8546094a120c3a1000e25b211fc2a30bd213aa114c2a3040215c20e2c2a3038908962e790d50b0108761fc8c8e83fb154413941f588fa03aa0f3c5cf00d227220efc23d07c635aa09bc1dd026d07461b481e683331a642674193992612820bcc78921e105be2b7851882d305bc0b48fda813b012c27c405780ae027437a4161820e05820aac5430561051602d852c821315842b18e651eaa393a07dc04b019d01be003920a8047008c03740498d6a012207ac06d0d5903a6074921e818f08640cc40b7843214c2058c2030e2901be00a814480d7087423d40698ada01ba024c6c1009101665a48b47086e107c24e4047883a2d82022c613070100e635f86b7172500be2f18814800339ec0008e790bc6016473580471cc201a401c81931bb200bc72887bb05aa074201cc0011cf2016473d80471cc201146ec83d5005e394401c8e4d1eaa08c4178863308e61f5a01cc0471cc239ec0008e791bb200bc72882410071000601c8e7b008e398400083890eee1bdc02c8e6b00d23f1472682811caa01ac1e38e67100a031c72880f31eed01ae65b80471cc239ec07d8dd900723f14726826105023954056829508f2094c8fb8069098602c46bc40399cf6016473585a7008e398400085450dfa01ac73c4001808e398401f80391c9a00046ec406b808e398407d8dd91f8a03d47264059808e3984034810900d639e41e3856d00b233a472691ef1cf6011c7308e4d23ee0a0405b406b9cf6011c73085450212064c6ec880f0ef21f7c3bb875900d6) (ReplayFast.packedGroup 6 0x173c85d8fab07d6034c205825901ad019e281810709722f4c26083690482034c0e6812d032e173c00e808b219e04cc86a841903ae03b409a806702a2004a045c24101a60734096801d0b9e04ec20c80a301d20794076813500ce004c045856f0722125209dc51d01a604b400e819720d20ed4009813b03360b0c212413b832e3d5c020842108dd04d60f2801902c104ce8729069002504b60cb85cf076610ec7c584b10d7e1ad41f681c9026a0ec426384b5026612a2083c6db1796140c25e8369020e07341208abd0dd23e6c5ca85cf120e0dcc1978bd0820f002c003811881ab04b455c80d50a06041c1a28fc6820f2b5c0838aeb15722b2409d85a10b1d04ee06a8a3923ea2b92083cad7000e257c2e280d514722ae415091f520ce2b9206ac89902762bac003895f083e2b5c5648adf1306173c06a8aef0a0e0a841a9828d02f6164c08340d582762bac003895f083e2b7c56b8ab903fe41b43b882a70f9e2b9425d80d48277177c15580c315ad04b657484851591041e103833907e2105a07cc9f50916482206bc23b0a0d033e377861e8167163409d40ad8bd2097a053c2cb06bd0296329824c814707344e4896c8143200c7f0841881370f941b740898622022202bc56d00ad023e198861c8107434c5fb4079801627d202dc55109a9015e1e39174807f00fc1744053849e013e0c7859e806f0fd43d484ab095e02ca01ac0fd04dd00be05c85370b9900767fa9105026600dc029803501fa00740178485009d00d6026803502c20794890812a80a700dc155804d006a0584038821908b207940dd81bf1fea002c07e812106fe007408a848b05ea2cf2027ca53072a0a3c7424037888a1164026803502c207940e081bf1fea441409980072122448403c80cb082a0904246847d0726198c01b800701a6079409582fd0c1e0b9c2f6403783ca0bd417e812a806b3fd40668035009a13e400580fd01fe0074229845908fa45748e2914d0b8e00dc0b2403b809e0d041154037800e0d7c0c08d6905fa142a01ac0cd01fa00d4242801c806b04cc00e802f051e03fc0058007009a441423e845909d247148a685c702ca0bd417e8a531d0900be2298133005e11147af817d0d8200d4047402f809a47b48e29019088a067a00ec13308a63e24222851f005e00740be8f5f015e0fcc3608035886a01e200ecf890a3e3f2c099845908a611140178035003a01340b081e5082a0cac8488240806b3e2428f804d1ad2136c27381611f96079401b402f826600bc066901923aa015a017d0191f1214942228453009a172c02684f9003a3e2429c844508a6116c22c8053220a04cc0aa802f1c5e016c71c803b1bd100be27c8155013600bc0008e6d1cc6028c7248e690be60de42b087eb041e30da017c15509f2020c01a8f0b005e3cd204dc0f9162500d6083803502aa13e404d8f010502081204dc265041e033c04d83a306d9020e01a8ec71da23b3475f8e951d263adc1bc81070be6158405282130f9900ee01d85f305c2020c71a8e291c120a041a181fa81070b842f9881f0fee1ffc3d38743014e035c403405b8002372c6e98dd11baa0eac6e7401d9f12147c222845308b611640299105009a04cc0a581dd03ca007427c808300b63e2428f8133015e0fcc1cd842880b712c40aa8f311d9e3d0479d8e731e7e38dc79b8f0f06ea016c10782e10076041c38085f6810735a47c28fcb019a106c02bc20b048100de20d8240803b116c0d28f890a72111422c8053220a05ac00e8dd71c7a38ec6f682630b450076882805308b2116c222845302d600747698f3f04c202b200ed10500a6116c222816b04ce0de4229845b034a3e2428f853908b2014c099801d059a0d3c6bc80371c963b3c6758ed51d763a64083803509de17cc7c9856100b6084c34a869302f21c5c0418cfd08d2015c39b80a10b5605a201bc0370bee1ce43a0873b0dee1c3c3ef91a71f4e399200ec45b1f1214e422c8053003a3b540968000803b116c22c8053035a007472541ad84ae2d120b5cecb1cde3cf411c8e30829701340a58161844e06ec158414b809a052c06641559796296c25f8bd2829703fc2e3413387823e2428e804d0296001c7c485250a3a0134099414ba2ea45741388277208e0732099c839229201e41dd81d9094d02b67a182db1ced028e7298e49050239ca03cc04d043901ae1e6806b00d301e42a8842b015a01a423f828a80d701ac270826b0aa240a402680a301a20a82035c5511f12121c135806b02d607f40a08487026612da068c7191f060e2a051c2ab0bd601e42a8859f031e1114163406b9fea154403c804d08b6111403590290282167c00385690ad605ec0d982c70e320e2c150406b88b601ac2e191ff0366142a035c55103ee01e40f6845b091e11fc33784870412028c03580070b16079c068814b020a282c0aa8e890d32143a0aac3dd2441028e12a826103da01ac03c81f70aa20b3422d844501460584111803b1bae37346e881ad02a9088e2a5822d0e7e1fc41118e27197a38c2111d21314e21a6432e90291d1105861308e2f1ba617cc408803b06661822051c1ed08b60954130807903ee088c13581b301ae028c24840d79c560a0470240a383da111422d806b059a028c34c8e311bae17cc24c80a70f5a0582051c26b03da111422d806b0a960b3405182811c62))) (q (q (ReplayFast.packedGroup 6 0x6a4393874f0e421ee4395867b0016001c1b3814d05e6028427f8bb70b0e12941eb840703122ec2050c6d501420a1c3ca8b0881431b541b380a10bc60bec72c408f801605da01fc0ab011e00fc52c408f8016023c0b980fd024603a4076831701522e248fa8487010903b60038bc3178a2ee42f2848720ae0212055c17301fa087c05580e102460d94076812b01d103b60058007010a03b42dd848709fd03b62438b0081d3384c71d8e3d101214f408540e1948e0c6c51840ab82e20c5c19886d9015616541a480df8b764172055c6d91ea21dc4394800b0c4a06bc1b284b9015619a45bf40d78b720c1200fc00b000e007c4f78a291326189450d401f8016033c003801f13e6265c3718cd103e612e408d905d0cd2142409686b706320c244f1401f80161b542dd82870e9e204c3b7801f1316474c4f5401f8b761b540058f5120be230c4c790c7097219a400f40cf8b2a26e44d986251381032e17183d906be043c290802f223901d608b846480e70a8414c807500e601dc13840458016001c02280da807300e408340b58c6a06aa012c471004902ce8188984809f030c0274097855a044a04ac16d019e404a049c5590afa14ca021c0bf005d00de19b80c301760304369824d00860c1401b86b70892063201ac079091a024c0ee81d50069024e003809307a6017423382a10d720a1414985cc8127001c04b4083800e05d2010c00701a6035a00fc09508ee059a00ac16d0bbe14fc00a801f01d20a84244851d0aa2001c01690d5090204ca00fc007002a05b45ae80df057e177c29f802b20f6420415e82a10b7a007c123802d082e2e541f280c709ca08bc8ce401596ba0a540b6800b01a6037c04180b30ece173c5e88093002a00841d980ed209a1044253906907ca05641cb80128127002c3b385cf016a0064013809302620cdc15e824907de1e3c0dc40b580161d9c2e780c7027e120405a841900820fba05ad069077a15d483d40b3852a05b4005808316ba037c1978ac509262af424080b306b641a4009907b051600aa059c0b3155a43544e48a9107c62b0c82d8a848167055c08891a3006e00ac83482248107020c1978242815b0f241e0801303ea489a04dc02108fe0ef2044c347016901b686a806c810f09546fe40858016155c005843d0b7608ca032c00b0b7d018e29e814480a30bb402f404f801603e201fc317149900f603e8ab280130024069866d007a14a429780ad042900f600480d3007a00fc05982aa807f153c336803f007a1214246847d078e1154032845907fe111c044800901a6149c04d84f70b660c4c00985eb02f603d4065815d0b9a0364136841f00fa03540428086807b1164044866d0a9e00f201fc45500ca116431e83ff015e19b401f848d013100fe032866d0a9e050422f804f05410026032866d0a9e001c031800908aa11642238629099646a481082b907fe014428540098012001c0a54009800e018c07e800b01e60194336854f0c220b348858141099611541728215204213dc24282b907fe15ac7e180c3018202ec12683f7092e18f422380510322117400481dd03aa079425982a30ce6038474481490b7e16ec08f803f070e1de43ce842d074a29e418e8a48823f3f8c0c182a504ba3862070c00b0292047c1d2829a801303840048270829719b4820406580ca19b40a0806507b615bc0a54065878e19b4242815500ca435416782a882ab002c90441058ca6402a045c56f0f860412027c00701a60dcc91286e90a9e02b40458235009e09641ff90d507a1052e18881d082770e3c00e40ad8bd602b2050c5e10d220bc2036c24b00da0282073c0e706b9020e0418976812b262c04a8984816b1bb405a413585562adc09a8485158d04d609a8a3715ce04ec8278aec82772b9c09a8a3700163f1c25e8ae30ff60e1209ac0c315a9007e00a801f048a0932078c803044900ce5868033137a0cb454540338912002c24680f0801f003c16e8032825b289c28689be8257000432f8e3b02e639da000c00102e638f208cc01d07a903a6912902916ba05640b640cb8a5e1f4c15740ab94320c5c5bd40a997020c5c50f4017800e012c07480cb015202bc89088391f8a08c413a80ab01a604643788ff51f860a84095851d04a208a400b812102c60582090c327092904660038fc508c5041e1bd82fe81d33fd411880ab05c60d3c0dd81c10096001c8c080bd1f8a3f0c150851d0a3e174413f80e907160a84015872307fe09f4103827907ed03a614b827b04e502ae7e2804b000e02ac7c180e90f661ad423140e9800e3f143748462818f173c19e40b781fa3eea044c3d30111018e2b680628047008401140b185da0bbc000407380e6031a051c0b9016d022e2a782b680f303f40e2406786760eba01bc2bb060900ce16982df1c81003e00082d10065000e08380670016000c33f8079172a0c8c18b918d168a2db40d886cc8007000c0e98a5a8007140c1208067000610d425c8107032e1b0426b8007120e0b04090815f1ebe10bc7c5800b16da2f2423687b70ed204645e983711729000e25c85030482041c03380e5001e14144838002801f3de4360906a8007001c5e78203032e003c1ce824105820fb41f5840d011604848348bc909ae056c3398b6d006e420c3258b330f6a000a045c0e50161019e0838503048212e40e680670cfe) (ReplayFast.packedGroup 6 0x86c0048055007e1ff43e28047000602ec02583ff00c2071c1fb8d69243a1a0403b84350a3a015c138809b03450186003882b07c60a7a025c00700d601a421b400380aa000c5e64047834a030c00184c8807303dc0028007007100fe00280070282197407b8fc5097203f401f8039808e170c01c4047800a15bc07b80a3018602fc0388160807f013c0cc8e88807303fc00280070282015401c80050cce001c01f819320de200c19f91c5039e0ffc8f384ad04a500e601b829900e5007e25c8005003e030c1e380f700120154005848b0072479c21a8d69008d00e602a80298016001c13680910709007e014801e8067122c1c0401f801603e425c80050012015403f8333003e0dac0aa401f891616c2002c055000a00e45628055000a001c09a801f007228cc019800b0dc2482c0259057158611fc8cc84d303bd012e01c8005000e04d4446805524161b8400f8a330066002c24a804b047a415c5614039806602ec0608005007203dc021c0ff007b0a84144807b00aa002c0038321007a08dc3e880a4807b001c09a800b01aa09b420e803d134900e607f8033003e039407e808d00aa0f5424583ad0182001c1508b770872105c03383e507f6043403090db08161bcc0f7839f0c7e0d7a019c005157a122c0aa401f800a002c061889100c607a2002c0fd00fa001402a801f01ca038c4018032803f086400f80430009007e0028055003e02040368033818600ca00fc0fd1eaa01f2002c005001601d400f809902aa02ec0608038803f0204002801f00ea03fc02a808310063f440a891c5010a30bc3c7833f0876073a042c0fd00161cb424a4083843209140aa835d01821b4c213827080eb002c40d401f8432015428e85290af20ae4019801f017603042bb8529048e092413e82c903c1007e07e800b003e024a002c08100aa001404080010aaa086403a86d106ba0a841b082bb048e07743698685003a156a03ac0810432194c1af82a1089e1a841864005801604947aa806d00ea0012040c0fd00fb0004529407996ee10d2039c00b000e01cc21a89fa80ef001c0ed8147057101d619683150016127c16c4073800e03cc1cc843500cb0cb45ce406381ee010a02ac485090e002c0b6405180fa027a01ec3310079013e5298009009e021c6f7404f84c22642025c5d30bae07aa024cf53029e125201fc10502dd009600380d306e50086010800722a500860108007004a00d4066402580421ba400380cd0542007400982970b9a022c838402180420b5c02580211f56001c06981cb00f21ba4415804900d6004c29a8083044a009401f4049809600847d58681000e034c0e580790dd220ac027804900d21d9c02c83290925013e0098535044a03c407780570b9a0d5a025c00701a60a347d5802180120082023c11b06660d2a022c157006a04ba01fc28b0ada04ca01bc48b0c01007e09d83d48003002c0288fc501fe012c619801f000203f400382311f863fd40d8835106aa147428f8d790a163d54175823f07aa45741b180b509b20652019c0fd005f0464120401f8002085c619804b01ee03fc7e2802f024e007c7fa823105420b8c0d882450f1e00cc17f84df01f500ce07e800b044202bc18180970241007e07b8217009600bc07f8c330002001c00f81b1006e170200fc00118663f1409380f7042e012c017800b06ae04dc13886d30bf100160058125000e0c8404082d90636011a000c217009603dc0658231042e30cc02580f701fe002c0288001066a0d740e081b71fea02e403a8fc5009603dc10b802f0186002c07e81192025000607b804b043e085c00080c3069e00bc5c880c31716001c027831715ee07e418b86d920ba16ec5ad40019f8a30cc0058007043e0d7400f81dd000a0004019803f01ce1ecc06786730bfa10fc27f86d50b760a1c3a788130ede1a7485884bf13d500fe0058fc5043e10c404e84cd008a00fc059898a808b002c0678065089608f41be403f84d203f4005800705061d3c3b790b113de16ec764899e8067002c00389f30baa28a44cb89e320be0c643b68a2b0e9a17f48dc82828003007c002800b000205da002c1dd1f8a012c61980fd0016085c369853709f21ecc35f86c10bfa0c1c9168073008a046404a4001803e0b3400580511f8a30cc07e8007007e039c1348431013a133411e80010b2a0d2421f85bb08963b24190400181fa002c079821f006601dc000812b1d92015400281010246108c73b8dd700c6399203bc0070b762c04225808509823f1c2a44055800204ac03b817301d100ce0058007006613fc141844b0ea2032421e403f800e00fc02a834903162edc18b8b7c80ab00fc0e182cd1f8a30cc07e800b043e1b5402a808f0b2a037c070408f820605cc0c583e1011e03a202ac03f003e07741ae82cd001601447e28c3301fa02c402a818703160f8403b808f8b762c2418b8afc80ef39dc6eb8e5b0a7a099c404875b0fbe04242c2405580aa165201fc01f03ba0d74166800b00a23f1407f8c33043e00fc05880a10b2a0d2402ac43f0b7617f473b8e5b069a10c431b8e4e803f0d74166800b00a23f1407f804b186603f4079821f042e09c40c281a100ee015400f80d7007e02c404780a10b2a0d242dd8e771bae14f413391291fea397a050c00703e206a4393867b0e9e1db485880a115f23f7c5b340a183e2)) (q (ReplayFast.packedGroup 5 0x165c2c8858b0012010c333801100a600a47e2801f001e03d4003806b05ea182c2d98f79048245fc00140078052001a007c00d00023f140028667008600242cb801300d201ac02c8129001d00462f4800d81120002002c4870001000e00086ed0042005c233803700860042000c001214a000400280450542000c026801d017a006c00682970b9900361858049079a00aa001c0010542004c14b800301161732001c2a100260a5c0008005008a000c0b185cc8007125400180ad07a90016000800d103604f4100812f16d200ec00e8013000a3d5415a802e801b4294000c0370086005c010800d0002000c00a40018542000440d809900320f7400485bc8003004c1508001002300242f39220800316f4000801107a9003615085d1007e00dc006804d008e031c02d85bd027600060008039065e00b200cc03304da107c0284011890603aa003c5e906b2009428340059eaa01b2001c48d059e04ec00284550b9e17b40f18099241218ac31f82c507fe000c01e81b50c920372002c0050082001c06287230056173c283804307aa004c7aa801106be179c0ee87d6800f078c9044005800e173c011922d0009001e917802b0086006401380310abe004c0778291027209f408e811508ca06f4003400180021d9a023c00101a100b6000802c808700040bf403f80021c6201ec143073d00ee0a181528073000424940378002282a019c00101b100c6000805c8053050c1bb401f8286131a00dc1430a6d003600080cc80170004155400780020832002c1430061000e0a184e48003001400083c700f2001c05d80c101ee03fc01e8055000600a2003c00100aa002c00380db1d0a0ccc01940038916000600080fd000a001c001805501e600342e181fd23fe0e642298514801b001c02a800b001a27ec032806e801b01540038005028200345bb803700e5003600280070282199c10d800d157a08440059012801b03f4001800d08ae1452006c0fd001a006c12d82611c7d006e2628dca801b03f402780050012067400381410cba000c16f800d06023e543be87f114e2006c12a8de90886379a00dcdf7088637d2006c0fd009e0b7c0798173001a3f8a001c0f70006006c02a80071d0a02ec06080428037001400d83c700f1006e02a806f000a001c0a08667157a02ec06080c309720024079801b152e069c6b485af0732007c0838f54803f159c150401b800a19bc0618009059a029a001c0f7000a3f1425c80fd0012002c003801f0282086c0ed86670cde03fc01c804f1d121a6400182cd00be003c08a801b007608446b48bd2800700147e280fd097200e40278e890d32001c0a0866f0812) (ReplayFast.packedGroup 0 0x1600041878001006a123405b400180021bb40108005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26948 : (runProg 6 (evenMask 217) (s26948,get4 s26948 0) p26948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h70 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R Z5020 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,(R Z5794 u38 38),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6783,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z164 u36 36),Z4188,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1083,(R (R Z5195 u84 84) u86 86),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6020,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),Z7179,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4548 u96 96),Z406,Z406⟩,⟨Z1383,(R Z5350 u86 86),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6254,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7457,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z609 108),Z4901,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6588,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z5051,Z875,Z875⟩,⟨(R u40 Z2040 40),Z5826,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2991 u42 42),Z6852,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4270 u86 86) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5238 u38 38) u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2304,Z6131,Z2304,Z2304⟩,⟨(R u94 Z3210 94),(R Z7225 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z459,(R Z4617 u38 38),Z459,Z459⟩,⟨(R u28 Z1405 28),(R (R Z5382 u38 38) u86 86),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u113 Z2527 113),Z6300,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7631,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4927 u36 36) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,(R (R Z5717 u38 38) u96 96),Z1785,Z1785⟩,⟨(R Z2698 u84 84),Z6628,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3692⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4068,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z941,(R Z5092 u36 36),Z941,Z941⟩,⟨Z2135,Z5866,Z2135,Z2135⟩,⟨Z3013,Z7040,Z3013,Z3013⟩⟩,⟨⟨(R u70 Z286 70),(R Z4378 u96 96),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1267,(R (R Z5271 u36 36) u84 84),Z1267,Z1267⟩,⟨Z2364,Z6173,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7269,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4710,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 Z1480 94),(R (R Z5533 u38 38) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),Z6416,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7851 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R Z4951 u86 86),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u108 Z1846 108),(R Z5750 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),Z6706,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z984 28),(R Z5153 u36 36),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u106 Z2180 106),Z5964,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3092 u44 44),Z7136,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4472 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,(R Z5291 u84 84),Z1308,Z1308⟩,⟨(R u106 Z2387 106),Z6219,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3272 63),Z7322,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4789 u36 36) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R Z5600 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3561⟩,⟨⟨(R u79 Z749 79),Z4989,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z5774 u36 36),Z1897,Z1897⟩,⟨(R u40 Z2862 40),Z6754,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z791 79),(R Z5025 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1983 40),(R Z5805 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2955 113),Z6789,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z172,(R (R Z4210 u84 84) u96 96),Z172,Z172⟩,⟨Z1129,(R (R Z5204 u84 84) u86 86),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6027,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3165 127),Z7185,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4556 u36 36) u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1390 u92 92),(R (R Z5368 u86 86) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2504 u104 104),Z6264,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3352,(R Z7466 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),Z4908,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5652,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R Z6596 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4008 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,Z5055,Z887,Z887⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5833,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u106 Z2997 106),Z6859,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4306 u86 86),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5245 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R u94 Z3219 94),Z7251,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z483 u42 42),Z4636,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u28 Z1409 28),(R (R Z5389 u38 38) u86 86),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u113 Z2531 113),Z6316,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7757 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R Z4933 u84 84),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R Z1789 u36 36),(R (R Z5722 u38 38) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6664,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4078 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z5124,Z963,Z963⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5870,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3035 63),Z7049,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u70 Z295 70),Z4408,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1286,(R (R Z5275 u36 36) u84 84),Z1286,Z1286⟩,⟨(R (R Z2374 u38 38) u42 42),Z6193,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),Z7280,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4718,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1490,(R Z5547 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6440,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R Z4970 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z1853 108),(R (R Z5755 u36 36) u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2826 63),(R Z6712 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5161 u38 38),Z1023,Z1023⟩,⟨Z2203,Z5972,Z2203,Z2203⟩,⟨Z3108,Z7148,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4516 u36 36) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1323,(R Z5308 u84 84),Z1323,Z1323⟩,⟨(R u106 Z2391 106),Z6224,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3292 127),Z7361,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z567,(R (R Z4850 u38 38) u96 96),Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6560,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),(R Z5004 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1905,(R Z5779 u36 36),Z1905,Z1905⟩,⟨(R u88 Z2892 88),Z6760,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5030,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R Z5811 u38 38),Z2019,Z2019⟩,⟨Z2965,Z6808,Z2965,Z2965⟩⟩,⟨⟨Z189,(R (R Z4218 u38 38) u84 84),Z189,Z189⟩,⟨(R u88 Z1156 88),(R (R Z5212 u36 36) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2287 108),Z6104,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3182,Z7193,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4578 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1397 28),(R (R Z5372 u86 86) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u49 Z2515 49),Z6282,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z7486 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z645 79),Z4917,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1750,(R Z5679 u38 38),Z1750,Z1750⟩,⟨Z2684,Z6608,Z2684,Z2684⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4036,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5062 u84 84) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2095,Z5853,Z2095,Z2095⟩,⟨Z3004,(R Z6872 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z232 65),Z4338,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1256,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1256,Z1256⟩,⟨Z2343,(R Z6162 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z7256,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z488,Z4678,Z488,Z488⟩,⟨(R u28 Z1413 28),Z5418,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2536 113),Z6336,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z7792 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z4939 u86 86),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1808,(R Z5729 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6672,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4088 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5139 u38 38) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2171 106),Z5918,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4430 u36 36),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R u28 Z1291 28),(R (R Z5280 u38 38) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2378,Z6198,Z2378,Z2378⟩,⟨(R u127 Z3263 127),Z7289,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4734 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1533 94),(R Z5553 u38 38),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2570 113),Z6448,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3533⟩,⟨⟨(R u15 Z741 15),Z4978,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1860,(R (R Z5759 u36 36) u38 38),Z1860,Z1860⟩,⟨(R u127 Z2841 127),Z6740,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,Z5167,Z1037,Z1037⟩,⟨(R u108 Z2217 108),Z5992,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3119 u92 92),Z7162,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z349,(R Z4532 u96 96),Z349,Z349⟩,⟨(R u94 Z1333 94),(R Z5314 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2401,(R Z6228 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3298 127),Z7413,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u28 Z577 28),(R Z4863 u36 36),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5613 u36 36),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),(R Z5010 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,(R Z5783 u36 36),Z1919,Z1919⟩,⟨(R u49 Z2914 49),Z6764,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5047,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5815 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2986 u42 42),Z6842,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4246 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5233 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨Z3194,(R Z7200 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R Z4606 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1401 28),(R (R Z5378 u36 36) u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u49 Z2520 49),Z6290,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3413,Z7604,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4921 u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),(R (R Z5711 u36 36) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2694,Z6620,Z2694,Z2694⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u86 86),(R Z5071 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2108 u42 42),Z5858,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),Z6880,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u70 Z275 70),Z4358,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1261,(R (R Z5266 u84 84) u96 96),Z1261,Z1261⟩,⟨Z2348,Z6167,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7262,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,Z4696,Z496,Z496⟩,⟨(R Z1470 u30 30),Z5509,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,Z6347,Z2541,Z2541⟩,⟨Z3488,(R Z7815 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u70 Z708 70),(R Z4947 u86 86),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1813,(R Z5746 u96 96),Z1813,Z1813⟩,⟨(R Z2750 u118 118),(R Z6696 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z974,(R Z5147 u96 96),Z974,Z974⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5958,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4456,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R (R Z5284 u38 38) u84 84),Z1298,Z1298⟩,⟨Z2382,Z6210,Z2382,Z2382⟩,⟨(R u63 Z3268 63),Z7298,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4773 u84 84) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5577,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2577 113),Z6540,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),Z4983,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R Z5764 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4174,Z141,Z141⟩,⟨Z1064,Z5190,Z1064,Z1064⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4540 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u28 Z1343 28),(R (R Z5341 u86 86) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6234,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,Z7450,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z600 108),(R Z4867 u36 36),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u15 Z764 15),(R Z5015 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u70 Z1957 70),(R Z5787 u36 36),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2929 49),Z6776,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5021 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1978 40),(R Z5795 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),Z6784,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4190 u84 84) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨(R u108 Z2277 108),(R Z6022 u118 118),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3162 127),Z7180,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4550 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,(R Z5351 u86 86),Z1387,Z1387⟩,⟨Z2454,Z6255,Z2454,Z2454⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩,⟨⟨(R Z612 u92 92),Z4903,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z6592,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z5052,Z876,Z876⟩,⟨(R u40 Z2050 40),Z5828,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2992,(R Z6854 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4272 u86 86) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5239 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2318,Z6132,Z2318,Z2318⟩,⟨(R u94 Z3213 94),Z7226,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z460,(R Z4620 u38 38),Z460,Z460⟩,⟨(R u28 Z1406 28),(R (R Z5385 u38 38) u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7632 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z669,(R (R Z4928 u38 38) u84 84),Z669,Z669⟩,⟨(R Z1786 u36 36),(R (R Z5719 u38 38) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2699 u84 84),Z6659,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5110,Z943,Z943⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5867,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3018,Z7043,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z288 70),(R Z4380 u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1282,(R (R Z5272 u36 36) u84 84),Z1282,Z1282⟩,⟨(R (R Z2369 u38 38) u42 42),Z6176,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),(R Z7270 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4712,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u94 Z1481 94),(R Z5540 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2546 49),Z6420,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7852 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),Z4966,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,(R Z5751 u96 96),Z1847,Z1847⟩,⟨Z2806,Z6707,Z2806,Z2806⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z985 28),(R Z5156 u36 36),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u106 Z2182 106),Z5966,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,Z7141,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z334 79),Z4506,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1319 94),(R Z5304 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2388,Z6220,Z2388,Z2388⟩,⟨(R u63 Z3273 63),Z7331,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4816 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u79 Z750 79),Z4990,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R Z5775 u36 36),Z1899,Z1899⟩,⟨(R u40 Z2871 40),Z6755,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z5026 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1984 40),(R Z5807 u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2956 113),Z6790,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z178,(R (R Z4213 u36 36) u84 84),Z178,Z178⟩,⟨Z1141,(R (R Z5205 u84 84) u86 86),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6028,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7186 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4557 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),(R (R Z5369 u86 86) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2509 49),Z6270,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z7475,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z622 15),(R Z4910 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5654 u38 38) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2678,Z6599,Z2678,Z2678⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,Z5056,Z888,Z888⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5834,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u106 Z3001 106),(R Z6861 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4326 u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5246 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2338,Z6155,Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z7253,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z484 u42 42),Z4637,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u28 Z1410 28),(R Z5393 u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u113 Z2532 113),Z6318,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7766 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z693 u6 6),(R Z4934 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1796,(R (R Z5723 u38 38) u96 96),Z1796,Z1796⟩,⟨(R u49 Z2713 49),(R Z6667 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4080 u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z964 u84 84),Z5125,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2168 106),Z5871,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3037 63),(R Z7051 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4422,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1287,(R (R Z5276 u36 36) u84 84),Z1287,Z1287⟩,⟨(R u106 Z2375 106),Z6194,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3259 127),(R Z7281 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z506,Z4720,Z506,Z506⟩,⟨Z1491,(R Z5548 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z6442 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R u15 Z732 15),Z4974,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1854,(R (R Z5756 u36 36) u38 38),Z1854,Z1854⟩,⟨(R u127 Z2834 127),Z6731,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4146 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z5162 u38 38),Z1025,Z1025⟩,⟨Z2204,Z5980,Z2204,Z2204⟩,⟨(R u108 Z3109 108),Z7151,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4520 u38 38) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1324,(R Z5310 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2392 106),(R Z6225 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3293 127),(R Z7368 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4857 u96 96),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6562 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),(R Z5007 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z5780 u36 36),Z1911,Z1911⟩,⟨(R u88 Z2903 88),Z6761,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5034,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5812 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,(R Z6816 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z190 u84 84),(R Z4222 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R Z5222 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2288 108),Z6106,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3183,Z7194,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R Z4584 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1398 28),(R (R (R Z5373 u36 36) u38 38) u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u49 Z2516 49),Z6284,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3366,(R Z7595 u118 118),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z646 79),Z4918,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1752 106),Z5702,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2685,Z6615,Z2685,Z2685⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4038,Z35,Z35⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5063 u36 36) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2104 u42 42),Z5854,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),Z6873,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1257,(R (R Z5260 u84 84) u96 96),Z1257,Z1257⟩,⟨Z2344,(R Z6163 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7257,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4680,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u28 Z1414 28),(R (R Z5464 u36 36) u38 38),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2537 113),Z6339,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7794 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R (R Z4941 u86 86) u96 96),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1809,(R Z5730 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6691,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z5144 u96 96),Z969,Z969⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5922,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3051 127),Z7078,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4438,Z300,Z300⟩,⟨(R u28 Z1292 28),(R (R Z5281 u38 38) u84 84),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2379 106),Z6200,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3265 63),(R Z7290 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4740 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1536 94),(R Z5555 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2571 113),Z6535,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R Z4980 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1864 108),(R (R Z5760 u36 36) u38 38),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,Z5179,Z1046,Z1046⟩,⟨(R u108 Z2223 108),Z5995,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z7168 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4534 u96 96),Z353,Z353⟩,⟨Z1334,(R Z5327 u86 86),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6230,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u96 96),Z7422,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4864 u36 36),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5615 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6567,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z761 15),(R Z5011 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R Z5784 u36 36),Z1920,Z1920⟩,⟨(R u49 Z2920 49),Z6769,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5048,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z5816 u38 38),Z2029,Z2029⟩,⟨(R Z2988 u42 42),(R Z6846 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z194,(R Z4250 u84 84),Z194,Z194⟩,⟨Z1171,(R Z5235 u84 84),Z1171,Z1171⟩,⟨Z2301,Z6118,Z2301,Z2301⟩,⟨(R Z3200 u30 30),Z7217,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4608 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1402 28),(R (R Z5379 u36 36) u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2524 49),Z6291,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7611,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z4923 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,(R (R Z5713 u36 36) u96 96),Z1761,Z1761⟩,⟨(R Z2695 u84 84),(R Z6623 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨(R u106 Z2110 106),Z5859,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3009,(R Z6881 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z277 70),Z4366,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1262,(R (R Z5267 u84 84) u96 96),Z1262,Z1262⟩,⟨Z2351,Z6168,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7263 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z497,Z4698,Z497,Z497⟩,⟨(R Z1471 u30 30),(R Z5510 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7838 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R Z4948 u86 86),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨Z1814,(R Z5747 u96 96),Z1814,Z1814⟩,⟨Z2768,Z6700,Z2768,Z2768⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z978 28),(R (R Z5148 u36 36) u38 38),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5960,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,(R Z7105 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4466,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1302 28),(R Z5287 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2384,Z6211,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7299,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4774 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u94 Z1549 94) u96 96),Z5595,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R Z2593 u118 118),Z6546,(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3555⟩,⟨⟨(R u79 Z746 79),Z4986,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R Z5765 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),Z6748,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩,⟨⟨⟨Z158,Z4176,Z158,Z158⟩,⟨(R Z1070 u86 86),Z5191,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6008,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7172 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4542 u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u28 Z1345 28),(R (R Z5342 u36 36) u86 86),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6236,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z7451 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z602,(R Z4874 u38 38),Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5643,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6579,Z2645,Z2645⟩,Z3635⟩,⟨⟨(R u15 Z765 15),(R Z5017 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u70 Z1959 70),(R Z5791 u38 38),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2932 49),(R Z6777 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z5023 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1980 40),(R Z5802 u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2952 113),Z6785,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4202 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6023 u118 118),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3163 127),Z7182,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4552 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u92 92),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u40 Z2468 40),Z6256,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3327,(R Z7459 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z618,(R Z4904 u84 84),Z618,Z618⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5649,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2671 u36 36),(R Z6593 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,Z5053,Z877,Z877⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5829,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z2994 106),Z6855,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4294 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5243 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨Z3215,Z7248,Z3215,Z3215⟩⟩,⟨⟨(R Z481 u42 42),Z4630,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u28 Z1407 28),(R (R Z5386 u38 38) u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2529 113),Z6311,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R Z7739 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z671,(R Z4929 u84 84),Z671,Z671⟩,⟨(R Z1787 u36 36),(R (R Z5720 u38 38) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z5111,Z960,Z960⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5868,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3024 63),Z7044,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 Z291 70),Z4402,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1283,(R (R Z5273 u36 36) u84 84),Z1283,Z1283⟩,⟨(R (R Z2370 u38 38) u42 42),Z6182,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),Z7271,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4714,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1482 94),(R (R Z5542 u36 36) u38 38),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),(R Z4968 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R Z5752 u96 96),Z1848,Z1848⟩,⟨(R u63 Z2814 63),Z6708,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z5157 u38 38),Z986,Z986⟩,⟨(R u106 Z2187 106),Z5968,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3100 108),(R Z7143 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4508,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1320 94),(R Z5305 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2389,Z6222,Z2389,Z2389⟩,⟨(R u63 Z3274 63),Z7356,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,(R Z4828 u36 36),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z6558,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3594⟩,⟨⟨(R u79 Z751 79),(R (R Z5002 u36 36) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z5776 u36 36),Z1900,Z1900⟩,⟨(R u40 Z2873 40),Z6756,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),(R Z5027 u38 38),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2015,(R Z5808 u38 38),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6791 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z185,(R (R Z4214 u36 36) u84 84),Z185,Z185⟩,⟨(R Z1153 u24 24),(R (R Z5206 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6102,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3175,Z7187,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4558 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1395 28),(R (R Z5370 u86 86) u96 96),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z7483,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z632 15),(R Z4912 u38 38),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5663 u36 36) u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2679,Z6600,Z2679,Z2679⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,(R (R Z5057 u84 84) u86 86),Z889,Z889⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5835,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3002,Z6862,Z3002,Z3002⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4328 u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1235,(R (R Z5248 u36 36) u84 84),Z1235,Z1235⟩,⟨Z2341,Z6156,Z2341,Z2341⟩,⟨(R u63 Z3235 63),Z7254,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4638,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u28 Z1411 28),(R Z5396 u86 86),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2533 113),Z6320,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7768 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z694 u30 30),(R Z4935 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1797,(R (R Z5724 u38 38) u96 96),Z1797,Z1797⟩,⟨(R u49 Z2719 49),(R Z6668 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4084 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z965 u84 84),Z5126,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2169 106),Z5887,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3045 127),Z7052,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4426 u96 96),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1288,(R (R Z5277 u38 38) u84 84),Z1288,Z1288⟩,⟨Z2376,Z6195,Z2376,Z2376⟩,⟨(R u127 Z3260 127),Z7287,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4728,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R Z5549 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z6444 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3528⟩,⟨⟨(R u15 Z734 15),Z4975,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 Z1858 108),(R (R Z5757 u36 36) u38 38),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2837 127),Z6732,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4148 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R Z5163 u38 38),Z1026,Z1026⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z7159,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4522 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1331 94),(R Z5311 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u106 Z2393 106),(R Z6226 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3295 127),(R Z7375 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4859 u36 36) u38 38),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5608 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6563 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩,⟨⟨(R u79 Z755 79),(R Z5008 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z5781 u36 36),Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6762 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5035,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5813 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2976,Z6817,Z2976,Z2976⟩⟩,⟨⟨(R Z191 u84 84),(R Z4238 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5224 u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2293 108),Z6108,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3189,Z7198,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z446 65),(R Z4590 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1399 28),(R (R Z5374 u36 36) u86 86),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2517 49),(R Z6286 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,Z7596,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z4919,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1753 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2687,Z6616,Z2687,Z2687⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5064 u38 38) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3006,Z6878,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),Z4354,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5264 u84 84) u96 96),Z1259,Z1259⟩,⟨Z2345,(R Z6164 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7259,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4692,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1447,(R Z5477 u38 38),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6340,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4942 u36 36) u86 86),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1810,(R Z5738 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2744 113),Z6692,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,⟨(R u28 Z972 28),(R Z5145 u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5942,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3057 127),Z7081,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4450,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,(R (R Z5282 u38 38) u84 84),Z1296,Z1296⟩,⟨(R u106 Z2380 106),Z6203,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3266 63),(R Z7292 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4749,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1545 94),(R Z5556 u38 38),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2575 113),Z6536,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3538⟩,⟨⟨(R u79 Z743 79),(R Z4981 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1867 u104 104),(R Z5762 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2847 127),Z6745,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1049,Z5185,Z1049,Z1049⟩,⟨(R u108 Z2224 108),Z5996,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),Z7169,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4536 u96 96),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1338 u92 92),(R (R Z5330 u36 36) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6231,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7444,Z3317,Z3317⟩⟩,⟨⟨Z593,(R Z4865 u36 36),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5621 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z762 15),(R (R Z5012 u36 36) u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,(R Z5785 u36 36),Z1922,Z1922⟩,⟨(R u49 Z2921 49),Z6773,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5049,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2038 40),Z5823,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2989 u42 42),Z6847,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4254 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R (R Z5236 u84 84) u96 96),Z1181,Z1181⟩,⟨Z2302,Z6120,Z2302,Z2302⟩,⟨(R Z3201 u30 30),Z7218,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4610 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1403 28),(R (R Z5380 u36 36) u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7622,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R Z4924 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R (R Z5714 u36 36) u96 96),Z1765,Z1765⟩,⟨(R Z2696 u84 84),(R Z6624 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R (R Z5077 u86 86) u96 96),Z922,Z922⟩,⟨(R u106 Z2115 106),Z5863,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3010 106),(R Z6883 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u70 Z282 70),Z4368,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1264,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1264,Z1264⟩,⟨Z2352,Z6170,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7264,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4704,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u94 Z1478 94),Z5519,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R Z7840 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u70 Z712 70),(R Z4949 u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1815,(R Z5748 u96 96),Z1815,Z1815⟩,⟨(R Z2774 u38 38),(R Z6703 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4122 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z979 28),(R Z5149 u36 36),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5962,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,Z7106,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1303 28),(R Z5288 u84 84),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u106 Z2385 106),Z6212,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3270 63),Z7304,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4775 u38 38) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5598 u36 36) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,Z3559⟩,⟨⟨(R u79 Z747 79),Z4987,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z5766 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z6749,Z2855,Z2855⟩,Z3793⟩⟩,⟨⟨⟨Z162,Z4178,Z162,Z162⟩,⟨(R Z1072 u86 86),Z5192,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6016,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3152 127),Z7173,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4544 u96 96),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1381,(R Z5347 u86 86),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,Z7452,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z604 108),Z4881,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5644,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u15 Z766 15),(R Z5018 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u70 Z1968 70),(R Z5792 u38 38),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2940 113),Z6778,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z5024 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1981 40),(R Z5803 u38 38),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2953 113),Z6787,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4206 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6024 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3164 127),Z7184,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4554 u36 36) u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1389 u92 92),(R (R Z5365 u86 86) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2477 u44 44),Z6260,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3351,Z7465,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z619 15),(R Z4905 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5650,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2672 u36 36),(R Z6595 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4006 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z886,Z5054,Z886,Z886⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5830,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2995,Z6857,Z2995,Z2995⟩⟩,⟨⟨(R Z218 u6 6),(R Z4298 u86 86),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5244 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2326,Z6140,Z2326,Z2326⟩,⟨(R u94 Z3216 94),Z7249,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z482 u42 42),Z4634,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u28 Z1408 28),(R (R Z5387 u38 38) u86 86),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 Z2530 113),Z6314,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R Z7746 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z678,(R Z4932 u84 84),Z678,Z678⟩,⟨(R Z1788 u36 36),(R (R Z5721 u38 38) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6663,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R Z5116 u96 96),Z961,Z961⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5869,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3025 63),Z7045,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4406,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1285,(R (R Z5274 u36 36) u84 84),Z1285,Z1285⟩,⟨(R Z2372 u38 38),Z6184,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3257 127),Z7279,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4716,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1483 94),(R Z5543 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2548 49),Z6436,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3500⟩,⟨⟨(R u15 Z729 15),(R Z4969 u36 36),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u108 Z1852 108),(R (R Z5753 u36 36) u38 38),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2815 63),(R Z6711 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z990 28),(R Z5160 u38 38),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u108 Z3105 108),Z7144,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4512,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1321 94),(R Z5307 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2390,Z6223,Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R Z7360 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,(R (R Z4849 u36 36) u96 96),Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u79 Z752 79),(R (R Z5003 u38 38) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,(R Z5777 u36 36),Z1901,Z1901⟩,⟨(R Z2881 u24 24),Z6758,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5028 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z5810 u38 38),Z2016,Z2016⟩,⟨Z2961,Z6792,Z2961,Z2961⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4216 u36 36) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z5207 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6103,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3177,Z7192,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R Z4574 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1396 28),(R (R Z5371 u86 86) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z7484 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z634 15),Z4916,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1749 106),(R Z5676 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,Z6607,Z2681,Z2681⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R Z5060 u84 84),Z910,Z910⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u106 Z3003 106),Z6870,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4334 u38 38),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1236,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1236,Z1236⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z7255 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z486,Z4648,Z486,Z486⟩,⟨(R u28 Z1412 28),(R Z5403 u86 86),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2534 113),Z6328,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7774 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R Z4936 u84 84),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1798,(R Z5726 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2738 113),Z6671,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5138 u36 36) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2170 106),Z5915,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3049 127),(R Z7066 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4428 u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R u28 Z1290 28),(R (R Z5279 u38 38) u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2377,Z6196,Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z7288 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4732,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1532 94),(R Z5551 u38 38),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2569 113),Z6446,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3531⟩,⟨⟨(R u15 Z739 15),Z4977,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 Z1859 108),(R (R Z5758 u36 36) u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2840 127),Z6739,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4152 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R Z5164 u38 38),Z1027,Z1027⟩,⟨(R Z2214 u44 44),Z5991,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),(R Z7161 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4524 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1332 94),(R Z5312 u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2398,(R Z6227 u118 118),Z2398,Z2398⟩,⟨(R u127 Z3296 127),(R Z7395 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z576,(R Z4860 u36 36),Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5609 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6564 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u79 Z757 79),(R Z5009 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z5782 u36 36),Z1918,Z1918⟩,⟨Z2912,Z6763,Z2912,Z2912⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5042,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5814 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R Z192 u84 84),(R Z4242 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5225 u36 36) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨Z3191,Z7199,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),(R Z4604 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1400 28),(R (R Z5377 u36 36) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2518 49),(R Z6288 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7603 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z648 79),Z4920,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1755 106),(R (R Z5709 u36 36) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2690,Z6619,Z2690,Z2690⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z914 u84 84),(R Z5070 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2107 u42 42),Z5857,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3007 106),(R Z6879 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4356,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R (R Z5265 u84 84) u96 96),Z1260,Z1260⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7261,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4694,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R Z6343 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7813 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R Z4944 u86 86),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨Z1812,(R Z5744 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6695 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z973,(R Z5146 u96 96),Z973,Z973⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5950,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),Z7097,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4454,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,(R (R Z5283 u38 38) u84 84),Z1297,Z1297⟩,⟨(R u106 Z2381 106),Z6204,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3267 63),Z7297,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4750,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5562,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2576 113),Z6539,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R Z4982 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5763 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6746 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3771⟩⟩,⟨⟨⟨Z139,Z4172,Z139,Z139⟩,⟨Z1063,Z5188,Z1063,Z1063⟩,⟨(R u108 Z2225 108),Z5999,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),(R Z7170 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4538 u96 96),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1341,(R Z5340 u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6232,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z7445,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z595 108),(R Z4866 u36 36),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5623 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z763 15),(R Z5013 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z5786 u36 36),Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z6775,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5050,Z864,Z864⟩,⟨(R u40 Z2039 40),Z5824,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2990 u42 42),Z6850,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4262 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1218 88),(R (R Z5237 u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2303,Z6130,Z2303,Z2303⟩,⟨Z3209,Z7219,Z3209,Z3209⟩⟩,⟨⟨Z455,(R Z4616 u38 38),Z455,Z455⟩,⟨(R u28 Z1404 28),(R (R Z5381 u36 36) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2526 113),Z6298,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7629,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4926 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,(R (R Z5715 u36 36) u96 96),Z1782,Z1782⟩,⟨(R Z2697 u84 84),Z6627,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5078 u36 36) u86 86),Z940,Z940⟩,⟨(R u106 Z2116 106),Z5864,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3011 106),Z7037,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u70 Z284 70),Z4370,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1265,(R (R Z5269 u36 36) u84 84),Z1265,Z1265⟩,⟨Z2358,Z6172,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7268,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z499,Z4708,Z499,Z499⟩,⟨(R u94 Z1479 94),(R (R Z5532 u36 36) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z6412,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7849 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R Z4950 u86 86),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1817,(R Z5749 u96 96),Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R Z6704 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4126 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,(R Z5152 u36 36),Z980,Z980⟩,⟨(R u106 Z2179 106),Z5963,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u28 Z3086 28),(R Z7135 u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4470 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1304 28),(R Z5290 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u106 Z2386 106),Z6218,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3271 63),(R Z7305 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4782 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R Z5599 u38 38) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2596 49),Z6548,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),Z4988,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z5767 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z6751,Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4184,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1074 u86 86),(R (R Z5194 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6019,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),Z7178,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4546 u96 96),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1382,(R Z5348 u86 86),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z7453,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z606 108),Z4899,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6587,Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u15 Z768 15),(R Z5019 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5793 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z6780,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26948 ok26948)
