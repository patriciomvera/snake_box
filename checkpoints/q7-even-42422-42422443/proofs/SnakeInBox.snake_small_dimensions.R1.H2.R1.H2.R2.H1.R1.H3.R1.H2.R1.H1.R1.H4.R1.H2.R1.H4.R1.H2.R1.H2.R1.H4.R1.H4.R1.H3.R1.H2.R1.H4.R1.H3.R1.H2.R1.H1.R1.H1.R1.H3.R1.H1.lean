import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 8191210140627507527822) (lf 1116978477548142616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 9298167939321234718810) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9002758795676143108132) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209028) (lf 3260743) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550791339) (lf 95667980976156) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 990893079467360312) (lf 14698602707) (lf 14698602707)) (node (lf 2105585) (lf 115459861659686) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 3441009) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 16912449576) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 8560036922513145774088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122649) (lf 115461069619256) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054144109948558278664) (lf 14630469699) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136351858475188) (lf 113262180548666) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 8117396131735627300876) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 1044946171204403274) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 12080021528) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 14966390792) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 8707691955289546227748) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 15906152589) (lf 123155772080156) (lf 15906152589) (lf 15906152589)) (node (lf 1761367) (lf 1564760) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 108863060230186) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 1135030259721961512) (lf 134702322573477) (lf 134702322573477)) (node (lf 139103322218715) (lf 828737104132898824) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 14093533244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 963849490866044944) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 119860592590926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547813) (lf 990868890010189836) (lf 16443547813) (lf 16443547813)) (lf 2056415))) (node (node (node (lf 11074117765) (lf 3424553) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 16643981336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1062930883168428052) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 909817290588504100) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3391835) (lf 10537246859) (lf 10537246859)) (node (lf 1974447) (lf 8043744272225569259548) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 1062964968028889170) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 97862440943666) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836929063844724740) (lf 548888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 9150512897748741242926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 127552476479496) (lf 1827031) (lf 1827031)) (node (lf 16980599019) (lf 1098999263142838332) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 7896017190651223769104) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 136355548954736) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 801722101559345172) (lf 16577781959) (lf 16577781959)) (lf 17249050865))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1117010363385823256) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101141137) (lf 12819185706) (lf 15101141137) (lf 15101141137)) (node (lf 13577380161132323242088) (lf 101166210285606) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3195235) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 900818886352863272) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 6125057697579801018376) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 1044932977064869938) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 837768491234181172) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 8855401024664405458996) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 6789068428839538032652) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 127557442535506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 7896134284241535614992) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 9298239987019668127816) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751456828358694338600) (lf 120956211920916) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3326229) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 102258474024984) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 8560054952304818077732) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3162443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772115115) (lf 7600869292068403839004) (lf 15772115115) (lf 15772115115)) (node (lf 14698569875) (lf 778300) (lf 14698569875) (lf 14698569875)) (node (lf 7852679251) (lf 129753513033766) (lf 7852679251) (lf 7852679251))) (node (node (lf 1319057) (lf 3539313) (lf 1319057) (lf 1319057)) (node (lf 64325524332597) (lf 1008916274136809512) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321755) (lf 765686707470549000) (lf 6510321755) (lf 6510321755)) (node (lf 66527500640313) (lf 129754720993336) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 16107462768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 136351925076026) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 76971720015884) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 1098999263142838360) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1080962874132037656) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1099000913752653832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 90165859549220) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 3277139) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 7600959364060951412764) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151174) (lf 14967079004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867061) (lf 127554758180906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 102266258800686) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766813) (lf 9002839845076273135624) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 15838576700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 8560280119092047478796) (lf 7986815079) (lf 7986815079)) (lf 2023615))) (node (node (node (lf 2617319431) (lf 3260715) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 981894675969933336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 122606552842276) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 1062939679261392932) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3178845) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 1098976173398392882) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 900809546141335580) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 109963242962996) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600517664) (lf 8560199052099731406856) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846315707) (lf 13288276038) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 9297969740255699828752) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 8043708267617806041160) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 828743699323617300) (lf 1908841) (lf 1908841)) (lf 17248952545))) (node (node (node (lf 22541666164743) (lf 3440955) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 1080987063388209176) (lf 57727112241161) (lf 57727112241161)) (node (lf 123159128375440) (lf 122607492366386) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200706664) (lf 8707691956389057855526) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187857) (lf 3342691) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 1080962874132037672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 90169080578056) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 9003056040948131495986) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 12215148598) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 9298167918430513791028) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 738667308729532428) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 15570108504) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 8265123208911926280208) (lf 1319063) (lf 1319063)) (node (lf 127007083520135) (lf 8265123242996786741326) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404873) (lf 1062930883168370708) (lf 132506789404873) (lf 132506789404873)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 117653515862040) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325832) (lf 1004379691844468744) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726059) (lf 801730899531415588) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3342667) (lf 1812045835) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 8855247889082935050268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832787605) (lf 13288333382) (lf 14832787605) (lf 14832787605)) (node (lf 16577896691) (lf 1062940778773020710) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 1008919572671741992) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 9002776794681489833992) (lf 6241869853) (lf 6241869853)) (node (lf 113643491687329514818043960) (lf 1098979471933505592) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 16912769148) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 113263120072776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 108861046964236) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 9003056064037875679324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 1008908577555300376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315628107) (lf 14966423564) (lf 7315628107) (lf 7315628107)) (node (lf 16980484331) (lf 108862657576996) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 8855337961075482624028) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 15571083368) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724918087124272316468) (lf 1044928579018358826) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 119858445107246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353181) (lf 990866690986704904) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 1062960569982206012) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 927820693310341136) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900734477227950108) (lf 138552827412566) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986798663) (lf 738671706776043540) (lf 7986798663) (lf 7986798663)) (lf 2105473))) (node (node (node (lf 10134560903) (lf 3506479) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 1135017065582231576) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 1044925280483532836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 8707908128071660404772) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3375457) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 9298239962830412316700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287234073) (lf 76974940848136) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664461493) (lf 11946098738) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147990677) (lf 548904) (lf 12147990677) (lf 12147990677)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821469) (lf 1044909887320686600) (lf 17248821469) (lf 17248821469)) (node (lf 9298289549712696230074) (lf 134153707094086) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 113259361976336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 8265105225299742343240) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 9932603412) (lf 62129454227497) (lf 62129454227497)) (lf 3195139))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 783712100156768284) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 14966734898) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 909818389160493094) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3309929) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 1008908577555300392) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 8707601867903835865096) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 945857082320977976) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 13423108168) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279119913) (lf 123157516910646) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876131) (lf 91268860657676) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 129757136912476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 9298167898639304491024) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 9150566962934502342742) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 6789149506826970382372) (lf 136904835899593) (lf 136904835899593)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 138546786926616) (lf 1335331) (lf 1335331)) (node (lf 6107521035) (lf 122604673794056) (lf 6107521035) (lf 6107521035)) (node (lf 16846250155) (lf 101166076067876) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3359055) (lf 2885902347) (lf 2885902347)) (node (lf 11476967565) (lf 109961632350236) (lf 11476967565) (lf 11476967565)) (node (lf 14765670548) (lf 14966931530) (lf 14765670548) (lf 14765670548)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 3449251) (lf 5570453523) (lf 5570453523)) (node (lf 101716973740197) (lf 1008926169741606952) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057693) (lf 8707664918298619166728) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554745) (lf 8707908139066776682552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 1008926174237950042) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 131954818023496) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443580645) (lf 120955675049996) (lf 16443580645) (lf 16443580645)) (lf 2105567))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 14362001432) (lf 15369412773) (lf 15369412773)) (node (lf 182526178721866) (lf 122605479100436) (lf 182526178721866) (lf 182526178721866)) (node (lf 1135039063399416036) (lf 120957285662756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946296333) (lf 3277145) (lf 1946296333) (lf 1946296333)) (node (lf 16040452239) (lf 8043708243428550230044) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 16376127604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114419) (lf 101167015591986) (lf 16712114419) (lf 16712114419))) (node (node (lf 29139004497941) (lf 10939924496) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 111059801817096) (lf 778327) (lf 778327)) (node (lf 8255332411) (lf 129749620555836) (lf 8255332411) (lf 8255332411))) (node (node (lf 85835946946058649289785356) (lf 1134986279256391696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 138553095848026) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 747678906030800916) (lf 15638257863) (lf 15638257863)) (lf 8658034801))) (node (node (node (lf 13355835527) (lf 3277107) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583015338118) (lf 1117005965339246616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079631) (lf 11140849702) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 8560054953404329705510) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3490145) (lf 9731956871) (lf 9731956871)) (node (lf 133602945179827) (lf 1008901980485435432) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691792317210438467608) (lf 6051198663690790535176) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 119857706909736) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 7896107282434980642868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 8707854069482969071624) (lf 843877) (lf 843877)) (node (lf 68727329366109) (lf 127556905664586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489035404) (lf 131951059927056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 8855419050058031251528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 108861583835156) (lf 66527500509225) (lf 66527500509225)) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 981870486713860124) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668972421186) (lf 12819300408) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952557) (lf 1044926379994873894) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 3260781) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 14630469672) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855771) (lf 747672308961034248) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577650871) (lf 1062950674377441336) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 14362632278) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614297269) (lf 7896107283534492270646) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 97865930522636) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975708) (lf 134156257230956) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 10469212184) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9298167937122211463254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 747687704002871332) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457297))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 1134992876326060056) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 9298239996915272777818) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 765702100633337892) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 9297942725255005323292) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 1044940129259290680) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 11140792358) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3457393) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412501) (lf 927851479636181032) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 8707610875103090622472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077785) (lf 12348751928) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 14631329882) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16644513974) (lf 119859250413626) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819)) (node (lf 1056887) (lf 1098989367538155594) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 900818886352863256) (lf 1351843) (lf 1351843)) (node (lf 129206509461643) (lf 122604674023432) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194667) (lf 9002839860469435924516) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 129753781928076) (lf 131951865233436) (lf 129753781928076) (lf 129753781928076)) (node (lf 48934106587207) (lf 778328) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 111062083518506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 1135043453861691432) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890977949) (lf 8117396129536604045320) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956185273) (lf 720956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 1008885487810838544) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 123159127523406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611172) (lf 1044912086343942156) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 2056383))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 25841275035655) (lf 16912449560) (lf 25841275035655) (lf 25841275035655)) (node (lf 12322920488879339945998) (lf 1099000914557960212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 945846087607533604) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174669969) (lf 8265105201110486532124) (lf 16174669969) (lf 16174669969)) (node (lf 53332287348809) (lf 1098993770618060882) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 990889780730888242) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 1597464) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 129751499767816) (lf 1827023) (lf 1827023)) (node (lf 16980599003) (lf 1062977062656868412) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 8043591143241168617488) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 138554572243056) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 97866467393556) (lf 16577781927) (lf 16577781927)) (lf 17249050849))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 1008926169741606936) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174882961) (lf 11409285162) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171752) (lf 828753596807315494) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706439) (lf 3228003) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 927840484519739432) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 6272631650169745866760) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986896951) (lf 1098976173398622258) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 12080021539) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 8265123228703135580212) (lf 31339772813353) (lf 31339772813353)) (node (lf 942187) (lf 81373255860236) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 8265069165716397735952) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 8043744299713359953998) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487591464) (lf 127553281785876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227913)))) (node (node (node (node (lf 286739) (lf 3375385) (lf 286739) (lf 286739)) (node (lf 2214797329) (lf 327704) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 9298276029010826690656) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 6789203550022498926628) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 3195211) (lf 109960827576454) (lf 109960827576454)) (node (lf 15771984011) (lf 7896017197248293535772) (lf 15771984011) (lf 15771984011)) (node (lf 133605092909203) (lf 1826876) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 134151559610406) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3178869) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1080973869248479272) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 93467615510536) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943320) (lf 134152767569976) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 138550948364346) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315726437) (lf 990868890009960460) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 1062977062656868440) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 12214255640) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 828739303625916428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 990882084149493796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3293523) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 7896107269240841109532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103366625961301253300994070) (lf 15570108479) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250681444) (lf 129753781469226) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980386013) (lf 9127297032) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933496) (lf 16375513148) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 85771570872336) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 8707908114877520871436) (lf 7047274567) (lf 7047274567)) (lf 1958111))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 1008916274136809496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197967) (lf 12819136548) (lf 13893197967) (lf 13893197967)) (node (lf 16175194319) (lf 1098968476817227812) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3277149) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 8855446047466539712540) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106505241) (lf 6051162634893771505672) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905641205941) (lf 108863597101106) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925139) (lf 102265520603176) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 113261777895476) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 8707809033486695284744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250203) (lf 120959567364166) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 100065222246416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 8265069196502723313736) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 101165002326036) (lf 66528037642343) (lf 66528037642343)) (lf 1157563659344281824))) (node (node (node (lf 13745036271621) (lf 3506491) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833158153) (lf 1117015860944044056) (lf 31338833158153) (lf 31338833158153)) (node (lf 131955221397648) (lf 11945893938) (lf 131955221397648) (lf 131955221397648)) (node (lf 132507192107241) (lf 9002839861568947552294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 3178857) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 837769590141796392) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 738665111585325064) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 12348522552) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 15838576728) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 8855419019271705673744) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 8855419053356566134862) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 8707854076080038838292) (lf 136904835915977) (lf 136904835915977)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 123151745089560) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8117369123332002562084) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 1400997) (lf 9297969746852769595420) (lf 1400997) (lf 1400997)) (node (lf 16443400341) (lf 14966898758) (lf 16443400341) (lf 16443400341)) (node (lf 16846332147) (lf 8560280133385698639910) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3342709) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299813) (lf 1117005965339246632) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 97865662087176) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445145505848) (lf 8560280143281303289912) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 16913031292) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 117661166649416) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 111060070252556) (lf 7315693605) (lf 7315693605)) (node (lf 2105595) (lf 9003074078436385194076) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 1135009369000722456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241738765) (lf 1004392886789505044) (lf 6241738765) (lf 6241738765)) (node (lf 139104396091621) (lf 111061680865316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3473751) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452267) (lf 9150485866255372320796) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 15839256684) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 1098971775352111146) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520860) (lf 1044909887320457224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 1044950569250865212) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 981863889644093456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423205656064065564) (lf 123159932829786) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 6912794663) (lf 90169885884436) (lf 6912794663) (lf 6912794663)) (lf 8658067577))) (node (node (node (lf 11208302727) (lf 3522863) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 963883575726948376) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101190345) (lf 1099000915631702052) (lf 15101190345) (lf 15101190345)) (node (lf 16040911055) (lf 9003056033251550101540) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3408225) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 810743593928343592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769369) (lf 8559919828922833928200) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549813) (lf 120958225186866) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925125) (lf 1597480) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 131953475846196) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 1062924286098604040) (lf 15101304993) (lf 15101304993)) (node (lf 2072701) (lf 115462277578826) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 117657408552976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 8855401035659521736776) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 81369766526996) (lf 66528037642313) (lf 66528037642313)) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 3277117) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440740) (lf 810733698323644444) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 50033618214931) (lf 105015708975160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 945847186716327974) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 13422362664) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139035) (lf 9002749773083725561864) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880247) (lf 101160975827000) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 13423370312) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 8560036924712169029644) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 134155183489116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 85764591550488) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 9298140915524447191126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 747687702123823140) (lf 136905372803273) (lf 136905372803273)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 11677319192) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 9127321608) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 828752497295687716) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3408207) (lf 5033517067) (lf 5033517067)) (node (lf 1351821) (lf 113260167282716) (lf 1351821) (lf 1351821)) (node (lf 134155184259220) (lf 14094426194) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880243) (lf 11408998442) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 1135026961187029032) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369885) (lf 9002812823478508863496) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456441) (lf 9003074058645175894072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 1117015860944044067) (lf 14698127515) (lf 14698127515)) (node (lf 855786745484361882) (lf 136352864600136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445)) (lf 2105535))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 14630469656) (lf 15369281669) (lf 15369281669)) (node (lf 182526178574348) (lf 12819005460) (lf 182526178574348) (lf 182526178574348)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3293529) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 8265069172313467502620) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 16375513183) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320629) (lf 8117396152626348228658) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83417800140907063963435012) (lf 13087408144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 8265042160611307880494) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 115457848393736) (lf 778319) (lf 778319)) (node (lf 8255266907) (lf 134148203937852) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127537679366701088780) (lf 98965710602256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 131956428636256) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 91269397528596) (lf 15638257831) (lf 15638257831)) (lf 8658034785))) (node (node (node (lf 11208417415) (lf 3309875) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 981902372551442456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190289) (lf 14966636582) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 801731997163995174) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3514795) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 819754091852234792) (lf 102816485367955) (lf 102816485367955)) (node (lf 12691900407449987498008) (lf 666607515668217864) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147507) (lf 9002902918560800620594) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 123156241842216) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 8265042163909842763828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 129755928952906) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 136349106503696) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 8855446071655795523656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 111060607123476) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380318601250) (lf 1008892084880736284) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470404365078690807826) (lf 12348809272) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974509) (lf 1062940778772791334) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 15033172008) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407790235) (lf 91268592222216) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 1098979471933276216) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233353) (lf 14362894422) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416630964) (lf 8265042165009354391606) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 828739301277106188) (lf 1990891) (lf 1990891)) (node (lf 1153060609606910172) (lf 990900775847395398) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564823) (lf 900805692213133336) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 8117315080136474017828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490065))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 95660598951960) (lf 2214830105) (lf 2214830105)) (node (lf 1477237858288345158) (lf 9298276025712291807322) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7315742763) (lf 93469494558756) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174032212100) (lf 3342663) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772016811) (lf 6862999529118679597084) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 1099000916973879352) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 120957419880486) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187981) (lf 3482023) (lf 1187981) (lf 1187981)) (node (lf 33538930286629) (lf 963880277192015912) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 9002758780282980319240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 120958627840056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 15033720928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16644513972) (lf 123157785346106) (lf 16644513972) (lf 16644513972)) (node (lf 1597603) (lf 9002839847275296391180) (lf 1597603) (lf 1597603)) (node (lf 1056879) (lf 1044956066809086040) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 963869282075574296) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 1044909887320743944) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930661) (lf 11006345252) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3162451) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1826904) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 11409227818) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 8560117987306438590472) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284712) (lf 14764703804) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 1116971880478343184) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 131955220676686) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 1062926485121859596) (lf 1892455) (lf 1892455)) (lf 2023663))) (node (node (node (lf 738671712145571973) (lf 3195179) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 30239321546759) (lf 927851479636181016) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920488879339913230) (lf 828752497765449764) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 990882084149723172) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 1974417) (lf 8265123215508996046876) (lf 1974417) (lf 1974417)) (node (lf 66526963769431) (lf 129749620613208) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 1044932977064640562) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069331460) (lf 10940022812) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 102266661453876) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 134149546344456) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 1099005860212703292) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 8264952072126085890064) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 801722103438393364) (lf 15503777959) (lf 15503777959)) (lf 17249018097))) (node (node (node (lf 13745036271623) (lf 3211577) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174537) (lf 1117012562409111576) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079569) (lf 14966669354) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 8117396146029278461990) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 3260771) (lf 13892968591) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 981883680853491752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 6789140484234552836104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 9003001997752602951730) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 12080144436) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 9298140896832749518900) (lf 31339772813337) (lf 31339772813337)) (node (lf 942115) (lf 6125057699778824273932) (lf 942115) (lf 942115)) (node (lf 114852675792889672121417788) (lf 134154512400466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 8265105228598277226574) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 129752305074196) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 109955994943512) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 9298276037806919712880) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 801730897652367396) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 3244363) (lf 109960827576452) (lf 109960827576452)) (node (lf 129205167055019) (lf 8043591149838238384156) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 134155384815676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 891803991590617126) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 3195253) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 1117002666804314152) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 8560054936911655288840) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 990893079266000952) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 16644333688) (lf 3959660571) (lf 3959660571)) (node (lf 33539064422427) (lf 9298122885732774887482) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852597349) (lf 1044912086343712780) (lf 7852597349) (lf 7852597349)) (node (lf 974911) (lf 1099005860212703320) (lf 974911) (lf 974911)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 10773132748219717271556) (lf 1008906378532012056) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1053962173196812426) (lf 12818939916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 1044925280483246116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3342675) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 8043681221830785957916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 15570821224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389300) (lf 134151828045866) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 828761849185206420) (lf 113261375242286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101304989) (lf 891787497708158984) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315186360) (lf 1044943972181000252) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888187405) (lf 810727101253877776) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423171021246464028) (lf 131955757547606) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 7047274535) (lf 6567779561946705330196) (lf 7047274535) (lf 7047274535)) (lf 1958079))) (node (node (node (lf 4765048839) (lf 3326251) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 1080973869248479256) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 11006631972) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 8560280132286187012132) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3342685) (lf 1140973579) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 9150593952646429409308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882073) (lf 6124949611188743929864) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 111062620389426) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339626117) (lf 327715) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 9002956938666584981512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 102264245534736) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 8117396136133673811988) (lf 62129454243913) (lf 62129454243913)) (lf 3162371))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 22541129293829) (lf 22541129293829)) (node (lf 57728185999397) (lf 1135030259721961496) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429406352) (lf 12819251250) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 11140562982) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143082815497) (lf 3211625) (lf 18143082815497) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 12214255656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 8117306057544056471560) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 891813885987225656) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 12483584058) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 109963377180726) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 8560027917512914272268) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 16375513176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 9298140877041540218896) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 9298140911126400680014) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 8707908119275567382548) (lf 136905372803301) (lf 136905372803301)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 131948911853592) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 738665112055087112) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 9002812838871671652388) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3457357) (lf 5033271307) (lf 5033271307)) (node (lf 1400973) (lf 100066027552796) (lf 1400973) (lf 1400973)) (node (lf 16443482261) (lf 13557555274) (lf 16443482261) (lf 16443482261)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (node (lf 64325524299797) (lf 1008923970718318632) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389402717) (lf 7748434226463977652232) (lf 8389402717) (lf 8389402717)) (node (lf 113643749955257345633878072) (lf 8707854095871248138296) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361555) (lf 1008919577168183374) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 119860189937736) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 115458116829196) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 9003074085033454960744) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 13422362648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315480589) (lf 1004400583371014164) (lf 7315480589) (lf 7315480589)) (node (lf 16980517101) (lf 115459727441956) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140957195) (lf 3178841) (lf 1140957195) (lf 1140957195)) (node (lf 11745419407) (lf 9298059818845317169180) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164759) (lf 15838576735) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936103172250566708) (lf 8707908131370195288106) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098977826827436180) (lf 131953073193006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794719) (lf 1062924286098374664) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 120952453791804) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 1080943082922639376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 738671708655091732) (lf 16040927463) (lf 16040927463)) (lf 8658067569))) (node (node (node (lf 13355786375) (lf 3162419) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 981897974504865816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174932169) (lf 122606687060006) (lf 16174932169) (lf 16174932169)) (node (lf 16040911023) (lf 765703200144965670) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3440993) (lf 5301985295) (lf 5301985295)) (node (lf 102816619602099) (lf 11677319208) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426767385) (lf 8707493781512778776584) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547829) (lf 127555295051826) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 109955995164712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 136351522422836) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821409) (lf 1098953083654438920) (lf 17248821409) (lf 17248821409)) (node (lf 68727732084845) (lf 13556711498) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990879889489084556) (lf 119856431841296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 9150548940839411433544) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642281) (lf 1044916484390223892) (lf 66528037642281) (lf 66528037642281)) (lf 3260675))) (node (node (node (lf 40134926082057) (lf 3326269) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 10469310492) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 101161445589048) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 91265371176998) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 13825065000) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 6272640657369000624136) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 990893079265771576) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 13825761358) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 136351656640566) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 129757942218856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 810733698323546136) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 8855446079352376918102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 91270471270436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408145)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 927837185984806936) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 12818907144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 8117396144929766834212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 1941669) (lf 117658213859356) (lf 1941669) (lf 1941669)) (node (lf 16376283284) (lf 14093639762) (lf 16376283284) (lf 16376283284)) (node (lf 16846315731) (lf 891806189405831210) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 1080987063388209192) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441861148) (lf 828737102253850632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 13288128572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 810727101253746704) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 138551887888456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (lf 2056439))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 15033171992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495254456089526284) (lf 9932890132) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7584211051) (lf 129753378816036) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 3342681) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8855364982673246896156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 16376389748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549875) (lf 9002839868166017318962) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 286744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 8855337970971087274030) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 9127526408) (lf 1843423) (lf 1843423)) (node (lf 8255135803) (lf 1044956066809086012) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 7379508356586416799760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 136354475212896) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 93468420816916) (lf 16040911047) (lf 16040911047)) (lf 8657969249))) (node (node (node (lf 13355901063) (lf 3326259) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1008923970718318616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 1099000915765919782) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 97867675353126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3539297) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 837768490630152232) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900403601495359512) (lf 81372987424776) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147495) (lf 945853784188928050) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 11678277678) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8855337974269622157364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181)) (node (lf 68727329235005) (lf 134153975529546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 138548129792016) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 115458653700116) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3350935))) (node (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 1116978477548240924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 14966784056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952553) (lf 1098969576328626214) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187983) (lf 3375473) (lf 1187983) (lf 1187983)) (node (lf 64325524299827) (lf 16107044904) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 747672310840082440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 108863999754296) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 14630469667) (lf 48932092846089) (lf 48932092846089)) (node (lf 136351858475188) (lf 9150485880549023481910) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 101164465455116) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1062958370959065158) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826967) (lf 963856087935844376) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 8855446081551400173658) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465800) (lf 8560036937906308562980) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522833))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 98959536488472) (lf 2214830097) (lf 2214830097)) (node (lf 12101532535098123534344) (lf 9150666047623862812768) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255266859) (lf 765702102512386084) (lf 8255266859) (lf 8255266859))) (node (node (lf 900799099506311300) (lf 3424585) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758539) (lf 98966515908636) (lf 12550758539) (lf 12550758539)) (node (lf 16309248211) (lf 1564732) (lf 16309248211) (lf 16309248211)) (node (lf 8255348851) (lf 127554489745446) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187977) (lf 3506545) (lf 1187977) (lf 1187977)) (node (lf 33538930286613) (lf 981894675969933352) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 6567806576947399835656) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 127555697705016) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 15033983072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 9395732492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 1062970465587003480) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1008905279020367896) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1062924286098661384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194661) (lf 945846087204700196) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 14764728412) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 120957688315946) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853149) (lf 8707691939896383438856) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812360888) (lf 15570108476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 702640709391581200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 136353267253326) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 1098955282677694476) (lf 7449944167) (lf 7449944167)) (lf 2023647))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 963880277192015896) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893198023) (lf 1004403882979688484) (lf 13893198023) (lf 13893198023)) (node (lf 16175194347) (lf 1044925280483475492) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537279629) (lf 3539291) (lf 10537279629) (lf 10537279629)) (node (lf 16107552912) (lf 8855419025868775440412) (lf 16107552912) (lf 16107552912)) (node (lf 53332287348761) (lf 134155384815704) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104933028021) (lf 1062947375842558002) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 9297996781644673400884) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695256) (lf 9002902895471056437256) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846315739) (lf 111063962566726) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 8855247882485865283600) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 7896134315027861192776) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 8560090972305744085012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17249018081))) (node (node (node (lf 22541129293831) (lf 3359035) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999399) (lf 1135026961187029016) (lf 57728185999399) (lf 57728185999399)) (node (lf 131956429406408) (lf 1004403883919212594) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657395039200723048) (lf 8560118003799113007142) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 1008905279020367912) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 738665109706276872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 8707908135768241799218) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 13087703092) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 8855446060660679245876) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 14764703832) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 9150548910053085855760) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 9150548944137946316878) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 134150351650836) (lf 136905372803303) (lf 136905372803303)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 113254932480024) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 1564767) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 97867541135396) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3260747) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 8264952078723155656732) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482323) (lf 13289119814) (lf 16443482323) (lf 16443482323)) (node (lf 7718199347) (lf 1044926379995103270) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3277173) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864341) (lf 1135017065582231592) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369947) (lf 8707628889501600137224) (lf 8389369947) (lf 8389369947)) (node (lf 113643749955258445950812216) (lf 1044936275599753272) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107144219) (lf 16644595832) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9298167921729048674362) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 1098955282677465100) (lf 7047258149) (lf 7047258149)) (node (lf 909375) (lf 1099008059235991640) (lf 909375) (lf 909375)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599102173218) (lf 12482723864) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634058124478159274122) (lf 9396019212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 1098968476816998436) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 8265042150715703230492) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 15570108511) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681396) (lf 990885382684606506) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 117659421818926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 74772696760328) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410180968632) (lf 111056580591676) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537319477261) (lf 9664004112) (lf 33537319477261) (lf 33537319477261)) (node (lf 1423205656064114740) (lf 136353804124246) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7449927751) (lf 6789140490831622602772) (lf 7449927751) (lf 7449927751)) (lf 9445859000902036996286))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 1117002666804314136) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 14966620196) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 9003001990056021557284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3318163) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 9298167905236374257692) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769417) (lf 6789032397843495747592) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549861) (lf 115460666966066) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 1335336) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 119858847760436) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450662432) (lf 990866690986934280) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 109960827043856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 8043744296414825070664) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 9002839851673342902292) (lf 66528037642341) (lf 66528037642341)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 1117024657037197336) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429357200) (lf 11946156082) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 891803990382575654) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3260777) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1482805) (lf 12482723880) (lf 1482805) (lf 1482805)) (node (lf 138003542139083) (lf 8560027915313891016712) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 909828284765143096) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 13087752250) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638497305) (lf 119858981978166) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876163) (lf 747674507984289804) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 127558113624156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 9150593946049359642640) (lf 1826977) (lf 1826977)) (node (lf 127007486173319) (lf 8265123247394833252438) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789388489) (lf 6272640672762163413028) (lf 132506789388489) (lf 132506789388489)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 123156108116112) (lf 136347495235608) (lf 123156108116112) (lf 123156108116112)) (node (lf 7181393995) (lf 860288693024784392) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 828752495416639524) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 3490125) (lf 5033287691) (lf 5033287691)) (node (lf 1941675) (lf 102265050841116) (lf 1941675) (lf 1941675)) (node (lf 16376365266) (lf 13556768842) (lf 16376365266) (lf 16376365266)) (node (lf 16443662515) (lf 97867943788586) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 3424633) (lf 5570256915) (lf 5570256915)) (node (lf 64324987297813) (lf 1117010363385823272) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 8560090965708674318344) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 9003002001051137835064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 1008926169741606947) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 123158724870216) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 9395961868) (lf 15906709733) (lf 15906709733)) (lf 2105583))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 13825064984) (lf 12148056197) (lf 12148056197)) (node (lf 7315628045) (lf 1004403881905946644) (lf 7315628045) (lf 7315628045)) (node (lf 16980484325) (lf 11006574628) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957189) (lf 3211609) (lf 1140957189) (lf 1140957189)) (node (lf 16040452263) (lf 7896134290838605381660) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 15839518828) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 828760191998033970) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496389) (lf 3506559) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296204436) (lf 136351119769646) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778331) (lf 108860778528776) (lf 778331) (lf 778331)) (node (lf 8255332443) (lf 127550328864828) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569869) (lf 1116971880478474256) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 136354072559706) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 9002749779680795328532) (lf 16577798375) (lf 16577798375)) (lf 8658067553))) (node (node (node (lf 11208351879) (lf 3227955) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652258) (lf 1008919572671741976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893181585) (lf 12819152934) (lf 13893181585) (lf 13893181585)) (node (lf 16040714415) (lf 93469628776486) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3473761) (lf 9731956875) (lf 9731956875)) (node (lf 100617462112403) (lf 927837185984806952) (lf 100617462112403) (lf 100617462112403)) (node (lf 12691900407449987498056) (lf 9002641686692668473352) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513076) (lf 129754318340146) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 113260637044776) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 8560280116893024223240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889558077) (lf 120959835799626) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 990878240020267148) (lf 123154966773776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 8265123239698251857992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129453998121) (lf 1098959680723976212) (lf 62129453998121) (lf 62129453998121)) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747488267) (lf 900805692213231644) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 122607895019576) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952557) (lf 990883183661121574) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3244397) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 14362001448) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 6789149491433807593480) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 1044936275599523896) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 13826023502) (lf 48929945329673) (lf 48929945329673)) (node (lf 94300641405253634983526424) (lf 138550679928886) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892547) (lf 765688908372852748) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 134155988795496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 837755296490422296) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 7305658340891777351716) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440913)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 837768490630152216) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 9127583752) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 1941645) (lf 119857237147676) (lf 1941645) (lf 1941645)) (node (lf 16376365204) (lf 14966997074) (lf 16376365204) (lf 16376365204)) (node (lf 16846315699) (lf 1044928579018129450) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1117015860944044072) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 101164197019656) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283577) (lf 13556596796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 9663873040) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078618) (lf 117661569302606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (lf 2056431))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 16107044888) (lf 1368103) (lf 1368103)) (node (lf 182526178721804) (lf 14966489108) (lf 182526178721804) (lf 182526178721804)) (node (lf 7584211047) (lf 134151425392676) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3359067) (lf 9731940491) (lf 9731940491)) (node (lf 1433745) (lf 9298086840443081441308) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 1062960575552520266) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 11945869362) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931263069331474) (lf 1335320) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 65424767508519) (lf 9150485876150976970798) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 120955406614536) (lf 1827035) (lf 1827035)) (node (lf 16980599027) (lf 1062970465587003452) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 7600869285471334072336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 138553498501216) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (lf 17249050873))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 1080981565829988376) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079625) (lf 828755796300333098) (lf 16175079625) (lf 16175079625)) (node (lf 70926084186217) (lf 828753594928267302) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3162467) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 12080021544) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 8707529810309797806088) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 990889780731117618) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 13087653934) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 6051198665889813790732) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 14093582418) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221207) (lf 8043681215233716191248) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807456308923179341512744) (lf 9932832788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178761))) (node (node (node (lf 79791760605869320014209030) (lf 3227975) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380117200906) (lf 1134992876326158364) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 122607895248952) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974505) (lf 111061815083046) (lf 1974505) (lf 1974505))) (node (node (lf 9731940489) (lf 3408241) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 16643981352) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 8117315064743311228936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295513) (lf 111063023042616) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84626873552489231146975240) (lf 14631067738) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858475188) (lf 109963645616186) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 828739303156154380) (lf 1925283) (lf 1925283)) (node (lf 1153060609204256988) (lf 9003056051943247773766) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564815) (lf 1008892084880637976) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 9150593986731289870426) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621449416) (lf 8707610890496253411364) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424531))))))
set_option maxRecDepth 524288 in
private def p39391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218648c8860a1d70a041cd50e98332073a873c25504ae003c2b4823ca1cb201c48850e38b8616ec39346338c5a18cc2c350e18346023286fc05300be104286ec05f0b8a0fe286dc2290e8a1cfc176457781c20374014401f8aee007c81d50d98a56155a7cdc1a11f35435e51a8b6d06d22bca86ac18d0379434e2cb85faa1a3082446e81bd103f21e440f50cf8e8a0e72146c28d0739153e29a854e8c8f19243238586a19b235448bc919122d432e8658a0b06da2bb2865c37506d628aa864c0c703ad431e2dd85f6a18b014c861c03b010943063ca879d0ee92dd65ba8a40a17f065c06081cea17b1f0431a8776a177150437a83e5097d42e62a088e3214a1bd425f50b78822111c1fc50b58796186c2c350b38aee007c12d439f877a0e7a858c03d00a60212857c6050126159c13e88e9109b21dc4264b7595fe0da45ba50ad802e007c04250aba1464292854c01b0109429e0d083a0a14b014c12d50a38b8616fc3d750a185020e72168c22105a1427e3a2839ea03f1f0480f509d8b56012c2f0807d213723c43f3c8cf0fcd3f5e11285bb04ad213e7eb884ea133034415643a1877a0e8284bc3bd0e8a0e8284ac19903a9424e10f809304f1424632a86510b0d423e25184dca11b087c049827ea117104422683f89e933da42008f48a11313545e84bdd899a131c2658bdc9b3336646ce84311b25421e1b3908716860db45aa508786ce2882842c04302a9420e3ce87930e5942063da8762a0ff10cc7b8507d877a1a4c34b839ca0f7087c04d827ea0f3168436b4807919e201a83bc3750d61202643b88089f6715cc2ba875091c717147d948478b2e16ec81f47f98f461e7c3ce824f06be07e415e4161841e1ef429a8643077603441c388d111ae24cc4828821109e24c43fc890320ea0ab407a80f70cca199c13a85ad0092024c01686050b1609fc4258847119e24543ec88e3107600342b3824b02c21b8c0f2879103161cc41d050758c860eec06882aaa0e71994493892911fd417629a87bd0a991dfe06380c10efe015c014432b84460cac82e50718b2200c4801427b843e1a2c1c482cf10ae09ea837c843105541b642a8800a0d740fc3df87aea0d30f242a1854107f1419e0be81771b95419638d87230f5d418e0bb8140a0c3026c13e48559242215282fc223064a4176021823ca0b7416c13582651be9416e73082611c31416682c85950b263de282cce3d0b2238fa82bc5870d6e18e282ac12d09190d061dc8340a0a70f2402c80e507f10966112805f056e0962828c3451f65413e0518428a09b066c0cb8428a09724cc42750498a6a15340dd904791a641164948816a0871ef429a8641088a199c820cfd7113140fe3a0873f0b0d40f63098658a077089412c5039814610aa7d9c2251f6540de30b842b084e008c3a38586a06b166436285f6a067166439085f6a063078407a502f8e8614a43bd502d831e139a815c6430ccd40a632182410559409e051842ca04b1d1c243850091b3236c46c50238e7a064c1c75021877a1d3480fc6470f5d407629e852d0aad406e29f83bd0e9e1eba80cc5eb0e49405e362877883b31a8409682e883af075c0f381d8a02b163c11950138b6601341ed501184c208c4807c07b201b20b43f0c9230fc1402e2078088a0130404065472f8e8a1eba395c72f0f2a1caa803c26f046108be10d822ea00b086c01a8234a007086c800c313046923de48a88f69fff0c4c7fec75b0d653fee37c816d06b53fe6083808891132224490882a9fef04040434ff58d3e1d3c1754ff38226050a7f8c595062e08d27f7c6f902da12f27f6c3c70d12044c23f4feb82863fa6418880591f620127f3c7170e3a1eba408c15f0dbe061c389881111b62472046c7430a01022e046800f01153f861e58fe09fcb16ec1a5805b04b53f8e7ee81549fc3186c056842a9fa30a6c7e84fdf8e9a0e727eec11f023a0802724c5e1106f392441b4d5f8a86195c228477f8382071c0608201023a357a3bec77d0f261dfa6afc225019600a40e081c71abd3f6e02e80289f5b08a41918fac907f23ac2f047dd8fba20fa441c8cf11053f663c8866712623f5e49988fc90f7248444447cf8f9e21ea7eac87b1c9324844754895920a2252454c29f1c91210e49088428faf1f5c45448ed8b560f623e9c7d311d921663eb885890fb1f4c43e4fd3805a35aa7e8c29d1b3920e649188389f9f19fc2fc4fcd8536361a7e5c839124621127e4c7b90e1d3f1e490883690af215c7e2c915108d3f0e2d685e09f83083429a806f0a9a3efe07c8fbd91ae3eee48287f89f73059c0b580289f6f05a40b280289f6b1d0c0cd85009f67017c12d4fb1886a19927d7c31b02420ba21b3cfaf06e60d9c5154faf96ea0d945204fad82421a5c1744fab83d207c40ea4fa99e0a10cc77f4fa7832e066c2164fa58f321e5c1e483cb08a13e8e77f84351e113e861e58f1f086a3ca27cfc79b0f32070c0e482009f3b07ac0f981d49f333c5c1898e1c8463086c1184e15844a15d4170825c85e738547cc8f9d1c5e0bcc7644f9b8f361e4c14383a09c2b3e6c18482f1060a38527cec2f7061a38327cccf991f373e6c17e83131c153e6e71182f91d793e6670b8eb706023bea7cbc79b0f32015c6afc05b040133267cb8cc9005a00c46af4cc99f2e336401a8cc89f2f00bc01980371995) (ReplayFast.packedGroup 6 0x23642a7518780aa021a8c2c74d0741460e3a185210ef54606295877a92631f0c498517f81a2190c850517d8f4a0af28bdc5190f6e15328bcc8d711f63eec468904b01a2190c815892304d203da8bbc735072145d603880f6a2e7449433251718a9e43cc0c3516f8f7a441487e516d901a1fda8b5cfbd0a9d45a639e9167882a139a8b2c2850c39458e7db835ca2c3035422240c58e9e141205fc0c5017e00a28afc6e702c612ba899c6412265457601f80caa28718a43da851b031e1ccc20a87652286139a497c765103f207c497515b83261cf41c85109837e442407a5159a04a409a8abc19309cd4556029903aa2a744142a65031a06206fa8a8c5bb2075453e0af8186a29b066c281514b8c82110a8a4c5c507ed451e0c78513228b1ccc273514390ee24b28a0c1a50e9e140a334c7a5097d198e33487850cc544fe3b2913d8f12199289dc03d047944e682381bea26f20040a0513591b22142899c0d3088544c67dd80f6a25f06fc823854ca25b1d0c281512b842a155a894c03d21b1449e10a8930a24b44642a751238426155a890c4e7086a03e2203c3d1080d447e85b8088a23b1904333511b8a9a446646c8906918f1ff4463511791321fca88ac1070115444e2eb902aa2231914156510f8b764292886c0f7213a199a885c1bf01f244267dd881aa20f1ccc27251058eca440e47488d2a20343f4878cfbd01ed209e4268826a1d7010c86cc59b047942e63ed88d0a16f013c0288200a15f1f6441250ab8b2e17da7dfcfbf21f9428607a8665213b1ff448450998032021283fc8e70acd418e2cb90c6a0c30f7c25f50578e66243a824c0d301ed40de47d866490db21b446e502d825a1a841754161877a05823bfc03f0efd407e1e590b6a033087c85750178b3a415a80ac22521e14046200909ca00708948554fff8412412213dc2fd04f53fc60189010902313344084b75844a42e249bc02f20c524d62ca8ffe92670ef487549318a7a4362146c3c1051924a621a907e924f1d0480f492387764262490c3c1214124668658b74908f089442349158c124182487c537205923b61e188ec920b00dc7f849038b2a400a46dc21b2029233e1e59036918b1bac80c48798f7e405a166c221059908b610d822c85570eec155427f843e09fa13ec21f04f910761e2841c8a9b14d42a643d587860f521edc3c307b50d0e1dc8342849708741254249843a0922156c3bb055908ce10d823284f3087c13c4235843608d2169c22105a50b3e11082ce88fb0f1c23e43d787860f5a1ecc3c307b10f761e183dc88f30f1c23c447b878e11ea271c53709c5139e29b84e6888714ec221482190f22082436c87910d9214e43c8852902721e440947fd90f21ff20f2c8db03c9207646d881c912f236c44b48a191b6228243bc8db11891fee46d87fa801b21dc006487590ee21d241ac87710691fc643b87f08fd321dc3f4485d90ee21723ecc8cf0fb122ee46788ba9157233c45548fb920a240a44fc905113d046e48c811a9163246445848879232221a474c929124d230649488c0912724a444948e1926623823edc9330fb522fe49988be915f24cc457489992662262433c93310cd217e499885e91cf23ec48748cb91f6232a45cc8fb117121ce47d8872911b24544464871922a21c23f7c9150fdd22de49188b690cb248c4324829924220a23e6c9210f99229649088a48f2324dc3c848e5926a1e42470c9310f21159e472856691bf23842b3482991be159a413c8e90acd2096473856683cb209c0f24823904a0792410c82903c91ffe41181e48fb720840f2411b8ffe046a006c7db00191f663ec800c8fab1f5400647d18fa200323e6c7cd0019205e10485350a9a234c4948817031a06f449387350ec6234487fc93310ce0c0c1c7500184361644800438f876e0e3a1c8c3b70721139629b84e4895314e425444ad8a7212b2255c539095512be29c84ae888b14ec222447f878e11fa2a5c5350a95151e29a85468a9314d42a450e18a7e4382867c3bd219d023629f808ca14b089485250b5844e42d284fc3bd213d41462e29050a1fb083c82e507b8c1241ea826c3cb2099413e1e5904ea0ab1a8482a50278796409a86ec59320094076109901c9feb08a47fa5023876e408a81cc3cb2071404e1e19012a04b14fc8124fdf877a3f7a7dac5291f690af61e082bc847b088c11e44518a86114227ec53f09f910be1e5842e88530f2c21444278796109a7d7c2291f5d0d661df835886bb0efc1ae435f877e0d7a1d1c3bd07450e761de839c87370ef41cd425b844a096a12bc22504ad0976112825c85cb08a417242e984520ba2246c3cd09190956112825487ef0f241fb44c18a82130225fc541097d12f62a084bc86af0efc1ab435b877e0d6a176c22905d90b9e11482e685d708a41754291844e0a421fcc3c907f10fd61e483f487e30f241f843f387920fca215c3cb085510b61e5842c8973150425c44bb8a8212ea2abc53d0aad141629f85048a0314fc28044ff8a7e13fa281c53f0a053e9e1e58fa6a1670f2486e45858b0a42ca195c5a106553fbe2a08fee83b308a40ec4ffb877e3fea7f2c2251fc943ee01d90a902a943e62cc86d6a1ef0444168906d028543d60c190f391aa203648c880ca1e3238c12d85bb082109662e28258a1df16642fb90ed8aea1b5a420c9191081)) (q (ReplayFast.packedGroup 6 0x2dca1b5c68b02220dac168885b10aa201c485907702810dae1b4836b0282439435852998d2e0b9a94bc389252b181484652938fde20ba948c70316a94a3e0a08fe911b54a3620085ab00960f6a945c03702823fa411952898b720fda943c68f023211f2942c17902814a0e4738830a5030ef41df82e705ca15b493fc013047949f6937837ca4f71a2c35852798b2a1a2c489c6b1122620d411a52778cfe0b1a93acfbd248549ce56f8369144149c61df837aa4df1e6c3d48724a4db00f4935c5a1047949a61df83c124cf014c12a52658c86199291fc4cd247d498e5a483a716fd498624584c0a3271a7c8c9525f8e6a1d9292ec0370459496e05c8207037d45ee35e86cf212144f62ab8795097d4486352850722422a5c92f8b89227a2e14295851f17162e0c3d9873322f627342328b870c521d844968877121e105422d8b80a2f714ac5c5851f17061ccc283917b170e4974487925b1185497620a84591701496e7dd80b9040e496a8bdc52b1716147c5c187330f66141c3148761125a24ac43b88fb121e10545c0845316fe174c331513da2422a5c92f8b890f76082428386a522f6273492e8b450da62e2c2a688d311ae23a447d82c5170e18a489e87608c23184431c519781aa465a92ed121152e497c5c4849524ba06c46ef84d3145d49768908a97075649745c5517ba2422a5c92f8b89017245ec5c3926124bb14945c1925d145d498654b82090a0e1eec2a688d311262e2c314843ea2f7448454b80b922f628ba92fc6c50d9a2e2c1d58b44a2f7448454b820924ba2e0c2928b8b22f6235c7dd820924b703d4068925aa4bb151454b850709be063c29986d30d8a2d145c481390f763ffa890c5070d4a14b42988527170a2e2c5c187b70e6644841018211145e273492288d111a6235c44c88bf11d23eec3b08629170e497403180f900c627345c1843509ce078407b525d9706497c21a84e703c249845c0845524ba2dfa930cb832332496e1608b28a24314c45c5852717061ccc2968b850f6e125428386a5145e083492d89cd248a234446988d7117e23a47dd87610c522e1c890925f016210d40e7818b09cd497e106925d16fe497c22a8b80a4bf034c078806f15dd497626880711a7944864e6850700c6448405881c5007203c406980d117022ca42a183c1216e1154043525b8e661edc06381cf0316491446888d3117e23a42738761082a18a45c0845d170d448603181cf03164482904c20f01a648242a75259806209ac2ca830d24af01f492ad00d04653f6e10081271fb5494e1068183101a23542a75251834a1d3c280524f8f7e1b1439451038f6e440a926c7c70e51035e06b80d90051492e29692498f8e448a1c7c18d0e6a0e3a923c6f706bd49163db850b0a99490e107854ea48314640df523f82be1b7c256486990c221a2497c51b075224ba91ec8d511ae245c47d87130f161982919cfb700520b5c1ad522f8c82199289cc209031e143489c854aa1130db49174f9586da0574370834297ef2fdc78c87071f292fde38187091e352f765ee8a6b1496132452e4bdd97ba42245fb4bd5a4662f5288ec5d5223948ce2689232a47705b42605171841a45c291cc73322a548de106818697ab48d45ea84d3148d48d626284c7149d48ce26784c314c148c636f870ea45f0574910522d832a073a7abcd9912523d5a093c12b024e0802915c4c513f92b2628a85170a122b22914c4810971489e2288466a44b05440e75223881e17f2910c7bb041a134c8b851fb877a066410051b783320e828d8c071236d385670a91b082c7058c8fd51a78e7a455a81bc51b0c521ed4104917b206e454a818c2070f6a02e48bf45ff91c2469a2fec5fd0ad217fa40ec2070ff62074818521f8172081c8bd921d9f7a03d290dc1992379225644a88c28dcf058c37381e510c60d0290cc20f0a6a03dc3f98fbb0fb6235c0b9854ea42f120425e52158b3a1b5a909c049049548460388186a41f04e410281bca41b08248bd520b8e661d928f8d1f103792b3628a851b159948262219207913e235a902c4c7175d480e1659022a403048417251ff82da12fa881c54b22061d8a8a9c7b722a547f61e683cb09fd2fc62638bf0a3f71b9c1a051f9803605528fbc821114547d688b80f6a3e7207c0df51f1903a21aa497c18d0e6a24bc0df503791ae1e2481b51ef809216b485748178a32205a1c8c39109ce21dc43551ed8fa6237a8f5c807109547a62408feea3cf1f6442551e58f461dea8f1c74d05120e828cac3bd2329478601d91dfa16e02128eec5c107ed476e238849ca3b3066c29181d4a3af1f0c89351c1850e47028eac8b111a9474e47d8662a3a3230446951cf856a0d728e6c20b239701bc07b51c981a603d28e3c65b058d45fe314917ea38b010c11e51c3915e23442a751c185be00a28dfc59b0bf546f6140909682b7056c0ac82d110b21f528bbc18d22ed46ee3219029109e19928dcc195032e00a28bbc3a922ed46de0ae8186a36b1a0480e51b3879e11428d8c35105d146be1008351057946b611f835ca357230444d51a99132469e47e8664a34b066484b51a3832a05240e951a18a9e43cc0c4519f8f2a1e743bd519d8f861d143bd519b8de21eba8ccc415232f191422151958e920e7c8c9c69b0f5d464632282aaa31f17848c6c7d31059462e7d38450a313) (q (ReplayFast.packedGroup 6 0xe829aec3a9145d452602f9148a6b71f14396472f8f821cba9acc1110d160c0c0a0906da0da0b4a9abc70904ce17824f7c9ef13cd4d5640388ab0282133423e5353809a09229a8c2d310ae4a529a7c5b907e94d361a282e4a697463c23c53498e06135a9a3c31503623fca9a2c74309f94d0e2ba825aa6830c440d88feb04694cfe307842aa67b1aac31485daa6771c0c2ed53398c3610b299bd18d04614cd62b1841ca6670f1c08b80910f994cc62d5840100960f62997c8ab10954cb618a8ffd036224444038ff2a6570d1412d52138b5a484a994c5ab0802178241cc8390fa14c9e8c7847aa64b0d141745323915a20240a053218f3a1e5498fc6d10eed48ee37c923aa63b15ac2b4844707ea4c6e00c842a90e308d41d88871105d4c5e01a803119a14c4e14381a107354a6e08c82f905a64c4c11a485990b21574117882b1086215498b4859859e4a6c42c883104594c6601b8389022209fc424884310b220ac169855d04694c5e16782cd0ac6002413f53159896025c6168c6d104e30ec98a833b18f20efc1bd83830d9a0cd298ac11105fe00dc14f8cb3052a164c6438c61046a0e24415885505994c4e42a882aa6230464347847ea61f05dc03e530d80120b4a47cc8e711f14c2e42a886ea61313a421453078f9a2002982c4090be94c0e1de83bf0d2e0c8417353019f8e09224fbc3bd077e0c7c9004097812e312c14d8c2c812f0b2441380970b2a4b6c65c82ef063a0c8c63c8c3b04be00dc4fb925d1066201c0a0817919414bfe2ba856d0bf54bf6009802101954bee49a9283200127de08589f6923b14e423e45dd877a0efc34b831d05cd025e97d85dd25460b244138c0f185a326c61d803725fe4bf49829301012e08cc1309302812f1a2408983c7104e08741da882b106620c4452880711ce11f423f8ff302821ac435984cd0dbe057c3998513031e08143d9871310222474024887703ca1f3404b84e6a60303a401b8c2d2602209a982c0e905924bfc01b882725b632e418e8c792603097c11988330fce4c04981c0ff18394c06024817500ed4bfe177831725b54bf614f8cb3190e00dc9518c9b077a0efc11a88331062201c4738ffd19721a5c176801300423fcc0d480ca9ffb1a247fe52fb904e0ef41df8fad25da480434182ef063630b463c825f045e20c44738c8719720a7c49a8cb2a5f30b142fc52f78c52428297ac67f0be94bc6009801b1ff14b76009802111b7041406545dd85920ef41df85dd05de480496d8317187517769518c9b078e30b441385ad04c608741de83bf07821774172920105ce042c0108c3b0d0615ec01b829111b6318441588a5105211fc302860909be32cc95c8c948bbb209c13185dd045d3fde01c8ff68bbb30b42ee829f1965177641382630b5a20b43e9883111ce30b496e85dd0cb6041496c52dd877e4b7465c831d219631e296ed2a319361a2449a8c86a5b30f0416352d78e121782969c5a504ad439e1c4929a998716ac2ef4cad877e0e0a62bc38918c1209e62b92bf104d323e2bd829093ef044c1de83bf25460bb434b8cc291db024c04a8c6125a63252413cc5725ae49a460e83bd07820efc12b857304aa0064148822521ce0bbc2d28569008e4b744768cad13ee4b0c6478c7918da31841e1840120be4bc41108c3b1972321c088868b0712209c1698c9525b2216a979c8831049209e304882720f523b66569269183a09c49618c8f0802012c2d589f7077a0efc1e0825504ae4b7400c857318da0a441108c6125e64bd42f0901111d600bc0168c3b185a0cac1508cb90d1623b297ac3bf21954bce1b0879b077e1ea40ba891918760cac39349f793ee32b2978c225077e0f0419390e693ef49a411283bd03da07d41df83c10b1616346598cb9183a095412b90e706564b7415080190ae60c9c61d8c6d185a073c1488c79190e05d40d88c61071227da96bd2d725df32b42c78c4a8fff21843ff48b38ae618e244fc89f11654b5e96b8c56a5db0ef41df92eb82420bb2939d27315b54ba6025807ca5cf1bf4843837f18f14b962bd86d6a5c70be464352e18f9a4b7e3f580baa4fb0efc93e52d991064b6421552dd877a0efc1e0825500360bb42ba825684bb0b9c17285750036097296dc3bd077e32e494c8c6ca5af4b5c65652d988820f6296bd2d724d2307296bd2d704de312a96bd2c3191e312c2d58401009600c4118882b106620b43e787e70fa60f6c03e85e1099a328296ac83504614b4e1de83c1197f186c056829091db16ac1e187cf105223b43048605088210ac65f51eda3da1782968c605105146262b9842a90c7462443152a7a54e439449b52a78b1a0c0c953518f8fae2202535c58f231e236a532ca650a1229aa4f7c4cd09a627924f3c9e7134a131c4f752c98f360efc3d492c8a59f14ec06a81e4a59b21f43e852cb80fa1f844168230a5930e0c1bd86cd0e494a3e08882ff251d4a9e34592a6a58f128c1ea52c5915620ca961c3bf07824b062e2805f04b94afe1df83c11fad4af601b830b02ea4a3a95dc5f30e494ae63079026a56f006406552b582fa01f2959c67f08cd4ac62238fe0a55f16ac1ea52ad89d2409a955c05507ed4aa63908382a54f1c0c35852a5964e0db450d52a3877a0efc950c12d0d420bb294fc60f0c714a7647b862aa537000c002827f10ae0b4a83bcbc106da) (ReplayFast.packedGroup 6 0x17c81d545580b6515241bc8370bbd2f7e26884d317bd270e8a189c2a8b7014c028835ea8b31eec10684d30a9d3f2e7e58248a8af20f44419012a8ab0d2c12d54539c6e33a41ff8e30810f0044043543d8f7250f2a28c02f19d1513e1e884aea89b0484174544b88023d3a7c7c7051f1d5126296846ca88f049c2465445899e4e769ce854ea88738e42188e32881b103402a934ea883103c045543fa19a153aa1ec6e10cc21c4c48b8900a877235c47d86609dcf0e2477354399c6610d46b55437a60e050a043c019010d50d610881cea867112481c543180aa0fd2a0cc68b02220b4a8e1c11123851dfe112877ea5371a3c94d531985f64c621b5c30f06d51b9e29c86e6a34308348d045818de21602996c4d128314af62c8932ca473142c91c528f806e4a3a934c2712579385602d8e14a483082492051b1841646c240bc3a7102d400e9349002a82716d4a095401841e50029efc58f27bd31562628c54a85f00d411853f5806e4fd2397c3bd0e5d4d1e0199346a59f0eec967519981aa46628b4c19322d140a61dd9028a4fb0c9493e521384d2484a930c6f124c10e3e1d4838ea3b3084c8ec428d8e9a0a3248ac21f1229241610d8904a85b04c49c94fb58a7e3ed2a15c96d13220ea44a254298126181413e542789d210b22c0c5830b023ee401483e7097d47fe37c91fea84b16d42db87aea83b149ca0e54238dc20d02a10c28126bd507e2a6920708895076240941b83361402a0cc07506d248daa0bc05d07e550560f881e903a110be309842ea827182c2cb8586a82316f41fa540f80b208026e2d40f1b8a0be46da540f86220bec708540d86f2095aa05c1111fd549f6195905f0b3649f2a04d19305d5501e2a180db0401501611283c90b8a40fa918c4c52461500e79284311e3d193e3278586a803034490e90fca7ff034c3208444a7fb02ac278842ca7e31efc39253c78a1243f29d6c6cd0e554e9e320937aa68308240de5235841206fa918c7bb24613fce01b83171fe5470e34582d098ab1eec10691c3247d292625192868b0b1a5424644e1a76e4f341e7853d0a8214fc2e48ca509c21614610841102ee291c5248a4b094648d464f86c5091e29442858ca88b0b150429f8585193e1a542468013278e316a2c2c4e10262316c0898585189e163c01b8c552682322a62ad3ad18624fc462d44e1994a4edc9e68c5b079e172462a8c3f1862124c64f84a3092a32a427093e7082113862a0853f179e13849d38c98a7f71a5c36b4feb806e3fac11953f98d2e0bac9fbc29307414fd61858232a7e71684193823ca2731eec89c53f180a64e8a9d6c0391861319610d890520de24522c2c22308e207f40fb87a7007a014c9f493d724da322c1ad8c71025e0bbc2c282550d1e00a4141829b053a319461893ad196d4fbe4418832a76f15042a193b6a00f00c48034fe99fd24f629f6c10721614fae01b9340a01300e40509008a50b044c94253e9864e49b29f3c05327494f96246849ca7c742cc20853e1868a0ba400d932aa7bf09bc11953dd8036096a9edc7e110054f6601b8140a7af1684190913aa7ab0a5c15e53d38fd2221292bc04924ad4f4629e854126db4f449b68a26a7a313142698a24a79f0a7c618539385364e4a9e6c3fd19494e4e62a8c30a67b242c99e52d18c521aaa7dfc20f1f7d41a610f858b25a1300e090831f05d615b411e4ad198062b42602c5091809315662a9367187e32c465b858b18aa4e4c29f8543279a124465293cf18ca4ee464f821f0c0a0f1c46f901910fa0a942148427003215cc8348c9307fa128c809903b18b5188631085daa79f124464f8689092a32f29e6c43719514f2e34486b0a79300840aa4ff180923fc2601cc030a1a30229e3c05326e94f160908154a787046416953c190aa0b3a62acc55196e10d464c53ad87124d429a6c5ad009209a412450078b1e401a62ec58f046131569d68c3f18aa0a746274c558922125465e8cb10b1e086c62a8c99193e4ee463883c50d1e0c04802882b1052182414b8c6498ab32c43d081f7271e048424a829d052e0e84627821b0b1e31544158c99197a327c9dc8c65078a1a24304882898ab00d42c78231200a3154136826305de32149a68c5c98ab00d42c78231200a09b413182ef06260b9463b834518a94efe0838410a77b073c2994cc78fa221f49984c7f998e1c143818c7e998f331c3848c84a3ef47dc22153bb81a6083c8b580f6a77315042a185ad0b564ede62d90b319254ed609082eaa767446433253b181da20829d7c4cd0bc140162c79004a75b32a42198c98a7571a5c090832305d54ea6193913aa74f14fc2a1904ea74b00e49d1c10101094e8602685b307b13fce34493851fe52f9e2698be6a73f08343dd854b273b4334389539b82be083426387b721ea152a9ccc37510214e5e2bd848ca72b12543bb53938a7e150c056861b085d4e4634b82ea94cf1424533538f8a8214fc82a538d8d8a0e129c5c35f07014e263698778a70f05049c2d0e50d65464606a9190a70708249c0d3790a994dfe3f08078a6fb044c34490aea6f71ef487e9379a232199a9bbc05300764dd60838084a6e7048c24653718b3e47129b7c34506f54db62668b5ea6d70484842536986b6246282ac3cd20a94d9e29f854326cb183c213536380aa0fca9b0c7c30a5e448a9afc74f034a)))) (q (q (ReplayFast.packedGroup 6 0x33de0188079201a08d2670cdf119ee33bc670826719c933de67b826d04be340267bccf71a4937c66f8827104ca09ac6fe4df19cce37c41348e1e9ccf09bc1308e66ab63163c2c98f74ab5f16fc81d4cf784c633daad6c5ad2b57098c53541898c6e062268ac6890d163452807c261201d56a634586b2ab4f38ecad2cdf504d233a267acd0d04c633d2ad1c6890d6533e6ad18d3319ce098c67c55a3ab4638b41348df2ab4709841378e78ab4316d4acfc5970bf1398e6908e1b04c2398a9c0c7bd270156767318f0f04d23482acdcb0d1612134c5064e599cb2133c2688a169cb3284c26a8b1e9c131b1c9f84def9c1209a41378dee9c1338241308e58a01f012480755998f2e1e94abb4db59b6a05d470d500f8062403c11955978d121ab2acac5930465564e36885a2ab23185432c558f8f7a4de2a4ac2092929481e9039196a2e71ef41069172aa07546ca81558da912174c9bc558b8ba6199aac4c18f0a1a4d02ac3cbab099a28f2a48c79f0f2e5242ac2d48722334464331558382a20cdaac0c7bd22e555fe26984d5172d55f60bb8dc8aaf71e5c3d295798d8e1c9aabbc6c70e5155d61e48410aae704b424e5571850246da0dec735031a06f2ab7c28105ba433aab6c733031e144c27241bd837a1d928bbc89311a521b6906886d22ed55ae90b8532aa4f067ca9355698b3a4feaa1fc5150a9948c63dd84c5287e48c2aafd55f13b9559e3098449084d44be3d687ab0c2a0a445fd80a504013e0e29287749eaf083c8974d999b4e10d47c149299b323d5c49484371eb544be05c8517225d559626a8f48a36313548d8556393ba0eac4dd424b809a092aab0c15103ad557e4d583a913995576314925eaab707a42ab55598a561de2aabc5bd0cb155561d283a7154d4536291914caaa70e9c5c455518072032a9c4c79f0f2e14ac9c4554f840a26aaaa6c60b0c71552e6e48eb705fe385aaa4c3a7170d551e31b8586aa8b23a43b0546ba8d615329cec7bb0dbe13149ce54f785aa53dc1cf5477809a51daaa1c9db133e0db44e5554187da0182329c7a50ca6193aa9fc123092d54f681693ab093154ee00a8023019554e61f18060a56f003c95b553785b21a8a9e1c68b278554d60a381cea92b0634a4a55338f662efa3c1c0350f0554c61d28b88aa5f0e945bf552d85aa4c4aa95c287015d5456816849c9817149451d4bfb81525452566cbfb159930165508b8507522efa566cacd18152fee5668c0494bf2feca958a5f14d154ae26984cd17e9297e2628a5eaa533f1c90952398c5248e2a93c4890a0954963149152aa471a5c174552196a62e1c1d28aa2aa3f1eec5dd40d981b20182746c04b00923a32a8ec4850979546e104820d13f1546679384031a55545e1d58bc4aa2b18541485513a3fe2f52a88c5bd07e1543e06c816900c154062b495009d7b0bec75e550d97862a8c1d48b86aa173bec6e483031d6d2f7651089f90756290a5eacbd517b92de60af815d16f1542635f90bc8e2b52fc38a550792ce263c1b98942aa0b259c4c786a91325540e51e8205154153c634b94f0a117422c2de8410aa0315ac32c54ff8c2610aaa7ec69720f153ee04f809d040153e6007801101cd53de0f8835aa9eb126424f86950dad53ce1e68496a9e352f424e54ef82da52f41af54ed8e0a3e22a75c4c91421531629394c4a9d31b4c3bb54e784520d7aa72c53110f1538e2da85f8a9c300741fa54df8aea15ec32c54918da65242985d30b076153761ad835902d240eaa6dc483097953660f8808ca9af0f7c25c54d5807e0552a69c2d5073d5346112822906b1533e8668710a99b16d42fb51f1871e0ea40c691f08ca70f7ca58464f8ca6193aa65c6a50939532616e839ea98f43cc0c054c5890e506aa61c79f0f4a120c36086a2a98312f425c816b07e952fe1e683c9097152f611483cd0d42161aa5dc2d906b552e67f78382a96f0fe4a5ac05d06bd52ce39e819309c91e0e2c982308e2b3ee425f47118e2a1e0c38854b1890612e2a57c4831fdd52ae3db94aaa95b039c10054ab8a2a151aa4ad4950a9152a69039198a94f45a4996d1ab2331207e0ae932c837b207c0de54a582263faaa51c5a11ef15286294914ca93f1eec2a750f5a1ea1522a4ec2d51ff5526e0b6835ea93304e41d5920d0a322354469880d208a06040ef9340a92f1e5c3d28724a1a343442a65495a08e48d258bc4c7162d524e025928d27a601eaa1ec5d32879515ea2b9352a2cf0b5419a4c0783ce14025efc18f22cd2f6e5ef8bdb09aa301aa48c5310ef1523e295849ea8470574a11548d8fc21f42431c7bb10c5522e36f84ae90c7083443154898f7a153aa43c7bd0a8d521683f86b29f2b148428148639f2a134c4314f499e9234f292ac4011c6101de92a8076a9073f740b7548189a2134c5cd547f8daa168aa3ec129040151ee7d18d7c8eab1d5447054799ab6352421a8cd2a8ef16cc1ee5475822611f2a39c031200e1004025900ea8e300d46ce546f82da0d72980d301105551b62689242a8d73ef407853538b664d4a8f9c18f23e6482a98fcd431e9e0ffc7b541db806e08c20c4c79f0f2e4c7a0c2c18903b60612a34c4910979205e3db881697f7301c53784c717f5519e1ba8a3ea8cb016c12d5463a05a0d7aa30cae1141a04e453b54458f765112a2fc1a50745510ea218e3ca8bb) (q (ReplayFast.packedGroup 6 0xb144f256798c5232d2b3bc2bf28b959d6306860f09f959ce3078586ace300d4481566f8a7614dc04d8609083959b63e29624acd71f1cb1256699176135ab33d07119114d2641988bb269159963838912a693328c29c85352691598e3448478acc31a2429b853908f1597e0518028acbb14e429a817709b25954b2dc8a51169596645c8880a55f14ec29c92aeacaf22e426c56558a6e14e4089847aaca7048c014565183d212eab27c04b07ad0266421809904fe06443e6564d8d1e0b42b25c02d00f559264159006a3ab221441a9006895f52248ea84aeac8f1d6c2c8862a89c3035427053c184be0cec11688591056158c9e056458d6e1b0c3275643877e1bbc3d75399841601bc9cc5339815a4ce2686c4b3280d17b602f8d0c8bcf17b42f38586ac831bb4393563bac760c5c1808dc29d433a8475484011a15495667492551c7535264d68071140d26f6511806f137934362e283f499a733bc6a48cd31a1a165401a891520de08d2b1fc07500e62672b1ec6f5097d58ee6d983031c1d58e68c982e6ac6f128ca2b49138b2a244ab1ac51b0a1e2a32b19c69d0d321eba260c6f10f5e1a7426056318b76096ab17c6930d221ebab16c149029e15da888c0d5222158ae3c58712ac53165c2fa56278dd61ba42c355478c62551ab12c6ed0e49588e2f9935aa917057c266948aac434494815521184164842b0fc5eb2c3d490e3de9242ac3f17c481f51878816461a385c7b92486235446b891711f61c2c3c58666ac3b008c216561b8d6e4fc2040c4b300ba0fda03fc6ed097d0006040800100fd58661f895112c2f17043d7484f81aa213ab0ad4250be9498e9318b9cac271f1c2ab56118ba62ba2b07c225057945f68be835e8b0b127c2c28498ac1b01641f9484f8c86199442782acab171ee4ac544e18c8a465c27082aca9c315e4a70560b83d607cc06394352a6a053406b56098c2e109ab03c7930f3a1ca2b02c6c52c0714c43be45ef8bd217bc81f558d8f725632a31c16d23fe3fbca2e9462ac031b4c3be55ff8d8a4fc2afec5ed0bce40faafdd191232e13864508850828b1384658413f828a001409f55f98b2e15cc30690650bed4e0e3de9382abef105432087b50c52143c3998661120e21dc45084e72beb078422155f38226044476755f188923f82af7ca9b17020ea45d455ed94ea2c041d48aeeabd71ef43db8bc2aaeb2ff460485131595553e2eb86629fe716547f952bd80664af270ac1251c29429e14390a6aa671eeca99551f8416553aa6dc6f129b553f619094fcaa131ee4a8f536b863e4daa7cac7431f2952ee39f9508a9471bcca5d542386da508a2cfc59f294552c637894b0a2c319148b053df80624f7aa62c747298952863a194a0a8df1be4a37545d8b8a5172a19c613286549860b392609fb70f247ed51f78a7647da9aac11326a946ee1dd91baa35f0f048d7415b82ba056a845d575211557a63698336ab1f563ca445411889a5042ad0c66b2b41579e3dd854aabcb149421354c7841a531aaf1c4b30919578627681a6abbf184c21354efa9de3fbaaeec0a9072604a40d3556faade424258fcb1f162a133450955db8b6a1962aecc3df23fd007e083801eab8708bc94186b4ab3707c428054e9815613dc0d354879c1206c470f53b39e8a39f41318e2e9d2739b471282631e4d39667bb82631d15387e6d98dbb04c6378a704cd711ad6098c6cd4dfb9d0a38e41318f6e99ff3964acd401f858a4e2400f4ced8f7a4ecca4345bf99da37ec13782611d25007e3cf879729d2387c67f95a11c12119c32b85bf003e57022dfc6372b82195c3d282252b5e16fc327805b297538263d28e1f2b4238241c1861f0f3e1e5c31d86d30ef2141cae195d923fe2f547a455d9946a2e645cb95d7841a446aaeac29d066d387e70f879f0f2e53a2ae8c0d5205116fe2df8256ab9b131c5d655bd96e20da451e559996e60da451f4e1f857e387c30587a51c1216d4ae855879cbe34741308e169c3f182c70f557bab0e2ef288dc7bd22361992a48cad5232e2bd267fc79f0f2e53a467f94912b4255ec30f863b2b8656f472c8f48962f2c5c50b84c514212c5e2698b16a923182c67f95991c3f18dca6682bf1c3d33fe3cf879729d257343d295a11c12573430f863b292233faae9c2d5219d33fea8195bd1cb233faae6c79f0f2e57342da90330eee182c15f95d188ae1962ae7c153008950ee3de943b0a9957363cf879729d21e9470495cca1eb43d450555cda922187c31d950319fe2bec50584d315fd572e2da95c98b3617e274ac075147d333666982671999340e74a8d5b04ce340a74ac27104ca3a52ae3c59b299937feae38e211bfe33c2ae3d5c71bfe097c68155c79a4e09847344dff84d609946ff55c59aa233f41318cea9ccf399c74a8e5104c2356a733ce6719e2098c6814e6784de399aae1c44d08cd570614e8ce0ab7f16f42268658a1eb083487a55bd96122c2c506959b22e556eea8c8f22ab7301d40c34cff99fe2bf2adbc5d90bae29ba807c595201d56d61c4929a9aaf438499f4cffab022bea676ccff19da098c6ab4d6d9ada09846b94e6b84d6098473555b384ca3802857c04d215d555e666826319a535966b682691ac937ee72682691bf5340668083829ccf37fc1348e509bef01240258df69c3f104422b95569bfb0cdc680c3450669) (ReplayFast.packedGroup 6 0x344c99e846f0a8a1544768963302ee0ffc24683d909424de6b2b8880a67b344c220804d0b6600cc074933d01761fac3e783d926a30ffc768533d83623afa999d2d11d9601342d983c3043a04546e1803318d610d47668fe11d2e024c3028ed125ea11ac07481071a2605dc1ff80790fbe1f8c42187cf01321f343f7942907b2043405d82a7055206b48fb52f58cfe3b52968ced5000a31c421b8ed3086a3b34223934f0032017421484f10402154c9594bd3814e112c2144a47808600ec7078d130d5709843c14115822a3b52310c4ef2c11086e33f85fc822b001463884371da610d476681151a2600ec3108fcf0ad6086a310c4351d9a001463884371da615cc10dd3fd020e19fc2378553223d045621b8ed30922125476c84351d9a086c08a8ecb088e16e41f894c10dda4bd208ac4371da6124424a8ed904363b3c3448ed1079e128c1ff81151c1e3b4482f8eb902fa1c1c523968f149d04561ff8c6b022a09843108e5c84373b3c34485911da231ac21a8ecd0ad6166c98e8e0f1d96128c02583ff04360454485826104d6397475c8fe50cfe12ec2fe8bd30dfa4b42310c5bb1f9d086e3e788a507ae11e422084df084d0456251804b006a086c21a8783105620cc3e788a526661f9c1ed83d708fa4ba403d85af022a05ec07591f68acb128c2d583c30e061a242b2800b000e0f6c44087cf10fa239c47588df0c421aaa981c6891225159634485ab0b22128c381847d114e22943e9933c827b05dc08983c70066012c1ff84a3260615942b083db110a20243f4800d027a02cc03c530382ee044c019804b094611f498188aca68f111c1fa530390121fa409e80b900f14bbe2cc8ed88fff05743ff9422a5db0db426a943c837f06341d481bea3e7144c8f951d18412143482e91d109c94b9e1379472a5c72a1caaa8a96a5b7165c3398638a57b028c46d519b8a82466a954d19305d94a4e3da92f6a4fb15b431c4189831255ba938c49f284e12720cfc19f091213fa900c5bb23eb0ad481d5119896e0fe207cc03b2ca503ce07981dd01f142361dc815d104132e60f8839e9967142420a84e69943034c8fa93fe99371bcc1ae835f05b20e12273c54d23a2139a64ac26504d21c4a643c749299131e63da955c98db446487e47ab8f3e1eac3cb942520653186363872a98971bbc3964c3b89a2153a616c643183b1ef49bc9242981f15cc2bd82eb29b92bae18d838495b70464b2649f7aa025532476d3ef27412166307842c9073520c1004757844e088c1514607845658ec2eeced905fe379a2bec58f1e0d15be01a8235252602ea2adc5970c720ed62b9856b0bed0cfe2bc85710bed0cf62bf85710c710b3e2be856f0c710b36113960e84f33fbc4714249a3fe5174a374247877e0594a3e81ed8dde0d6a0f2d1b9039d06be41c8248800b321c1de83c1000a318465f8297052a32546598435185900164fb82ef03da312c41383bd077e00141c48c6d2542025c64d8035035e32e42ee93ab18f230ec12f822d1066201c9428ca0835f07b4002838918da025c6258035077e0ef49508c9b13ee0bbc4818833100e4d1c61d831b024231e49768ca0800b27dc0f68c4b077a0efc0028c6d2542025c64d8035035e0c6c2ee82cf187632e44198807268d06be1df83bd000a31b49508c9b078e07b46258097006a23b44fb82ef104e087460783b518f2097c116882b106620c4421887304f209fc15482a70c0e0b34123833f067a1f64999810b05da1a5c65c83ad035e07943c88757075d0b360f68c4b104e31e412f83bd077e2baa002c9f705de07b46258827059a001463c825f067608bc2ad8858800b0b344fb81ed18960f0400288f5059e00d40188c2d262a307414f80ff065232cc1638cb90c0a196cb2342cf93ee0bbc0f68c4b077e08d448192ef255232e2002c9f705de07b46258855211a156c2b18235000a0b4a166c9f705de07b462588271056210c42a82cd18f2423456d856305a60b3c004824104f10b3619d93c1000a0b32846c855108627dc17781ed211a09fc98a800906525a5c1694adb877a2bba4fbc9f703da312c97189f703da312c41383bf24e231e412f833b15b5315e131928e93ef07b462583bd077e31b496d809724020b9c01a8c3b0d060c5c973891283db27dc6368827077a0efc0f68c790676315c5b541ed93ee31b493e8c3b022207b4177832719721a2c4fb8c6d053a0a4c14d8c57196631849a88c2c83db49f461d89f718da0ef40f681f50536315c64381cf185a0bec0d88a8498af0a4c62b8c8693ef025c14e8cb3190e0ef41df92a1260627dc64d8cb9257a30ea976c3bd077e0b9419192ed19721a0cb325699877a0efc18d82e4ad2f1a2c65c5695aa8e1dda980c21f01261f32857c21d215d3f2e344847e8abf3b2c76783ff2c6d09f6049855f0ab615647e5827c8abf08c4980882b0abe210c13e56938b1e09bc803918d26514c069808230a20714641049102ad23066c109852303a55a3e37684b8ad1b1b2435c8586ad17084406381d4acff16e41f8408d8a4202320d1c1a32cfd597e01c965ead131d1cb39850294972abc525813916b55a1e2ce8638ad0b1d1c2c3841f0a055a0e0d2874f073d5a063769060ace70f2c2ce9672acff067c014567d8c96538ab0ed61d0b0d03160d280c48e8f1d1c3a58586a58b4b1411a567b97ea))) (q (ReplayFast.packedGroup 6 0xf5425084a31d9e13a424680130109064608484371da6154c07683fb086a3b340c8846d0882111c765804b08d20044009865f1cba0b1c968884b11060f5c2508ed109463b3c2749397284d197e21a8ecd021210dc769855308da111c76584490882018c0f580ed07f602c411f93a1110a20d452380450cbe11d614982bc88d310d47668109086e3b4c2a9819108da111c7658449088207ac07683fb08d24e8444287dd08ea197e08482c688ef099495a4475847e0a9415e935304c22f1a234c4351d9a042421b8ed30aa6064423684471d96012c22080ed07f63974234825504b64b442d2884b11060f62234c4351d9a042421b8ed30aa6064423684471d96397402581e908d20b1c11284351d9a111c765804b07861124220802d01da0fec1e5800518e20abc9688e971096087c04988830fb24cc41eb810b1daa00a42108ed109463b3c246856d2c661a64863872306b511a621a8ecd021210dc769855308da111c765844101da0fec25083d7110a0b1c42692d0832300b403180ed07f6001463884371da610d4766865b0cfe19c422a86811daa162c08a8ecb1da205ec72e90b3202a1be47f787af09d258220bdc5ad009209a42ef88eb11e223cc7e387e7106a484c03e9007067205f40bb8e0f1d72370c192837a822b19fc0768063079e1042076c4371da610d476681150b16064400880ad1d2e087c30284751da203b42a9817b1d960f0c1fe810908d211bc220865b08ee344c998888510fe1f3c43e883511ee23ac46f90070c56177c2ed8e0f0d4e09c476c93f31d7111de0768109010e06420bdc553088e042423440ed886a3b340c880a7015600640028c71086e3b4c10080ed1d96111ca08865f07ea12dc2b9842709de1ebc2a8868108cd03b623b8e5d0dce344c21a8ecd032202ac053800518e208040ab8ed1015a3a5c08a8c6b086e3b4c1e7817b0e063b642478ecf094603b20bdc3c304d201240168605043e162c808932902f623ac42187cf013250a499882a7055247da23bced1022a1b9c6898403086a3b340c880ab014e001463882010046008400c80110b1617241e584371da602c411f92f51d961bfc707847704e23ae49f9945506963b6475f85690aea0954381856520be0afc1608ecf1b86079423784e9091a06c455985512c4911de3738d13086a3b3497a8ecb00963b4408a8403005a11d42c584771096211444187e70fa64a349d7807c88ef045421a8ecd032202b474b8ed10dce344c97a8ecb00960f0c11f8403005a02ac053800518e2080423a8605043e008400c808f0b163f2c968933326622c0c12a8575110a21f4210816d091a003423b88de8dff4754b24933110863f2a373c4351d9a0644055800518e20044083911e8cbf111ca0b44758b5a16ac72e92f51d95064608a84751cba44546898269009200b421a8ecd086e3b4c99e8e970b5a162c6358c6f1da2100c0c886e70bbe178432f865d0e121bfc266807d0fbe210c7e392952426058c43088e512aa1ce483446e78322445468981151da2100c23a8e5d04d2012401684351d9a10dc769933d1d2e181410e8c6b11d623c44218fc70fce50a4909807d054e05f40bd86e712aa02620c8d1151a260454768840308ea39741348049005a10d476685ad0b16064476c87030bc223ac47888f30f9e1f9c41a928d00fa401c765817d02ee383c98e8eb920be370a0c8d1151a26045476884751cba10d476684371da64cf474b8191091e03b4223855f88d20b142334191886e3b4c24784371da63b4488a8d13086a3b3408a84751cba4cf474b80ed088e147c21440ed9d9e0f1c2018269009200b4049821d0b1631ac6378ecb0abe4a34a4982a7110a1f3c076884d0fba1fa400688eb252a484c97481910ffe4ca299ed3270c364ac49fe94271d964d4476782a51da20ff425194571f2f098c5e3c2931c1d11d621a8ecd25ea3b2c11f84371da64c9c08a800518e22f1c2b990a327fa10ac2a886810882112c23780e90212041c1008f971a261004025933108ea221442587e925a2592c12a827106963ae25e3c115086a3b3497a8ecb047e2f1c4258475222a344a23ac8830b560f0c2c584371da610d4766802d00964cc4946844109c23f842148e9709d2087c04990191d9e11d43ec4bc7847e10d476684371da64c9c968903b04ae4554023801b1a263f2c5e38e970c364ff49a84bc7886a3b3497a8ecb022a4cc4442883510fa00b420085ab078608942c584371da6087c0498605200e1f4446f8e0f0d062f1c99e847723fe123223bcecf247611d423b8bcea67b1a0c1e584e9083e3b3c2c386890b423b625e3c42909d23b3c91d8475178d3f2e21a8ecd088213847f08fcaa5a30a941578fcba8523a5a08ac4371da610d47668ed5022a370c9688e5d0b7619fc2fc856b0b364bbc70789051056210c4529333085a509c26f95f31f963b3a999c4351d9a0064056903b1d2e0a94a1453278c2e13bc21652f5888e17b2968c4351d9a4b4422592f501fa11aa968c1151b8610dc76984351d9a4b4476585b3009a4ccc220933d1d2e186c0569339284e137caf98ecf1da2128c99383dca6a30e7c65f533d9daa19fc21b8ed3022a370c01992d11d964ccc2208093086a3b3499e804d0b660f0c10e87d110fa0f6488a93511a254cf622495f309d24454af9810b088201342d9800518e2) (q (ReplayFast.packedGroup 6 0x13c405593fd267210a42b9856b1d2e11041ea88850f9e21344759429054a455472e93571d724ea4151413d81323b54076800b1a26102c76585ab07863b442c5811507f631ac0028c71086e3b4c21a8ecd09d24ce45e98e97024e087c049848f1db21c0c09e818b03e202ac9fe84290af61104248848d1b8612848ff803307aa2dd444288810f9e397442687f1117223ac026942909ae13742ed800d054e1ef40999219017504f600281150016344c63890b7086a3b3421b8ed309d24ce430f80b1020e046e042803d0545002e04c811501da001463884371da610d4766806300163b3c2748bd3024e10442238429084e02ac2bd95e30401045e30d80ad055e4ff499393508017026403180ed0822002c76c83c708e200b404c8ed501da0fec21b8ed3086a3b3495884471da23a5c03d821f012639741348049022e1f34af984951b85045e3ef882b00fa401c0bb8e0f0656370a005c3c708e2026476a858b01da0fec21a8ecd0d12002c76592b1088e3b4474b870300f639742d6826920d220fa03dc2792165002e34480991daa002c02585ab078e00b42c584351d9a137c99c8e97043e024c30288df104a21f43ec84732519002e04c8ed5009616ac34483c7005a162c07683fb18d631bc21a8ecd0236129c005933108823f8474b821f012618148349019104a1f7c27082a7232e1f6413488a3022e4ec403d400b8d120f1c2c588851102220c41a87d708fe002c4128605200e2f1c74b411ba6964a3204cc0ed07f610dc76984351d9a103c2048d131da23b2c02580990c3602b47f09339284e110426f8ecf09460f5c44087d72cc603b42078d131da2102476584351d9a10dc76980990c3602b4a138ecf027a370c7f0844107f6012c25183d7110a20d422a93272be23b64234832b1cba1aac7074099886e3b4c21a8ecd1d2e19fc04c80e9023605ec274956717a606b615e82c682f703b42048ecb1d2e046c72e85b30126087c1e1840f1a26012c0168ed107f6187c0588ecf09460f6c44287e9001a11dcaf98eb91b860644151411b813203a433f8093043e03b42048ecb0786103c689804b005a3b4408a800518e210dc76984351d9a046c4258849110622ac3f387d911ce042c0bd82b7035a137c27484ef1d9e11a42519662835b16ec33f84091d96103c689804b1da20fec0d6901528ca0064214842d088215ec1da83d700fe128c2468ece835b31c4002867f02f60adc15a85bb044a1024765840f1a26012c76883fb079609348ff81ad1fca0d5475c817d00fa09ac707859b0bee1bf41548011047a0bbc75f84232c3a1a0c35d8ed90b221d6c35644238c2e108c3d7855108d90aa61e59327085a00a47f3857b00864f920d6c20101564ff499383b520ca07b20bdc5bb1fae40ec00c805b00ae4c9c10084f127fa559c1da96430e4607b208dc09901d219fc37f40998c0a024c10f80ed08123b2c1e1840f1a26012c0168ed107f631ac21b8ed3086a3b3435387df0fc6210c3e780990f9a1fbca149295021602ec15283870352046c72e8fcb0b763f5c0bd83d723fe537425186f30dce3b3a08dd3a120260a9c1549197094a128c8fb889d035a046a0bdc115000a31c421b8ed3086a3b342dd8fe5266605ec81d46a78cfe03b42048ecb081e344c025802d1da204541fd800518e210dc76984351d9a01ec03c817d02ee3ae46e181911c1e098472e8fe50d4e0ed49fe820100ae4802353c0ed081e344c76884091d96012c01683fb00f205f475c867f00f605dc6e181911c1e098472e85bb20663b6439186a7108620ac4818ebe8d4f16ec33f8c71086e3b4c21a8ecd25a24ccc7eb93272c86112481e41918b36417a0bdc057040213c40d34115886a3b3408484371da6154c0c8817b1cba017c76580531a260454236844900324c9c076841108d21ce4353875b1d7d1ce60c8817b1cba014c02f81091d96344c08a88430dff4b4416346e789d21232353c4351d9a10dc769819100324c9c0bd8e5d00be3b2c0298d13022a04242a9846d089211a42c886a5005a003c0028c711056242c75f89031c1e166c863823d0dfa419417783310d5a1a242488ece88d300146388ed925de3f9c863417b821210dc769855301da0fec21a8ecd08d23b2c2058409088e344c7688ed508da00b42c5865b02f511a611f81910032042421b8ed30aa607ac0f480ed07f610d476683cf00c2103c7688ed508d222143ee865f0892115416382a5057a3e5c9a9465f88da10a421594ff0cb61a0427486010cbe3b3a234d0132742128c22093091d9d064607681911a26102c76584691cba01342078ed50b5604241fd86a7088211541ec88850fba0214163803d054a383c13193528d4f11a472e80ed0322344c2078ed508163b2c7688109086e3b4c2a983fb086a3b347f0846d1d2e196c33886810c0a197c76784e908520044042465f8b56162c0028c710aca128c76c90132c5e21fc3e788f711d618ac66185db0ea6098c13386fd1c1e3ae4193907888d30424076800518e210dc76984351d9a11a4163903b08aa1a042b990a309de109a234c1911a2603b42058ecb081e3b542d5858b07863b4408484371da6154c1fd84351d9a0a9415792d11d2e212c42288430c0a406444187d3105623d43418469088211b432d862b0bb61a9c37e87091db23ae49f483851c1e0bbc86e44698b56) (ReplayFast.packedGroup 6 0x254a7d0c3cd1b3318a44c54953879a25ec4a9875b0c3e0b3c4c3845512e6480c7d08d8892cf25ec16789870f6e24ec107854d11ae3eec27e895f01a2259a4a1c3cd128625ee16789871256251c283850b2569259e05880f492a70f34495894709fa257c4b38527130618a44c58953127611744bb8463a952118a4a9c3cd1256251c4b386291316149c4c182cf130e1edc27e895f0796083c2a688d1113246644bb906903e607ac22a89732406254c0e784951b31254e16789871256251c4b38527130613f44af87b7041e15344688899233225dc1e68629131611544b980d1016251ac039895292cf0f344a1c61f059e261c3db84fd12be4d5c0588943243a24ea4a1c92b018e251a1e6c753059e261c28a903d13161edc495894723aa118c46983cd11d204c40a887650ec2250c4b39505061225ea231c2cf130e14543db94ab0a9a480c107897308c624ea1e6c2cf130e14543db91d5079a234c47494cb0ec1487606890ad841e48742a6503d859e261c81e850709fa257c32195d7128525ee9cd90ad12f540f61678987207a08344a1503d859e261c4958947207a260c28584fd12be4806321911a859f24ac4a3852d1256251c3a992ef13160b3c314892b128e48044c1850f1ee147561e583cd0e6a4752984c4d3128524ae3a9892b0cf60b3a495c92b27524ebc984845d13154ebe4c382090f6e146c27e895f07960f344bb854d11a2234c44c904511d246648cb8983018a25bc0df843523a14ea6495898704121edc28d81a90ea6009400b83cb079a24ec06589290a9a14cc46980c5208a4ba44b753099256261c10487b70a3606a43a983cb079a18a482e88d311d247444b780c50a663dc2495c4fd12be0f2c1e6892b075225bc062930912ee11644c5903108b624ea984c9830a3613f44af8415265a415a495c92b131611644bb81a9004a005c1e584651276032c05c89292612105428f8982925713f44af9031127624ac22d8976925713f44af9031127618a432187b50a360f2c1e69143130603144b78c79125a24ac45088fb22c21984230897307fa3daa27ec2bf09f94d5e1e58928a21b1ee488653539f76235c2a6534ba1e21532886c0d30c8217548865345869a096a8b8c20f223535b60af84c722e135966b2826f1ad94cfe73385bf0ebe33e299ec7b90baa4e62999c3cb079a4d12986c6412b0146ae8a591ab121d4c261e58d92a5eb009400b80cb25df1f2489152e9817206fa4b5c3c9079a1b8436f896b247625ea85cd0b90a914b962928992a5a319ec49444fd858213f295ad03d13054aae16a832ea40713444a152018a4640f2871c98f099e563227ec4fd12a542b637694be89fb42b427e90e31316264c16786291a8547f63fd80f2a3a30ea492f44fda3a20f2c1e691fd13061d0c27e852108d947f649d90e3131647444bb864101a647f44c387c3082a452c45187fd01ee081c80e8946a3fb083c3de80f71f761fec46b890721fa199c28385d5131e1b14a7951f781723efa8e8c65723a147564b78733018a260a8e8c3c907960394228511f83e207a40e950e39276250c0378952a1bb07ac15e506987920f2c3258450a07b066c8fe50199ede34fc2008f4a9abf03946af5011862638427f2c6ef06b2438ca6e4fcb8be659b27cbc62922353e3ea1c8e3c9da70dd45214ecb86f2527274bc7710ed61eba661ccc309aa133c5134cc396b6134c5114c6b888e4cfa5e3c2d507092dd60d0952a963f146410491529567170437692aa948f2b548b08af4827b58ec09e495586ca2bb247ac37b27220d7a472c59d0e4922ae305860d0f5d2276a7d94ac90d30dcc56f484b8df253ba424d5552241211618683051e7520fe19483848fff1bbc92747f18f7e1cb2365c6cb0b451fbe2b592e48fd328fcae68bba8fc7059c21147df814a029c30e47dd8dda54723e6c7a50f2e1cb23c1d5b11c7a162c71d46c38d6e1b0c2c347399f1e3e2a37fca43074e28ba373c3ab17151ab6242849c8d572c5c58f46a782ce12f232fc5c10dda0fe22b1c56305a5181e3818e8a89bb14cc274849c894f549c29944a587920f94a578586891700f4042447f87920f940b384bd0916161a23bc16d07f105ce34a9672821b05cc08693d888e70e24986827e88d31dccb4344238dda12f21edc18f23a10e8e104850d0a990d5628b911a8553131c51042a7ad1a589213cc5d70f7a1344b10417b841e527a0b1c6f9293504f63038e3e82370a243a683a2822f0e9c165920310d2058a08ac32706423fea076c17d25d102660248476801705ec08d80ed0016344c2058ecb1da204f476784a301323b542d583fb086a3b34215844107aa221441a81171cba045401e8e0f04c61e0a08bc0ed0016344c21a8ecd023610ac22b84371da6187c058811721620a8a08dc0ed07f6002c6898ed101323b542058ecb027a3b3c25185ab086a3b342b9861b1d2e046c26f82791cba455415294291096220c45583db000e11ea13cc4351d9a046c212841f01da0fec0058d131da2026476a840b1d9610dc76981070a3e197a08dc4351d9a046c214817b8022045600281150016344c638817b216e4dd208dc4351d9a186c00281150016344c638817b216e03b430f80b108ae046a0bdc0ed07f6002c6898ed101323b542c5840b1d9604f476785651db2128c2d584371da610d4766861f0162))))) (q (q (q (ReplayFast.packedGroup 6 0xb142b88579129535a62318f3d2856088c2b8857f044e26444c287b70a2a48741518d6922af0b34152867b058d3cf60778463132225144b689850a2a26443db8735129e0b341528223044a089c90e82a30c3e497c496887722ae25fc0cd85271cee38acb458263058e19d479e521d859a02c4063921d127135a616286388ecb05441c240ef88c603bc0c6896c81df118c0d4942b132203bc6b4892d130a1d9482288d324191d96111822712da261439a87b72482524c3b24d6991b22644077920d130903be4c88463035250ac077894f044615c41128579044e520c19e82a301fe33e44a5c4610bf103be0d4942b01de252c162881b8446089411380892a7633e433a82a281df206c6b4851b01de253a6b4c223044e02c4a4d82a290370b1498440ef837e206c7dd81a9059a088c11282c5127254ec06880ef1ade09846b44463844e088c23182a30452089c1cd8199293b008c00a88daa93715c42bf863901720b1449c44638ae215fc23150e78d1e439c94d54938c3e02c41514089803a0054044548d8c720a8aa41c2230ae215fc113863912bb54ec15142cd92ba0afc166547d84ca37e2a39c67f0bed50f62ea86668eaf1b1439542cd8eae2574166846d058225728f0c18d1ead474e4c2893f098e25e2669ccd31ab94376366837a9237474c48d475792ba0b0415f85710afe1d5c14f863926c243744a280b9127143761668975044e15c42bf8639129e1f0c112857923c250f4a398d6520661de42ab879f21b93596111822519973594aab8ccaa8e715c42bf852b0c7150f600e80150109478630f801d002a0214111822519c217244c48663120e1fec49c894501a6081c07a4757857e1d5ca9d93612a764784296821303a607cca1e51e1842614f41e085710af207340e091e1132251cc92485f6a8e7088c112933f129d51ae0fc82bca8af492c1c2544f8e6a143c20a9156859b039432b82cca87b0b343cb9122a35710548d5528f82ee4a3a044c45f0111509e09c806f03093b0e7a08e2b06023b0aa08c7430ef13b1e11485710af23b1476386750bed4fc6105806f02fd4f961148227219d47c632882bca34b449c39586ef06f522be102838f0a3221ac8f888d902f246920c4c01703110f461e88899115e11143c5944e85431b14298877d02a255841bc82a110f2436c19a53c18cae53fa9d8c0170d8a1e74b0f93f0a75f09a41378df8a753028c8ae539b8b5a163c13185e0a6af1bac2e3534b811200e496850af8a6616126a6c0170e921d342f34d159a2a346c3478d4c8b6716cc857533387522d5a994c209040e275a984c20712714c0e111822725eb19ec15147658a321d92977c5970c714b9669584011e4d4aee2008efca24f1f1495d48658f7e449a1bbc86506ed4ad63df957890cb219441652038f3e1de28eac6ef06b946963db854aa1e71d1485e50f18f3a1de2871cf6f1b3610cc7ac50d59ef23d7421a8d9ea0d3500c7945057a91a01f27eacfd5265140f609c95889f4b229448595a29f4343ccaf34d9986de0dd45aa4cb9841e43c24c9c2d50659263e4508877082a57d48a240f18fe603c24c5c3a921a9261eaa288d290af1a3c42b447da11e128c08c868f2cb611f24c1c46708de25ee06d845092ef034c107934a92e71904a1d496f83d207c4912496b817250024b3c41520ad182604a860904fd257e10391f092a700d498149478dde49324a1c1f70f5d24ee377835884973f1c125485782320b4e1c482d310ae41ea495c1990735226e0068891083913f624a8dde88c719ec31c445d9ed63d5421a8d9687973d9c7aa84331b2d0f2624a968a84fb00d413e43a385aa0d641ab879d19710b3e3df9576849716cc12540258f3a1dda00bc025130e226c4a382090746480c27e895f0a2e1524468889908c6260c8cc8977059e0f2400b80db0796114431d845d131600944c3889b128e082487183a2859f0b3c4c98017079200944c383a32406226c4a382090a2e1524468889909fa257c2318983233225dc06d83cb08a211744c5879f0c763e9436287770c3e33b2231c2cf08c6264a44dc4fd12be0eec1e48017125625dc22e898b0c8600944c387bd07960b3c4c994a1130614241d192030a8e234429a80db08a2226c4b7873d11c225ac4c7879f29c924ae1678993002e24ac4b7889b8a62226a495c4fd12be0f2c16789932942260c012898711831424a53489b83325a2a1d1c01712e6115c16789930746260c231c52526650e8e0128977130e0b3c4c984fd12be142420a9199294e226c44c896f118223441d18947234a09d4afd43a3921e1e041d14025802e0b3c8eb8992802f13f416382cf132613f44af893b01a2005c2838025130e083c231897708aa25cc901854911ae3eec2988947017203d2231c93b004a261c10780170a0e0b3c4c987c109fa257c31a846313064664a53889912de23443a2854d0eee1eec362898e88c70b3c9724025802e0b3c2958992802f005c33d9356802f0b3c4c9893b004a005c06586350a621df435286c50da64bd44c3898f12d60b3c4c983cb2942260c10785090f764c242a688d5122e541c38742cf9256251c4a18527059d0f3610780f4859f0f34167846312ee11746cc4463879a36644c184fd08c6257a167c98312f60b3c4c387b709fa257c49d820f0a9a234444c8953233225da4a9cfa112ce) (q (ReplayFast.packedGroup 6 0x56aa618ccb71862326265bc43108664f3c65b4c31a6ce30c2919c04b276d4876344868b193e4e3c6384c318a7e150c8278cb7086e30c2078c20b01e1482e136826b28f1474e9ae89f8a133004484c51c18072477a425c84b237351748ff4a5397ce29642628a5297cf131c5f344738d1616443ad86050d66242c421885508e53f5694682711fa946c69af82ec9cff39fc0b384baa34b166439093faa30714542878b62a2ff190c2f2517b862e36fa8b1c7b50c5249928abc6ed0e514466103851b25d125ae28b896aa203120425d50d1a65a1eb285cc48902921262848c05d281d41ae2f885eb0b0d207605c881ca07f06943a794d2890f1af42438496a02f145482e4fb9a57210b430b877a8be717cc8d24fb781c600a27cbc0c328693e0e06480c112d93cce24092170a4a5362798c18f0412139a763c20f220139fe25c91ff0de20ba273ed2f307b139de2bc85bb0b720184014498f8a1e19044c74e738f6a18a490540f181a6057c03883d101e139c628f855703d2485a2f2c5151f2d178e2dd822512ad15662f285590bc51b0e017930e8b7b16f4b0b4017802e1b0a72dc0172a8d0a9e00b82a681f3005c07c4e55802e5a326f5c0172d1136e600b965e9b1b005cb4a4d8b802e5a123a3c0170e8d068e00b81a283cb005c0f24d6f802e58b26b4c0172371359600b960a9a1b005cb0f4d07802e57f267ac0172c4d338e00b91629877005cb2245ef802e17ba2f3c0170bcd266600b91c08ca7005c329464f802e193a4cac0172825264600b917a81af005c06b4989802e48ca4c2c017212102fe00b80be8c67005c3194647802e191a3bfc0170efd211e00b884692ff005c8354979802e405a4bac017207d25c600b8fb692db005c7dc4029802e00a22c3c0170b0d25a628786410c521ed4399898f125a1d824b3c6ef28c5256e9b68b5492b31a74275848c92af005c7f386192d19253e21a8e7e929709846a049439bde33d4671493f9a1a4d3a49cc1f512850b2e2b682ca8fd71ed48bf47ad8a1e259a3d5c20d18751e163d687aa84f3083413c457f8e863e0a2bbc5c12231118e374961a871b0484b4c438b802e0a941668576837b0ea40de435584124342165c57529e109de104949882b708840ad424386da46c210cc1952a6902260719538803b35640bb8dea802b02241aa8531002e09dc10c808906aa090c22c895b0b0615e42b8857f0f8218d4817961d04460b1400a801d044a19fc22a934b19f109de04482190f820d5431a902f058a25fc49c85090446089c10c80890c6a0a8c2318355059a08a411280d1041e0e344a78163071609044b4424386aa0224011857f08565284121897f08c60b3446089748487088c10c80890c6a0b141aa857f004610aca508015044a09dc12189592482266213bc219002a088c112895724822652121c35501121054298801528063cc210cc94f01120d544c887852942031c16580e908c600540d482cd0b0608a40138223044a089c10c8e551cb637cc6b78e7104ee00d405d87eb10aa090c0b1893f091a0cfc7398adb08660bfc1808e771b7212549d94243859625a210cc01504463894166824306aa26440638223044e0a8c30f80890f0a528416580e908c600540d485830452009c10c822504c625a40b1893f091a0cfc7638f331d3e36341e3811904ee00d4970493f86aa022411482250dde0d7c2988faa8597118c166893f04ee2644074801506aa06a40448229044608942bc80c7129e090472d8df31ade0b2c2b7858f0b2a39e481a8e7c927f00541668225044e3954120894e8a5f3b5c077c00b1af1005600a82c5129e03bc4c48355018e041c04487852942088c11382a30c3e0b341128643127e14bc4a584610b7e35944b884330bae3d6249fc98512fe142488d4785802e02241aa85830ae215fc2bc8fa72c3a14a4b4540ef86aa02249b080ee802b00544a7438d83260e344bc89850a6a0b341dd893f23a6057c85c438d81121f0480e8354802b24e404489910f820d541668223044e00544b482410c6a0a8c817897f07164d844c2438b81620b34068820f0a1203d490e87f30f0a412c4914015845208940b189790a7225b4166893901a2118c1aa80890776007400a893f010a082c037815f07161f6c405818726c2474a1c5c229044e0e341c58d06931b14c48cf496d927e0d84114822506d20dd44b4893b1319118e11482270112433c4b64355859a0a94231808923ae0d524c8c2cd054a0b1a4aec7c323050d564c2808912ba187c31a835492bb088c113949d05452516369938c86ab0b344a2898904120d5240dc30124f10d56321835488c70b1c1138089044618d44ae40ef930a083449f4089929e118c04480ef059a0a946b482c7132225fc49c850f082a25d48ab942b128a54ec40d85330172362a8abc2cd054a0b1c111822708b226143db91569ad30b146b45157a2ae48741514f3d886234fa044c2230046089c00a894f132235a433d80890546236c4c287b70a2a48726b4c2cd054a088c2b8857f044e0b1c31c8465820a0a8a044c22300460894113801508ca022433d867f0546236c291933e81df118c16682a5044608940778d69129e26444a2896d1e7a0b1c0449303053e4c24291867f267d4c26166897f0a1e1164a538974a483022433f8cf89e7b088c2b8857f044e031c162948c9297) (ReplayFast.packedGroup 6 0x3f9a29ec0992041106e04c8fe2881b02647ee43d381321eba100c09904010d9e04c9633288d0b0e67a8728846702640e08fe283ef026484883f483df00d40198dae8357043c0d58142828b04c48ed40ed89a6296a04ccca501da02641fd911481db05140fb879901da1e9c2a0853d028a2f5439280990e5207bc1bc910f18b64bc4045854326c6324c29f8bd116f62c242518241193e2cec24682c303fb15d42b685f883ef15045ad41ef86ce30420a2c1450a7a150c5d1814501da32f490e809906ce1e6429e87a70a7e150c207840b19621c94649858d0e06266c0f78bff0c02106c2138c9883df0f0c358890b122220a445d83d309ad051607680990f321e9c0a2840f0e49051604c840f01da32f490e83670a82150c658858d0e061ac448687d3260605145f38a58828b03b465e8cb10e06026429e8541028a041c4f341458132018c61880d31d8d03b604c853d0a8232940768bd5081e150429e809903de32940768bd507f64fa46278c311952125461f8037091e327c0898367196205149dc858f04c632dc119928b26da20ac266831d114a4a1c63840ed986232a40f78495187e1c8407641ef994a31f429e854103de2f540fb8cb1028a099c35541f7881e02620f7c6cd186232a42478c9f01320d9c3cc853d0a821e9c2a193d116aa1cb42068c93094628945af84d1081e2d62076ccb1186e4ee40a2809906ce1e643d386fd0e5a32dc9f48c4e813330840f78099194a05f447a8cbd03de304c1b3859524b222dc9194099994a30c4654848f03de304c135803111ea50ac1b38c9f013230fc3f288052509026604c80ed276d07be6528c2118fa07dc0fe8a6b0f4230a40fb854103de312453041ef83ee07ba624c177187d1e8663e81fd03ee31240f7c1ef189e30c4654853d0a8232f424786ab04c21e82624c1f714d614f42a08c4914ba05dc6148c3e9893134c2a08a3898530ca465e4a6b86ce14f42a0895a83fb31f40fb83670a7a15040fe895a8f43327c25193b683fb31f40f78c4f11ea0d9c01881fd19624ee4381826f14d507f661481f702a20c6c29e86a5186232a43d081fd0f321e9c29f838306be16ec9798c76986b0abc1514c29a9961a940f78c31195212449c78334984715b42fb4c198062244a0fbc6fd06ce07dc3908c13006232f490e8912982707bc62741f791ea07bc3cc87a70e4a31240bb81f7189d30465ac8a2296b72e4c2638a3496b30d9c29e854116b2131c5ad48f58a7a150c1fd8403256632c245bc03104c2495a0fbc3671962051461a93de83df23d463e87a711ea1e6445b872903fa07bc1ae891883df23d445b81ef03ee166c3d387990e5219fc86341f78f4e1e643948cb1272609c463f8175142d07be45b88f503fa1e643d3872918460a6c9b48c1106ce22dc614870716aa07bc0fb831f1826073c60c81790362280245bcc2111ea31f46188ca9091e327c6188ca9092a4f3c6298c31195212541b38c3f194a05d49428801100622943f088b701324edc8478a4927a20c8463848f5853a07f463387a10f3207dc3d38c8b0e4a0c9c0a293f3047e004c646839f11e932363d081f727f1322e0fe8c670f4207dc3d38c8b064e05149f98381047e004c9fc835e99174c246188ca90f421e6429e81ef03ee14fc3bb829b27793216863835e98cf319c1939309186232a43d087990a7a07bc0fb853f0536073c14e8c7698cf166c9848c3119521e843cc853d03de07dc29f823d001e004c020829d0526073c1d08c670e4231de3bb853298cf319c8a882c1218d319e0fe85410f4e14fc633838106be31a682a849c98cf07f43d393912715314e99683fb186e32c49708c92988f4f4c8094c3787f64ae261ad00d186930ce99b85e086cf30cc1b38c311952125461f8c4f0622322a619ccbd1866322a61ac0310092098403e4c3386ce0c4c627436786ce30d463843678f4207dc14983a106ce32f417785a118850d9e1b3831519150d9e1b39309187d0d9e1b382ef1866321463b8313062a311c61b90eb272530ce1b38c3518ce07f43d38c53028a08fc1ae8fad18660d9c61a8c670d2e0bbc3d381fd18a6051411f835d18d20b9a629d42b18660d9c61a8c6705de314c634c7a103ee4fda629c599188749fc9c84c3586ce322c17e82fb05f231246218c53186a50b2624cc311952125461f49a58e420e124d1c3ff231d26864d189a1098a269261cc00f23f130d6642819118a50d9e6248c8d06560d9c17a82f118710d9e1778c4906ce166c11e8013191a1e840fb829307424e441958c69060e30d2646cc4905de0d9c646830f061243ac61c4c8d98920d9c17790eb18860c1c646436798924e4c187830706ce0514646436786c21e9c0fe823f06ba1e64396836698930d84619942b2882314c1848c48a8830c341828c8ca85730c424a8ca8a827437c12d540f8d9a08f29e7cc3f005e3082619cc33279e30dc1828c38a79f0c2c1888c769867311c619830718914f360839440a31f128c809918f250d4ece162808aa6cf19d42fe535d8d9a1ca29a5caf306de28d2996d32d19494cee01d8154a65b0ffc610530f8b7617e2984c19128594c0e9dc933aa1cf0e2487352f38cea42aa974c72104354b862a085432cfd4ae69e685410a863294649840326c63082809c4a3202549e601a8912a4cb165418095a8a48300842464cb7806e))) (q (ReplayFast.packedGroup 6 0x34726f9ce791c2e37cc1338e2c9cf3575c136825f1cf134b669983fd1a593c3e82d8d1e9a43386c787826f1a41583e135825f19f9582e11f82570f33209c3cc55fba82e57eaa5ad45d0b7252d41fb55fd8b7a4e12afdd45d248e0fc28dcd1b902c55416a828a34abf33c9cafacd2b04d239b2af8ce6104d2347aaf3d01321a5578e16e82e106f5575e72f82631ded574600a81d503ae00ec6b441a3834613faae6c1f1015e25c2ad8c5090a2e29e2ad5d48b15ed2b9628a8ae4ab530e840ce8cbd0739568e1df897100520804094835eab1b0e0c176832cab130cd487482ec96ef2c041b48b76aaff348cabecf1304de3872abcd04b2aed511ea238afaa0cb1e9c83255778482444253dcb190a2229ea572c51b14f52b8e56e8ae315ce2b4c4608ae489831304b1e8586aa8f3664aa383711481551eaa38b54a4c3059c930556f8b0e4ace37a92b2aabb398470c82631e0d555e133826d1be9551e1ba8a20aa8b0ef4100553b802a005c3bb4077806201da41bc2690b5a20dc909553986ba0d7c18c8384aa6b1034093849caa5715cc1fc4bc786ba2f1c1af552792e20e0aa8ec3751549541e1f38028a73f134c9cf550586ea2e6a737c04b009239baa7dc3bf0b0e27bc48694dc8b670f0c2d9484b877e1be4425861907a53f963668fe4a9e7534c6c34b09961228342638b04a9e34244b20899aa9b31be40b694d8a9df4134a1a54d986ba0c640b154d3886a3c7a73dce7b1a6a09a47a154cb882a1382a64c24917a9531e2f683f1282e491aa60c1630bda47faa5fce4704e233aaa56c959093952a62db86faa943474c501549f80c235a2a4ec7c10eed526e376816ea93328f4abf8bbca927133c520548d93de0d6aa41c18d06a933965098ce5142151e64f7835ea8bf185c228544b8c3a161a930c485097516062c0847f24c1511e50584c715ed51063a6874920d550b63dc871298131eec3d98c08a85716644f386d6a84b413c30e5409814611429fcc9e7144a1272568cad10a32142c56353f78f4a1e5c39453d38b7258f2970c3bd07a614f497053d18f5207ec25f53cf829600a2537c79d14dd2f6e67a872494df18744f74a6997b629bc52684cf14d14ef60928cbca7731d3ca2f53b791561d429c9c5c70b0d4e3e4f39214a717279c83c538581320fda9b6cc3704a94da610881d0a6c727bc1e953459c46382c1818daea56b1bbc1bc92b4a65b1efc49353098f32096a981cd911b36100466852f3869a0f4a978c21707060d2c1004e7f83b239fa472c79d11ca4b9295cd2b9177d4b9630692e18e92161a8cdd19b0dea161a95cca43098e2ec2959c3e50b8d4aa6106899e9fab1c147ea528b878216f48294da99b421c246d44de99bd2337c0bc8d528e732fdc39c4d7f9afe1c0c6c143f58b7a0fd266ecde319ba10046ec49ef8dee1bcc2c349a193de2682942c74724ff068c281525d854a0b3432a86511caa525a92cc61707a51eaea6387aaa4af1c6438f83d2a46724347d74b5b96b62e5a8d7c01512ea443a66dccdb02fa46ba638c05d18e13d1605280e69df73bec9198f450e0e3cda919c7050e123cea90ec4472099481e9c28142a3f73dd4a258d42a3f333d439351dfa5ca3c7277dcefb1dee1c0c77951dd8aee10428edd10f0f3a4ad28e1cfe108b947062e193449bd305f40ba8de899b7336c0bc8d2ea35f05d46e951959a3a55f47795193847e209c48683531156161a8c7c3790e55443e36391038f7e1dda85bc25b1ad225c410050a383e607ac0e950918f3a1e4c393508f839607141004d019a020e1283bc2db005141960b78200a0433bec18b8dc885c70b8c2c3501399ea1502806c76d13cd38be0098cbc9b1f1c0c6c74787861e38ba255d35b0e56167467a4103824200a207dc10301f60802254c8d511a222c445f84a909561e1c0ef84e4a00707cc0fc812e9f874e4417381651f851dd64ba87749fd33fa492e4cc399862d527f3c01f0a813f8e05780289fbb0a2430e4c8b99164a82125c33904953f6e83b8a3e9f8747541ae85b70be93a5eb2c84d69b6b39541614d4d9a9a132c2618a3c9a9b28e457b8b2f175a09e45d54ce58986131c5064cd987260a8a65ec90d05d132de3cd87a90e5132c65998ba32ba22dc2654c66f29c532969718c050a322d5a64fc1b725c532663a3850287330e641484c93877a35341e94c8da05a322e8a0905498ff0b142fe4c7d834231de0ce802898e312dc8ee4c67815610b262dc597253d314e903920c81db13140764c4f8f2a155a624c985187f0e2c15e4c3780b6015c1004c31825a1a849924c298b1a3f0a610d24702ca1232609c30323853046054820097ff1cd41d4910297cf1bb43964bd197a22f9c0be81771b5d2f9e672817919b12f466da8cea813302648484b7b8132477a5afc0992381178e04c85e28b7b02642de49578132255a5acc0992c71227604c889c915702644554b3b81323a5a41cc099107129ae04c92a8848f026412344c181321302530c0992811296e04c961494b30264a7d4a25813258ca4f3c0992c5d266e04c961892ff0264afc49278132590a488c09928491cbe04c872e921b02648c948f581323f6a414c09923f5049e04c81268fcb02648d747af813246523d3c099216d1e8604c89268f330264851477f8132400a358c0990efd150e04c90648a8302644bf453f8132) (q (ReplayFast.packedGroup 6 0x49e63459278ae473b447af8f5510ae3a9256dcebf15b63c82b90d6cd04695c7e7d985bcae3b5a1cb8dc7cb11555c6636a8586898b28e42628a40ac8307c4b20571783d24892276c49f09da1272b8ac48120c95c4e106917eae235bcc14857078d9a127ab70c499093e1614646902d0e9e5c1ab6fc7a514dd43b62b490ecac870baca6f8a60a29703548a54125824a590a9b4d2b312e9312e3e38c4a9ac70e141bd87c715231bbc3924a89951a2a4c54495f71521205e40b8a128e4f1ea43cd87269413066c5044817902e27ca5b3d6f31ca92d86b7096de9413149c9b4437395c20dcc50649c5add23c0a40bca071412205c50c495586de25524e0cd631bca10d46ed499d938a267426389c094532d9c51484c716c15c3e12793569867163c619570da72e5af2b85cf591eea10d46cd56fb91565beab84c613084d5c1e96496ef08925b5a9cbc49d093e49c42749396ac23548c34b954582520494aa282e696bb2d54b088ae10baa2d72b08c5d92c2113b6276848cae0b184c2165703a0924274917570188d21dcc3f7545f893e14ac7628dd49f3f00ec042804f00a238cc99d90c5002a0dec96486ef28b63e7c36486b90c9e38b4a2f92569f3f01fc2d194970e4a4d5c2288f9f092e1a84246841f29790d8e1b7836314555bfe3df8726adfb00f486c913b0b421caab7dc6c52d0d4966a6f89e68c27184c92c56f98fde5a1a9cdc21121d14cde9cd858f266d4d2e9a58b4890d3551c505886915fd4cb6996837aadef249c98456f582464ceaab9c1212ae55bce30c861524ad5bc6a4b87c70e565b1c493837aaddf4b2492b56ed8a62125ab5cc3bf0dde22aa459c569116519a638f96b8898319a42604fa99f5235f2b74d6e91e0d5bae2969560a3f318dc8fc56e987fa3bf2b73ce89129f253c6b856e58d962f6ab71d6cf25dd5b862ec932f17815b7e9978afca313111c8c49430adbb1f1c39256db8f7e1de29b1c3bf26c55b6678387031e15118e2318e5aadaf53fc21584290e96495ab6ac63113de5b4e00f8b3a991f0e4c64782eca4fb0a1493e56d195fa519c5e056cf8ae615ac2fc54719ef23b5ca38881aad9b00d401b8d62ad9738ec76a881b1eed5b260cc847ead8f1e743c98724ad8b4ce4b418cbe984715d461156c3a95a150a699c21103ae073c0fa8b3b1a655b0618d849e9c5b00540428e2d0b0d5afe00a96732d7b357c23655d78f7e575a8b9c64322e55aee32095eeaa0b5414579532f8bae174c57f527d849e161a854c9ef19c53b162bd927c9c67004c8544dd5893e127428f848c9b8f375418882f91b8d375676282ff1ba929267a68f691daa3aa47b08a49265e24526b5ce331c7210cc6b556b98e3222ac72a56b7893a0cd409691b109195ad616a839cad67426401d808519c62baca2d564183d2073a568c54515a1324e3e28c929e631434798447385fa11caa2bc15128ad15961fe856483cb00540f2477f8f2a1dfa9dec1fb277906ae01981aa9ce7143c73953e58d2e46c2243c525090d42e629390b883134f940c442cb8af60b2a601c043180546963a4964098131ee460447dd863a46920b3c1670fb915de02e8576ad6300542c34799847e1e6244dc3c5113506be10e81aea47b1ee491e56af820e391a2b2c58d0ac944763dc911ca8c7145c9c1497f8df2518a305c60b12fd26661148998931353444c456ad839607145af55398706426400a803d2162549ca9c56ab86ea276ab54c3110626373ab53c0e72b450b8e0ce82e2ad4b4d7c82a56a3a5420a24a5e4647802a191ab50c33325421272b4fc49d093e149c246520f831a483ab31d663177d384e18982fd1c255a761b78b50ad3728f45a8836f15f55a661b78a42ad2f2cbc9ce8b36ad2b0d6ca688970accb599457d5495a92a2c02b46cb7f07522e72a46d48d044a0d5a8bbc43922ee1532b44ca3502722a6247cc8f90c55545ea8b8aa4a92b2b9457d8aef292a29d2b42c427085215cc00c903aaccb28f41ba8bbcacc72d441d58aa0acbf14cc276849cacb714142488c9899c753446715659947628bc51e8a1b118228dab29cb25168a2d3c5a888c1169559361ff8efcac9330e424e5645a026005c65b42e3802a0b8c1d0564382520802b20c2dd073916ce34585b2ac772b2453d4e2f9c5e08f2b1cc01501ad2dde5bb8a42ac672a845a883a5170958be16d839aabc7578c1ce4dd39b8a374c71482ff1d8158b651e84cb1755589e4ff84cb1585588629984910e8e1a8aa98d53116a90b8e14482e3073d55562798532a6674ccc5a246e7aaaa1b9aa49cb570f5a2d3aa40c96d09793dee7c28e451ef64b9c6a7544b8422149c0ea46478c8e512a882d481292628d25bec515220909065798b2b04822db259fcb3f04822df223fc0a90521009e013847eac3f12640938584a95b52b424f561d89d61272b0dc5150a2e2a9a882c7b7220a52aa4c3c7b7130e1532b0cc2c9071d466e8cd83d2ac2f33d4aff56158f821dea3bfc2250f3a27bc3bf55d799ea2f6c3b383d2ab8b02ac21440c3986e40ea05ec0bd018600a2699c19b1a655276a2e8ce08c67118c36295ff0f3a1bac319949ca76f1d14a4e53af8f3e1dea77bc349066939e60a3814d0051391eae293af1d1e09847234e2d80a64d5a699c1f5127206649db4ce79cf2339c716826b1a65339e136827119cd39e677b8e1704de) (ReplayFast.packedGroup 6 0x1754527545b8b3217daa05d06b27b7185430c853ea7ab47fc51153cf824a0bb298cc1a7013144361c981a69c4301bc105910c8d6b3c64693826f1c411abe35a855d0d5d419e8338d1ea53b03cc8b693f0a4bb4f6c09f4d8582a64f3a6bfcd7f1b0946361358d50a20b055c9294a0796aa2b9c2698a0692ab2554505436386c628841b48b42a1875a7451e4ea3ac1e3a8a852c64328c541be7358e22a0cb30dc8a84d99a2a2006c6074a2391c6519403f437386e636645278371144540867f788e3097212ec2e194649f3f1bbc9ad4f1184920954a2e825702d658f276ec6432b010dce1b98b0c9d4f16e42fc4ea3a8fa33aa749c129074121164228e290612392a716d0211c2d386e70d8ef306263c4270fc12505d538269af90269b774414a4c4d93888e3d2224dccbd03b2048424d46a394d60bb42b6954c88770a349f4843b020e1a8a6bad5ed2a1a17545244c9bac3630125c7c49d09d2127a519ca33171e2e362638b8c95b751041ce4a49954a2e241d48bc492ef54b463b839a922b2e741d58a988d470a3414993e9053a088c85886a307060e14a9c94d9064a08e43d28a6f1c6642649cb46cb8222044c76e46a3851a00f4042804f2162022c14993e9279a525cb6382bd058e1a042f9845f124e0c94852428d851a0efc1bd83830d9a0a3421dc3bf0706041c3d483c10116449c16343ada95a38b2146c1070116102c00a93cd0d460e0c1c286cb0d821b541d6845f058e326cba786a3070a1b2c18e810701160eb422f82c70da61b5431c828d253e0a5c1c18c9b2dd60a9441f82ef08160fec9e6843b1c4a38147078e3b2a1a57b41c485d5171110ee30083392d9a25dc21d8d93091e154452488ab0b1e0d34b908dbb105620ccaf9884310aa201c0a1891515b606c46ba4d93a1c637ec2c7906e88773c7c6ed8ea31b2610ec7664dfb922a35d42198ea692ef3c8c7688ea51b2e377c21dc09326310eb635183850d961b4c36a86c1063a20fc083808b08160e0c8ff93cd12421e0c4bb865b08aa19c4160843b052a3f841d687832ea23e3c49489c10d56123caf98e0927d63a4a1d6cfe1052a1b4c18e82ef067238cc84c91550ae60a441c3903f0b0a42bc24781a9075a5c847c743ad905620c442a8873075a2b6a21dc2ef020e022c20591ff002a0a8c01c96ad010a516c4f78a6f0c02104c0839099054600e406581a927ce02c49e687830876389471e8e391c6e1d7c95c443b820e4f340318f9f13421aac0798dfb1d26387c3fa8037112608d421d882f0ebe4a727cfd74b1da2502c6ef4977820e022c2058015279a0b1c2368c9b2c6d248633d88b32d7e0b1a365c6a3070a041c045840b070647fc84c93cd00c61b2c86296b306360544b99879d08aa117c33d90bd22ba0a8c7f0845d13421aac86a8f8f1252141c7498977124254cca3846cb8d460e14083808b08160e0c8ff8e330d96375416583348d97041c045840b0d460e0c8ff8e33295a0e1484c86cb0ce21a04716cef707a51b2eb8682c68d47041c045840b1c6600549e686a30f8e117c92582c724ba1b2c38c86cd2df60dec99d970f1f3e2d9c15146cb820e022c22f82c70f8e38cc00a93cd2de2589439286e91baa5d2414b82852dc91a8e083808b081638cc9e686a30e321c7c36686b90d920dec365803b21865cdca2d82c7272219c429e8e2c8d971a8c38c86cd06f63e7c9e6810701164264719840b23fe1b2c16386712dde1154b6b867b0cb61bf41fd801505462d9cb8885a5072a41947c789c106220bfe17f8ebea0cb1e0c7c7918d2e153e7e083808b081647fc7199099279a00e4b5680852dc2516a365c6cd06f61b2400a82c124ba5c3cba696ef0e8e1612351c1070116102c7199099279a525c351837b0be647fc163846d2e1a039486293d51f3d1a8e9e6810701165b1ca4b86fd081642641bc90a52186431418d815122ba01449ab821700fe1a8c163867b224e42f436582a30dd242d422e90d51f1e51c4a7989218eb64ae2351c1072186013c18d803b06f24f3404596c7292e102c00a82c12e9224842368297050a357c3658cf51c5a419435150a5a79a041c04596c7292e102c7199099214a0b1c22a86812cda42f49fc84ed2d3e085cb8a87a701cd429608382c108da5c340728d5f0dda48a4938933921495d4622e97359fc20a8ab1bc0e52c6e0a8ab99c3850706041c9e682c72e6a5ccc14b85a2ae9f0a8c1589637855e4e4a6ecc6c72d8e443a6ddce1f1bba3764b1b8dbaad5b426401c96ad01955d36163846d1abe11249939256ae973a0c71b82631ed15d260838e33279a00ec19490c50716525c15e506fa0de5c82ba3c2b706bd5d165cd97438baa2e62b8fd71f07ed5d065e1850b17695cfe5ce8b970a162e52b8ac49d2e0e14ccb2f9714ae7b13445ee573b970a0e9c5df5739a34a069ab9bc08500a638cc1c58721002a261492b82bd0c3238b24bbd57b12ee294a64dd3e7058e38cc84c801500720a544b8838b1936261415e5735858e0e0c00a90c52d665ccc14289eea727261415e828513de4e4ab99ce332132005401d90c5063625c41c5917cae630e2c8f8572f91564bba8c6c5db231a5c82767c6891d9d56b601a95acae5b00ec0e481c316f5419609394e920c95cae5d38b37176e529c5c457298e4a289483550a58ae642948f85727836e15bab92c31b0595)))) (q (q (ReplayFast.packedGroup 6 0x9bc70c46b58cfe002c160945d138a214c78886a7047e209c1628bd5160a1f2480e89230ce2116450286f707a6281c2ef8c390d6a40ec2b491c4940f4074788823f104e4fe453792fd256e375481d90ed0a5625742c246f79e221bdc379903b001e006c95b8c391baa49ac35a4a059e2251744e28bd5203a2c1411f8827140a0f4c5038c5728f61ad4b4284f50656147c24b4c5797aa099c62b46b58d6a51ec66796851a3e10dc28f957c98af4574775952d23a629245ffc4cd1725281e503829b14df51ecb4284f50a3e1262503cf1113263394369901d1dd6419c8e94a05a03a1bdc81d92b728f65a1428f90b492472f54162825504ae006495b857308b210aca3d48538f8a1f3484189272c151a9e005867f08221916160945c8bbf4bf4a6a423b8d7a1b3c2c3409785da4a84353400b812e002c3e2867f0f9a420c493822fae161caa04bc00b0cfe3c0c58a867f012e08bc22f8af2845f1f1433f872d0dda511a005c22f0cfe002c22f89192a0a08ec7a484591d1d08ee160822f12320b1433f800b08be1f2480e823b2a0a21a41d195192bda099e29596008477099c670829b199a2464a8296ab049202e4a8e89fd09922802117c00b0cfe117c58a8f03012e2bca005c67f0582002c11785df058a0054b3288691232541467f89af1e92083c74786710d02111c22e80b1052a0a6c1d195bb28fe29bc322823b2bda15fcad8854911ae3eec1e680f301a201c450246458192030467145df84ce532448c422f80160b0433f82c5082211541e7822f053621a448c82490bbe1aac22e88530c8a0c7c67e4853923221a41d1823b06424134b8b83568c8b12741988b8f20a9177e133966512325aac124820f240a294c50d80d30c8a458445188530ffa248c13280f6845f19fc1fd800b0582196c3c18ce110d22464177833904921aac7b4822f0bbe16b4741422f91d623cc7e38835045e37e49098cea847721a4b3286a50da62c0453a8bff15dd002e33f800b1e062c5467f40979e0e100c68f400b8cfe0b0400582492e9d002e33f84550d021044959800b012e15ac2d18f03053608ec0028b150d5651ecb56842b084e125c24e80210a4e055204bc00b256619fc22a86810822025c14d91c5000a3c0c24e8b150d565ab4a3d409780164acc33f86810ce210446708a07012e51ec95882a2812f02c404b82f2940f281c7814097812e55cc65e400ba56619fc22a8e1b0ad616843678f0319c2281c355800b109240e485a48499e123c142188efe80171154340867108220b04162849510923c1ca3d92b10856109c7848e611b9638648338d7d00424f9462b800a9093123c24a841107ce00540588295262a3bac8ee879d097a07c49de8f83073621228eec01507a647749c59711039635a444e5711842e588652c80caa717004c0649523073a212270dd2b30cfe1a0433884111c364e2c1f2974ea7174e2cac6c00513cd4e2e00a86d712ea1dea85acf091e0a10dc6be4e1ba56619fc22a86810ce2104470d8293047a001400889e7271614943b484290b7a191a70dc495256619fc22a86810ce21044670958d0dae42d43b483e507d2001470d558d800a4fe285ac0150dae14944ba90b5052a413c32352b38cfe5634b88867f08225d4c00a96212b1a127c24b84b102a219c495986812eaa4b847758b152bd9563633f958d06565d2aac6c6d32c4219fc3389753256610441f38681002a3384ac6814b02a60c8c0a88029262657b4775558d8d821b5400a8499090a12c4970958cac4319fcba696212e2308e42d15621ae9a19fc3389753256610441f38681002a588411b8f03000a5c440a58151063e00a49898eeb2d9a5d5600a897521795c4600a849d0662121425892e114d55886ba6867f0ce25d4c959841107ce1a0400a83370296054c0a880292e221bc4a6d94bb2c4207ec48657118b0e0a2c15197110e9a4baaba6c4952e995d4e33f974f9e062c54355574d8cfe5d2e7818b1520ce282a85ac2a3216a51eaba4c93b12a95a8649896a0960b2c3450684cd16095aaeb55899eae6f29241ba91d2ae675c4406557158512161a975c32f25d60cdab26d64d1a3d5c46051828b0c3948161ba9204ae1f010486c570d89061272b85c6cd12a949ceb138aae92ab0d8c4aa9272ade305441a9832caddf0a6c19b50b58582005465f90b525c21bc4b72c6ab1e055b8600a83bd25c21e74323890d07395b3660291d32d7f134c52451d3a3a6290ab59c01b28e15ab624084b12e115a8628f8fb2961f18643a84b07961e450c583569d84b60af2747c5ed1d1d58de295877cac1f1b4c4344e1ba116583a422c8451c3534de2018d36ac1f526420855f18c8217924abc22712ad57863ce86e90c8d56761f380609b0716e49c24ccf9b06333a147c28f0579360e6c1826f1acd54e61e989110cb139a61348e68a9b342cc94591f0a97f24442c34e639d46398a8c9c9ef06b93a3ea3783f1282e17041ae4cfd86b215dc1ab4267ab3a099c7478cfca31b195c8c9426784ce09946a84e8f84e209947474d219a4252fc136918ca327039415e4d73a30a161a666cccd04e209946b94dab849e464a672c3332d420b5ca564b15abe23c1a584cb0919ca13442658b1499ab33541388daaa9330f4c2de86faa8fb006400d95e1013151c600c81a7186d51964f78358a8c753747eb4a4f949a) (q (ReplayFast.packedGroup 6 0x142a14e05a57e3f5c15b90129b2708c44158f271cda54a469543af875e1b4c1c243af875e0e12529c79724050ebe21d8015052e0a7c6fd83af07f611bc23382bf01fa007c52985fd21e2127c18d83832372489c5ea8d929bf714ac3e18931291e125caac96ab03d2052c3a1873f091a42ecb1e83eb22550ebe1d787710ed618c431b843b052e294c6fd90632da537ee23780152e2d294e00a8875adaa0e0a1d7c63708760a5c14e829f0c3e43c424f8153029637ec2e49063299a17f461f8a532da508b61168a7b1d16395c4768e311bea38149d0888510ea38941c483ae91db4c5c2ca823525064992116ce391d0a3d2c69f931704c223b41164a53893e0c6cab082ef002a0d8407484572a060e0c8dc835f1bf2104c72e8a5f0cc6241c450957b14a6452cb4b4e5d9c6e34f47b6900f1d0537ee14b849f0636052c098829f21e2125c177863108760a7472e846f08da10441ef8447058e0a946b5957d079620ac35590e3108609bc6fd8d389cbb433cab0801506c20afc08480fd003e0e0c96491b9244e53a4100815702d20d2cba98e5d08ae2bcc5ea8e469cbb119c2138e5d0822407c3a187b10b79397672e974eaea73c8c67c86aa9cbb39743558afb24a6282a72ecccb036e397454b574f8b7e1aac7b352279bf20d7ca2e8411244d5d36b52902cab6304945354a7bab6229eaa90d5212c6656043218b2516520e94540574b8f2e171a878c79521e15d1e1bd9747058d44ae235912b08cd355e6ab936495af190c3208ad6ae771e6472d5739802a18dc318877117b633d4654800516751006200831324a941369fe904c8f531ea425e42418482209a254d5eb0a962d342548b4e9d4f165c7535723877e0ad41a581c98392070c1004e5d9cae0e244a14e579a2639741308e0e9c233a2c98b95cd1c22252c72b571f84c6395ab8bc4111d9a5b4ab6ac3bf0c6e5b52b88c40900c109f6024827cada70b1c8c6846cab6b08fc41396d316760adc1634f659eca3d7476c88571d594a6eb918f229fc711b47a9c3e3089e111c7f14ecd91c609649b146078c0e3a1a740cecd1ea64a6c78f4e579cba39b474095b51cad5afe48890aaad6b02e47ff56ab802a18dc4ba8778ac5b389475f83011e5557f634f91b6abc308041cb8e1eab9f25c41af55cd8b2a163c7bb53698f3e4da2abecd6b262e08d42c790e29a37346c2b7d30324aa100475080930b2a15ba3fcc597002a0a5c3e187790ff2211c89589750706558c2f5846aaacb0e741cd879303ce155a3fcc015052e18dc3e18779225625d43fc82c6aac7116caa2d18d058d550661f82c6990b27bc6424f89a3a657b403a806f139d3b7e51682c69db710cc78f4eafae762d42722c7951db536866d08eaf1c8a3e2476f9671071220c443983aeaa33175433154c98baa40aa9b7d18316d14c4618d936ea52727440378a3698930b6c6244ee9858e28b42364e8b9c7e35141308e8a9db71e743d2919a9d87075c84a93b49ca7083c8bc4d1ba3be346c92a4e139c263b0a700ccf31ca609a47004d1b85f20c4c76d8ee92d26346a8d8c0b901e5390e32092929b2f3d5475286091b2d390642b8f609c23098c381881b1cb9381e7218e071c82215c70850118d7a1d9c2de8e5a9e77183c9fe4ee5ae721232713ce2726223832771c015052e0a7414f8335093a127c16592a12d6e56248d885331cb6425c0f890ba8c17182c9774a3387560e945194ec18e325bea725c49d03b204f2709ce131c9e0be47724c6798ce392c17e90109c973b8c17c8e4a98cf3cec76083011c511ea63ce87a50f52466a536c60f18cd28c6aa282e8945b46344718d5e822f28b452e8a6d1462045c53154a1815a0e5414854098e9a5ad230bc61720714ef65d38375146d4e2e0e581c511393d466a1843719a1393613582711c9910066a28f5108023dda282c7470a0907fe0f981ff2bf94c6e2929338a63329d405c89aea0ef5c7c00c801b26313b2683b81d4884b10940144dc19d920c3c17b8dc09d93375c17a8ec88f5f1ebcb8a8d72a62b25d43bb52bb813208040fb80df0051029604c8201014a00a28afd15f15ed4ace989839b03e639da608c0a5182135ce3d78d72a40b04845304a9586d22a528fec697127540668fd9303086e40628eec3f107e615cc98d51619b2e33442018d9aa14f5aac4d750779f3a527a833d64d1e050d965a48a3506ca2db2826c44b04012dae517836916d52c3e1ca8b0e9f8f1bacaf04c938f8a00546498a6099cb05ac6724e1b80e2282a6fcc1f92b9a08dcae74dbf888e24a267ec09d281133ae1898f0a99cb038caa04ccfaac626aa48ac9151691333654a89f906da2a9262bcf072576347a5adc3031d71002e33d800a96b307e4ae640a7814e0802537d1b726be582250bd09726be5712508cd871e5210dc7924a0785fa0c546df4a058f3a171a491c1490382026401448538912506a317cadf15de0e9c58044ab8cea18bc255485196b658b426884c314711ad6aa58c7316b11a9e853907707391386853839d05b60e8401481f103e60182264d4a12d7e3012005c6a7001619fc160945d10a61ad42648f492a09132635a867f00160b04429945d1e221a9c11f82c52a0a2f548fd8459099255942658bae8993138450884c9142d1386b558a37143601cc88884e110a210d48fe46b58d6a3c0a37bcf071a3e) (ReplayFast.packedGroup 6 0xa5c21d822d04820aa41fd846f057e10040848ec501021b341bc83af2b761b34b6383ad26be0e7429996c0875b57b48e98c0509a2391a040c37b05520fec11688b3053e0a7414b843b048211bc15f840101fa042400a83bf0cd256ec37783bf1d8a22cc07483fb0dfa187cb63949701020eb40d491b71c3e259c1af81f1270a346a1d6d5030a664d7c8f48a7b075a5482040c3fb08ce3b14459849701024a7c98e8f4923fe3532040c3fb08a202041af8ec32cc65cf41e5440187f610042cb930e88035174074801523be22cca2e9303047e209c81d8669281a003c00d84010ade06a40d8815519b90aa6154822d2dc60aa4120822d08760a5c14e829f1d8a11bc15f81090b7e1b341bc83af173a540c5cb8b2b22fe2e622dfc46f01fa042423388b3002a1fe4b63949724de16fc34c91b724c633e4579469995e6245467c45bfaa6a095c81d945d23fe003c00c8c3708a24e5c3078fa708350aa611682a9000a182a154c24105520de421d841111c61b3493796c7045a0a5c14e829f0c3e3b14b698457021203f4a9a83af1dc6540c18d839d0b7e3014a86961b2d76446a2dfc6fd0963389498b869885530904116843b002a0aa42df88b31d8a12c4391906b2d720dea258c457057e005414b829d053e104425887f9a59219a2258c0fd02125b1c9379535096246dc1bd896705d61bbca5b44b18ff228cc53d935f0a6612c456f4a7ba6664b8a519ccf915bd1fe6937837b0ff2387c9af853326ca12c4b1d8d6b1e4a0c4c7b947f982c6381409e45bf85520a5cb6942a9845a10ec11f882705520afca2e860b08210aa6120822d08760a5c14e829f058e0adc15a82a88953238c25290b2855308fc41386fd002a22cc762860b08da19a4a2a841121be5b1cb4083cf20a25bdc1ce87b10b7e1a740228cc9093e04f424e81e50a0e149c23882030d323abc25482a916991a760a781491ad23d4a2dfc2172a6a08040c584ed0262106c01585bf0d32598c66792e3194a5ad234cce251e56206c75f45bf98ce0eb4b1643af82a20eba264c0df08a109061c183850992090423780fd02120afc11688b32156119c76282ef0876005414b829d053e16fc0a88a09286a42fc02288591ad21a6418e848f23722f5494d469982a20efca9a969f1bfa33922dfc53326be47a45ea85bf2b7635d47b445bf95e62e6cba18f68899308b4120846f01fa042415f838508760a5c14e829f070622cc8558ec5002a132418e967323722f541e544c9877e558424f84972a6a0c6c8dc8bd5091a4d7c2648f492b765174b5795ec89932a647b38517172d12c62df8cf9099212c227cc39b03e24aca264d66326be2b221d6ca3325c5090627c822d0482156c07e810908ae0afc21d8297053a0a7c208838507060bbca2e850713ee156c76288b3002a0eb42348495091e59cc18e8fdf1fde4a6c3558cf9290e1324504957b2e56134cb2c43ad877e3b143e59535075a054477b8d32875b0efc177855b11661f2c299935f23d20fe41d6801928fa0c6c635929b0d5633e46ba8e111c7513e611682410ab63b1415f843b052e0a7414f84f9242a5a1c18e95611fbe1044a2e869889f3090411682bf08ae27dc2ad87cb087613e234cc6992bda3c945728b008d3316fc64d8cf889f303f408482bf01d20fec14b829d053e104424b849f28ba0e14177956106364b241c1816306ce5d4c72e974f26be301428b84c8896316fc67c8c9f19950906116855b0481118e6fc835e875f0864ac4434f98121edc3de8c0c81bf037c7db4241887610441168297053a1f2c16383c104825b4c86f825911c6414415a91c12e3a0f4c1c283352e4655549784241858e0f0411687cb048216741a7879d2e390d3e16383c10876104400a82972da6437c76691c111550906163843b08220a5c24b849f024609043cf834f187e054c1c2434f8d3a048c16383c1002a0a5c14f85c5056a515423683df091a13e47a98201029e085a120c2c7078208b43e5843b08220a5c12087a50d3212c4a4c928b06920d341a7917c848310ec20882c7078208b43e583d3089a11b2116c0150c6e18c41d786c50f7e08b42959559093e1d1439f8bdb1bf64ed43fc422da0c618dc2318f4b195207f475383af057e395c12080150c6233d43df86c50ea610ec14b829d053e119c08480fd045a5ce443c84970f461d143a1836700fe47fc04b8fab06f60bbc53d8f2515f636842688a0aa19f56043218ad4a0c7118c2374f4b875e005431886372c2d395e23180150c6218dc1d78cf5261e57fa120c463075e11bc233810901fa3d2c72b8240a03f0054b45814f1ad1395e00a86310c6e0ebc67a87bf0d8a1d4c21d829d053e2f6cb9c967d1d4e07f443c8497093e514c22887a30e8a1d0c42c8367002202ac8ff809703aa106c1778e8b11da395a120c297075e118c233846f057e042407e8f4b0c6218dc21d829d053e08b6220801519ea1efc362875317b659f475381fd08a209043d1876b0e8a1d0ca9a849710b2123405591ff012e07541bd82ef045909063df8543124e09027a5c0150c6218dc67a95ff047e209cb3e85bb2bcd381661c83f888c70ebc00a87bf0d8a231423193b110f218c431b8cf5052e3d2c702900fab6a5b4a702c0152da633d495f94551c0a404c1a297469e9700541d787bf0d8a23149d884630c620afc22b86591d0b))) (q (ReplayFast.packedGroup 6 0x38644afce591e0d09f6283849b0ab604c404083fb0c3e0a5c14f829d065e0b2413e82d51142339c77d8aa517122c8c4af89b684fb156c48c827d1dd539767cd935f0aae07ac229936516e939666be95ad1cc1395e5ac83569b533c5c78687031e253336aa180b9199935fe6d48d7e9b270bcc9898d929c830eb477d4dfb85e6364e1d68efb16a9211e3dc86608937126c04086370f86005414b829d066e0cbc09082c71b264e24aac81531bf6436a24dc0810c6e1f0c00a8297053e0a7443482c70782211c17989311b2614ac0f58655057a093c24d48478f8600545aa89311b2655640f58655057a211c6bf89bb1c7f02e454349c98a362722714c3e509713846a8b8b549c0f081c05c90a09c0b58d45ab4defa0a642cc15e4da19bde36845534a1d8c82190c50e41ff83d607fa701c197015d38069d896da9bf7093c61f49fb8a12145c5464241848249cc55584c713f537e68d2897704a6161a6f7c5110a362ee26dccf9b005126c60bb89b09b43143c54f4d97ae3618e26c9c7c312ea5562264c4c908d9363e64f87f89ad3004c6a6d3250aea4caa699cb39232e2ea268dd12f08a1345eae68e3f0b1a38ea684c03525a933ee1de82e499bb005497e8db899a71db48084cc982c657ea652c4971386123264fd1d309aa292264dc313122530866e881771a5530360bb8ce894b72a642888b949247071c49149c98a2230024e3c7670eda296a4e1d53f093d26fe00790d8937305344b681c8936b07cc22849b1a4ba01f24d3c9b1134d26ce4d489c9138e270c4df49b1936226e44da9143136530263c4911a96f3004411e470f8f761c3a53eca7d017226da091c49f092e048c8424b3f8aa222ac31c4b0d9b864a1c6ee4a7b9c0e38a2519c57520aa308242fc01510be37ea4fecec511661674b39954d08a1252eaf686ab2929246e06088e5819200a242fc7670eda1afcb9d425d868a0972420d4d50bbe047408f80fa901f45247f792c08e1b4c4cae7469d8a62075a334c3e30d3918260f981eb039d181e22784108b7f55a40ec849c896340b49d596ed278909ceab9835e845b4d7c989842c80b30efc1f895fb1336505c1f9857500b25782040c081053e08b4296945703ad08b630382ef052e10ec11680810b7e09ccadd829f22c20a7476284b10dfa1f1c36683792c4a5b1cb5b831b073a5434af691d30bae01d46ae8cef24f2345a258c22d0c0e0a5c21d80810b7e09ccadd861f06c212c4352831d2d0e3f7c524950d0ba6198c48089170e2213548e944b18c0e0e0c14e843b045a020414b85bf04e60a7c8b095bb0962147c17783fb002a19a41c394092a5a0b548b3863910b20e7424885891bf21e747f78bc722923a8492a9317046a20ac42186091d0119a68e98a491aea57b426a80751aa112c625891d31492543426a85d31ed1181e14b843b045a02042df82732b76001400a83ad0c0e154445983850cd22394b6e94970dde56a2373c3470692182eaf089390401181e1168005002a22cc76286070cd24852303c297045a10ec04085bf04e656ec1d69565092e07641a496dd070916feb71860b08c24b62258c49f06365592139c4b1010208b413987c7249616fc3668ec1077a0eb22dfc08104e6492c3e384b1045a10ec14b829d0c3e0d8439296252d8e525c36c86e90dd61bbc2df96b70262052c18d8153073a5434af686e70cc61c34a0686068e1b474c15f8c3f2a3e08fc2008a991f122de40bf880b101e217c7dd83432362272a2dfc7c70e4a1bbca4b96c724de492cad483ac84e70a7c21d8273052e08b404084b12df20c74b75861f2d0e3f7c450456f8f72175448d870c84e7020430f8297087608b4258856f053e5bac4a5829d04fa2bcc13995631c8e11ac30382bf1c764c5c2df96cb1d0e292416a8b3e84e708b4258829f010215bcb758361053a0a5c21d861f129609f45cc8af31166147c2a982ef047e515441389fd08d64d9415f80fd2076095ca9a94711bfa0d141c394091736124431c85890baa198c480884104e64c5c7408ea91c823b524fec23f104e154c22d82c7056a0adc1008f3b1dbe11446fe834d28d2452213ec51f2dd60bbc229846108224d9416382a513fa09f4524838715fe332c3038cd31bde00b48498843105638ecae682348c0f5694261c26f04c633ea13eca332bda0e1c2618cd31c763a1c754827d1b35130e30384c31c6d181e98b95cd046220ac4218d970e06181a519ce470b7e38043818e3a93fb238c03d84911bf9252e24f831b2aca2286a8686e71aea198a373c90711421b9c3fcd68d15311b9e2298461082257bcaaf83cf27fd181e7568d9f0c123d722dfce590c0e1c0c4a544c38e0638fa258c005045a182c04084c309621c643e380052df512c604084c30f8e1bf421d8297053a0a7cb6394970e4a589449386e90ade5adc18d84b08adf358c04044c3845a156c116843b053a3b142619215063a0ca47938f231c4a16fc6958ebf251e3742261c29d070a0a7c040843b0ade130c19c8382898733e42618e248adf0e0c7938dfd068a15bc71285bf1e563c8c3818b0c8b7f09bc695456f9e4e114c208840100f647a424893651e4a3c8c2588edb1b1d130e98b95cd1b25100622993e2875f0e9c95c43ad94f61b9c97142a99c063a7c68496931d390906b1384d1098627f2040c2a907f608b4b71829f053a) (q (ReplayFast.packedGroup 6 0x251c6db44878f0e1cac2e489b30e564fdc377924d2a2a121c0f6482d8e56316c00a8ec520d617c4b0393f711660b1c1e0882d26be388c1d08fdf0a6630e40f88db70f8e5bdc8ea482d8e5617249da82f3105a26ce4aa8edf1dd2512428f83ad151235ec05c89b2905b4fdc39586ef03da4934243c1f9090d1f4e5508509153d0f2e16f8db886ef0f2c7d490e30e1229241bb8d2a8c0f104496190df1166167424a8b23065a0d4cb8e45a796b247521bbc3cb2afa05f41bb441b8c0e104430f83fb002a124c3349675042e106c0158d6b1f52438c62e858f105a1f4c2ac85e10b4e199448388d91db6333cb31830513f643f276dcd871db63c927cdc3af22412f465e88e25061637425e8c6ff060a2f427ccc6bd0ece1db4b9d4ceb860a33aa7b9c6310ee247e2119c1f50465337695b8cdc9393145c4e447498e920e7a537cfe114dd285e7f08a16991f02a46474f5d881646227a9c19b289503c626580f09e971ef48894e298dea38a27a0c61b29410d3e2a2834e90a7149c429428f8f8e2f9a06ec0dd051d3cee063939a9df7141c49441038452040a77bd51308b93b8e34b8fc29d83089485b4ebf8e8e596a2c0c56d0b013a8610391089cfb0f0c73e493f927e4a22717d2811c5d3a7e3a495e28e4f1c9ca7847ab89a21eaa119c1e704653a760518fb89d270be48734deb8b3a37aa6c6c0151b193a063df953a8c670054319473986c21ce272ec70516253936241956e9c971e1c9e282f29c7f1e1ca2682f29c5b2d648c94e23a5ca46da6b0c2d913de0d744c2946a989336c40db81b51ac10b7616e8c489bf700449e44dc9829e05240144db785d23a4c17341d383a606540cd848c9b63372477a81b31af536ae15b8daa9b5f0484a2695fd05c935fe5ac835a94db12dc10049c38f86556242cc7c30a425042053ca6d014e21620c4c08103111f967ce8fab293e0752358c5750de653720c4c6b1093605440c446b1abaa126e040829d093512c611f88270d61126e14f886903121f94258855b052e126c43489c315be5b4c86286f68fcb4764109852d03aa29b47d4449b831212c476289c305e64ed40cc944d052e46dc8c2879d0f3e4bbc163849b04261f940fc91ce89370a7c14b818905e60484b6990c5029e126a53ece2b061a3d024e1c189053e075c29684b10ab6062414f81d70a0e0a5c3c38b550c3e2b7c77d846d2da6270c7578b531afe26ea4e1d1b71256270cab994ac8f0f36bc53e8db70f0e36c26dbc309060e36da6d7ce2d2d52388c18a8dae8963020414e818926c237ec4348637052e12c456f96d316aa431486396d91a4112c61638dfb0312486c179814f096137ee0c4829f0d3935fe2ea8c6c959b5274208477f9a7e3934abf448788da09f6204845083130a7413e808103121dfc23682f3090e1f2c4598337052e0b1c8c683c10cae2b349ee8cbc959b0f0417987cb06a60f4c24f961d0a651dfe243827d0102062419b8b550ab6020477d8297053e0eb4667966326be14cc4fd8e3f1afd121e163827d031218dc31883c1052e121c2368657231a1dfc59d849e890f18dc14f8297078209f40408189066e085c00a848705e611b40728125008a392c1658acc938757640ec9020890f0cdc56f84871a42431c7314487866e2d5443496d9218e5b4a12cc51723ed06261638e81031209f404084871d8a1f2c2ad8dfb284214cc24b89c32dea123410b84111ff60964a374dfba76a37ea243c2971d3a3a040c4827d01020054318863713de30e487d84871cb6093cb694487877e308c24394af21162cec72e849720aa0bca74ec18910d13a060c4827d052e30e487d90152da539765aa8c231cb90626163827d03123a04040832f05aa3a7478196cd1dd53a760c48081065e0b64090801502a62b32740c2c7214e09f4b3296d12a060204197818905aa0b64090861f002a054c566855b2c3645c463687891aea454c77d8bc4959b18dc72d8985049e0a5c61f4189858e246413e808103123b142ad92eb284214cc78196d9159a3c12128d29f1dd106260a98081065e048400a90db052e3a048d281890d4e396c1288c3e9d030cbc97592a10d36403c24b4e599f323bd26ebd2e5074129f61858305061a375a305c973169516fe459929f2509126e00a8fe3082109f614e85bf1cb2126c13e80810c1638cc1638a7d1ff6517a53ecec505d65084634840b23fd182e72c88690936156c13e80811d02126c13e8e590b7e0204163855b1d8a104424f85510aa60964a378a7c84b30efc12c835106a60ad430545bf853a3964434849b0ab609f404085bf1d0304f45aa8e5dadb23c0a72cc27d010257526e0cdc12a152c8e1df8b230df22cfa720c35906ae364e3ca955a94fb147c634427d8102126c2ad827d14fa177c43493711b2604849e2933b002210446358fa89b270204179829716aa55947204a7d8102126c14b829f053a0b1c19781211b260b5453e90990076431467187a5187d29f62ad861f07f622846738efb14fa361a6c9c29709363b1414e808125d64d7c13e829f1cba21644dbc9191f5109f624d855b01023b14459827d10d230e4248851f052e26dc7f790fb1647104422983f8936f4dc4a268d9305e621645aa96d9253509f624d855b01020fec00a82ef04fa4264719803b218a45740148297053a0b1c61f80510f4a0d7448c8f032db2) (ReplayFast.packedGroup 6 0x16ce08885b294fb18a45804a7796062c2c5838a7692a734b420183ff1e591f4e4a9851116c51d562a285170fa5197632e875489ef13dc10589d692ef0e6c0f981f11fbe08e44bb8df900c129e658e8629164128161a4872e92975cb487d46a38a4e075a2f9d47d07f115de80d83492d05094612885f3070913de4f68a3c88c753146c5437789ee10a2139c777140a4c52128c27302a6054418d846305de038400a845f08aa0b0433f821708764b24208864516ca02c414a93a9256e58843518577224e0e0c8dc837704a21244b00425184a2345c67c8e471342569c53c8f6514fa01b4b8f437786ee252a5b2c0e104e60c6c231867f0876104432282c108be054415196c516ca0de48dc845d0d56268466580b9140201bc33c4b6581c209cc18d846305820a8cb62843b05de0e0c37e8929092243547c793171097244c40d8ece84e70384231867f0b4619c4340845508be0b0424f801508764b2420893f90c8a212c14a833516ca0d241a383d304e64da45e883e727152f4610b92b72aaa22725b2c3831f965ada425c0e108c619fc2d186710d020b0424e8bd12c820f0419a82a320aa2d9485d884a97a3118c21d80450cfe104432286810ce24b2407085a308be127424f8015042e0a8c19a957316ca0d241a383d304e602949b4955496cb0e0c46296a288c719fc070801508aa1a043388462967f354c74882691f15118e192849d259210ec9fc84110c8a118c5c796ad248210a2231c43b05360a4c18c823908c60e0c7e3912696473aac0498d9c88c75b7c2314a89abea29e653c8f2694fb350c6898d2b08e6342a53ccf771daa3aa42398f749493350c79e8d389403350c69c843519a127fe0108485290127c68ff8e7e84e70efc1e994ad02ca09ca450c515114127b610792a893d333ec65e49c98cae11b24d9c49d0a4a5c94ab9848c934f4ee41a4901a90bf217c9b749898a6a14e429d8be492bf3bd470e82f91d75254e4fd8a8e8d771aec83549478f2a5d2a490c253131117a62f485c5082122862848bb890bf460c2848b64905b123c09746b593922b24567850f15891a8e1cd931318ed19e64ff922b140115be2b789e90a1e27c2336c5150a362a3a303c20f22ed16fe0a484b08adf145428489ec85770aec7a2441ba3a601bcaaf40e181c20f2e33d80808783149cab0437799f25b3472342518d564a6a070c67b053e0f2c12896eb052e0a742df81890b3a1b4c31c860d0ab622cc00a82c70d82261430f83fb06ee504c48c80dd23e23bac0f980e107423614450832d1c660bb21bbc4532dd61b4c2ad859d0c724a7c16383c10d4a187c00a940906ee0cb420d851f0aa22cfc6d586d90c0e37cc524950d23a60dd42b74607abda29d46c380b9134d106e20d8fa91ad609b4871441babda3b6a1bbc01502a60c8c72b8ffb218a1002128c297053e0a741e585bf031216743698015058e1b044c2855b0782365c1288639253e0bbcb69841b1dd20ce4a04860706ee339cb668d2084a30b1c0a88609065a09441a982bc8cd318c480945bf87960a743668337052e054c9fb814b275a19d41638c3f218a00542f885eb0cd2054465b96070b920cbc37e82ef053e187c204882d27aa357c3e3885f124e4c2435185bf00324d7c772866d0cf238647858f0112a635f233ccb770cf21ad4674817d252628ecafb8a3e8d6b09ac6a28cd112a634ea33cce3704d634f2336c66d263235f2336cb7715fa2bd44d787b52bee034c3208e0714f119a63079645253d16feaa68d730d4512ae67a872d0bd636d2243c2bd200630fa20dc40b12410f2e24383cb083619e431a866d000a4e3a20dc3cb090e0a5c00a97012df20b1c3b6841b0aae07ac7cc89910579106e1e584872df20a5c00a8f992da50f2e00a84ab090e1b1416383c1090e167414e82972d0e3b14aa6929f0c1a14fc334841b07962f9cb5c89552b521ad476f83ad29b2492c49043cb8836121c14f87c70b7e1f1c3ca841b0cd2121c2ce954d058e0f04b43860d0a7e4a7c762829d053e0a5c00a848f2da62484774902121be102c0228d7f07962f444a38d211f36339a4a3c62f1dd519a6243859d2a9a0b1c1e096870c1a14fc76288b3053e0a5c00a841b0cd2075c4a387c71896155c4aa95a903ce0eb46f58e051de9251e14f85bf83ae085c76288b3058e0f042ce829d053e0a5c00a892108da5b4c205805f07be414c02285bf2c3d19a6243859d2a9a0b1c1e096870c1a14fc94f88b30dfa0a7414f829707f619a4b5c8955282656a476f895f28920eb470b4669858e121cb43859d2a9a0f04306853f08361f1c3ca8487091e141c2ce929f1d8a0b1c1e086a5053a0a7c14b861f002a5b4c4908ee9056a408486f840b008a35fc1e58e1f16a2080c56f8d211452446c3c4898716ad106e243859d2d0e4a7c14f849508365ae424dc9551f51106e24384952d0e124cb3a859d2a9a0b1c1e0860d0a7e4a7c76286fd053a0a7c14b80150f621f1c490846d0816106c33486f721862b243bf44878cf6121a184ce5914fa0c241828e4e890f126c00a84870c6218dc3df82c2890f121c24f849b002a3b14395906b27ee121c45982c7052e251c3e392490aae5ae461c81eb2d39251e24d872b0be24a7c163882d88125af2243cec51166126c14e829f052e005439596070be241ac62d882d090e4d7c7118fdf0a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a765a291a7169d18d63a09164829b053404196030d8a21a224dd13520e90536298814c83eb00547c19640829b5804041d3610c6a020c2378a6502a2031c31a8149010218c431b80150a625a2c7d38bf119ea1fc2041c0e1018e1a7407080c70422053404185312ba1053607080c7042218d404086310c6e005415f8c3b0ee61db43b38fab2d16425422b81f51f4e4eac92c948d1cb6582c2de8ec9029a126a61dc0e1018e18d40408631002a14c4ab0968b1f4e38045f8c8691f512996063869c81db14240768bf114c92b8e1078e1695133384571477ba8b2134ca6744c981ea0f3427b41d38e2a27fca83414995120a7c54480c9018e1dec00a93612c0616640e981cd193e1b141da85f70b7205242498fb5204e13220e9c77b1512031cb0192d926c2074c00a87170f7e11bc2368d0d18760f4a0e9c77b1512031cb0192d90b3200541da8c23299a17dc86389e70b6e16e4064801501821c5473b81d3093139de06381eb035b0a540d640258f2a00926d5c0151dc12a2654485970b32580a544c77b0a621a747ce8fab029e05245448107203e006473b85f7206a36aa544c53121161b14b0190f11512493a845c69d0a6255848758149029e3eac7ce877b0bfa17dc07082a3058e0a0c9118e76a0c70a4caa05011802a343488749e78ede1da44f394be8ef714c43bd500f8c6a580a3bdc6350f8200543bd8d070bde086a0cac1f3032a39da801c2c5039607145af800a9fc7022c0054f4598ba357a6edcde51bc210c46ed47e583aa065c7a2411d802a1f9207dc11d01f53f2e194837e8bcf179cb634b418c82190c5a04fc7870a3f0e548837a9f73053402246e78dce28c2335c56d0ad24f82316c7c10b321d9c316866b201a52fa5d0ce211741094616282509d9f20a47674f47924e526a6c8d31f14020ffc7a384351b213ede2af91b508d53e8620a91329f37235c0f191309f331a2c08892069f1b057c26595b89f031ed4314922e87a3034c82483d10fe53dfe3de91252239060e269820d1f42060a7b9c1cd10813cde204934e9e5b53441ac86970b0d3bde30995389dc334348814e718c0a09fa6f5d74910d1361e9fb94cc92e725cc54d4d5d86de48da6a3c6d30afd101e2658406993f1e5c9d742a78be20a9a603cfbd01e52d962dc8409268d2c4629191229617147c2408e710aae1e746034af180624b2a56cc30328312a2631a808081cf013c07349b5a7f237524d9d0b9123508b611689b5073525de1f584be869b0d3412b45f3840e02e40dd4467a2be2bb206ccd5d07fa100c6a340a98152084416280c7057e075c79d94352c820e0c06c831906920a8c89783990aa214c43e540d98152031c0eb85310152031c1088335046e07941498239070650d485f9641002a0afc16296eb0f960364796945d08223bda06cc19b243a5c141a6950e81530b1400a846708c204141c182bf01fa04242f9831905aa0d141a3834905460114100912f01520e646c387cb01b226ca2f9c109057e119c1c18457066a0a4c4bb877d2ba61044a2e91b9093a149451985f29183230453bcaf116222b64a538b1892ef0cd41498237021203f42338461020a005424f897709ba597c05748c195de2b5457a88c115f125de24f965f1dc1119e15f838308ce0c64149897723720b145ea8b1d16163cda4bbc2bf020a119c18c810901fa0a4c11c82370706005422d8cc912ee0e0c22d8cc914ee0804a478c9f0ff22f9c69c849e94ef0e0c22d8cc9002a0d2c5ac8a77003e1f0c1394a77858a327c3fc8a89171e29da233c383020a0afc00a82c5066a37f48b382a3008a0b5c1a3834901fa04248978201073202a423f8b651bd6568c2b98f7308ce1f2c67289b29ee7116c8f483f096172c2c7c54c9fa3be327c7a44f65940209bc7c74d5d9efe0ffc6ae4cc9a8ba3322772cee516a214245a74e579cae2d427a2c0151b913cf610881d5028e05345b04f2dadbe0d7a774c4311ea903661f380d89dcb0b147728b529caf08345104da39f16395c6d14ee596a22884592820d240103664b680d89dc3127447a84108fd30b143f44edb893e1274a9a8527211e25b42464ecf9c3e0d7a587c90d161e0f4a758ceb108b93aee0d88d9c9d6328040bb89c0967717f4b6785790b2e5684b718cf516753a4614582a296c358e40e44b1d963a2d845794e878f2e1e7c3bb4e7f8b462f6a1fbc5bd07ed39d60b1924707f139661f895110b820e6272bc4351f0135fe6bf8b489c9f17acac885429c2f48c457f4939a19a50b227dc0ab09f624e2703c7731ee538163a29102873302a449c861907311c462e987108af315e42b885f89bf34c8c7f64df3844a017c0144deb81b2361a6ebc0151bad36e6a8094e289f713ec2164dab802a25d4b6d4d97856e4bca6c3d4e72b4527ee4fd8de49aff54bc54c479b8f3647924fdc3151ef10bfe17f8e248cdb19b44fd4d7395f629d456a90a515f935ae12f8e869a7313c4ae24d2d99d2100c71d48ed860223b267dd3b1220532f600c952a990f2f9c86a83131f1d31de3ca879d272a467a62ed149057a4634a884be7a9e63ca24d9c6d3066a26cc24f4be58e425b0a5b4c70929d927ee549851716d11f4e4fd87d297a318147494b65815244325b1c5430bf92c765b0974496173ac47c684731dc12c1e79b8d2f04d239d2581c015190e425c8f188b30b0d) (ReplayFast.packedGroup 6 0x4284086802b007e378c31580391a82164c11a8833100e080c9ec81771ed104368508e3b021a3ddc1d984951bc618ae1888f268767001485083b3217207140e587a727450ece0868f7721420ecc24a8de2876738ec0868f7721423da42c98d41006208d4419880702ee4f64101c113091e3d82086d0a11c7642dc6f183172186350408681a91e4e41c43ad883110e60eca086c1051eb242dc71d90a12186378c6a089051056210c065808f01423aa4738838718ca0a9404e809f105e23dc419880710f60c5c35280050b26180c7b4849d02ee043449b813f021e044476a82cb205a4a846ea90c50402080c435841d09be14cc3a991c70c5521ae22092cf08da21ac32d838f0c5543161a396ee9bab127497e85531baa588425991fea18704046f186a521861a243458f611daa431480495511d52023c482882b108639c41c3902d08765bba862c12d002a00140e281cb0f4e42fc01450c3920a20c447389351e4d42de8508e3b039a42dc85cc101010942de2488f610d12350401892fb1e4d42963218c64a1433d642188f6ea127044434593869c773d6421a8e3b0536366a169c31502221a2c169508b863240b283ac105256d1f8e3f18fef05d1047e338846e81f7047c07d92fca02305440274e779062239c4198037062e1a249aa93ca8b0315ec2c0438d871a48ca0c9c73d03252b9e00a8e768047008c57348758c2a21d20c1c77303053dce0028f72809f00140274f4581ca3d124ffc01313fd1bce37995368f471e8c80843498f4a0d2265bc40b196d410602b91f489ef1bd44bb419d833a58ba1bbc9ed09ed02ae05583768577015c15d4c8f8252323a06ec65101b9138600a84e09ac308a46b05035802a4e4a6cccd991fad3b8e2cc8ee285bb08a416e4923807e248a254c22509513b361128ecc8e1b005438649fd867a27f2052c22701491ebe00a87ae8d4f005435343bd877a56a2260d3d1098116062c18580927f026449f501f86de509a808c69f2bc1210600288409f9f5aac3be4adb802a2b6a7e3c22724f93ed623080e09f371d14a724f5791a2412c46e83bb10420ab40ab91ac9de70de41244ee5842a3b8628f9612986730cc7c7490f83c23d5a221c0d3031e10542f98815113222fc2218789121d39267cd9220840b0814103899e9b9b2f0c28c8aa29b6312145804c49989236c46c081b11b9936be36485f10e5506ae087930703551326107916b099135ae6b58e3a9b1749d41e64d1d8b364c3a65bc4472861320e8128d8a98e7041c2354c5d8072461a578c17d04d62bc2413c04b259a4a3237fc6ff1441016e11f8827256e015c02d908e982f45248c6960d18b92b46568957497b705a41ab4a678a2a299a31ac6510c692d7e86383b528c9268e7798eb71a3a397c77889a31dd9021695b80848723041c1c8832b0116038415181c70382186e0028b5e87230a5414b8495020e022c84c839117b60b1c22a861a97b70a5414b849507220a04083909905220acc24a8fab218a4eac1ab808b08163e749e68bdb08a24ce4249941b2106246485a4bdb892a041c84c861b885624a21c8c295052e186c494419383260e422aec4030ac2157413892d6964309a47249212938f167431689c695d3439493d4a6d8a12143c5904a5f833236bc1cd4a07aaae55724abc67f27b6255c22688758566576a3d4ce190afa347c3abcff11cc10efe53683d283f70b145748a0a8307297c3b881fb0b2e060c00a82c50c6212ac86341fb802a1dac3b881830f32396c31b86310eae0b1422b82bf0f32582ca6f94fa83071dc431b80150c62297c25581830a4a1dac2958107058a0a7415f8297077e0cdc0a581532daa0cbc27081fb18460bb21dfc61f058a4efcb5f8c23077e38fc77247578c6e18c400a87711f8e2f6c43a418394be00540838cb70eae060caea81fb803e1dc400a876b0a56124431886372daa24640fd95c12dc907ee3d481fb2335060e52f8015196e1d5c3b8852b0a0e041c4348a07026212449b88ce10c6218dc78186ab0f52055c57d8a0b03062bfa503ca5f002a32dc3ab8869020e127477088271906305c63992a304d2281c56f4ee18c6e18c424e80150ee21dac29585bd1cb652f4b868bf11d77256c7814cb7858a165c2dc8d87215632dc334490d9d763792373c90d0dcd3b263e695d69d7b024c019811103624c0496f4e7798fa425a722ca2f06ea2e22574cafd15f62bd4106930c95cf161c4c280dc95a70b64358434d8f3a1e543cc834c935b26b45738ae928022b4a1a4c795069227a270bc4152266410488e4dc181c23702700c4d51aa1373e15f80e09b831b1c6d591da9a1b40446ec4c3b802a4ec258fce45097129965ac96df06b9297e1628080937f183429f49a1801617f24c6c0531fed251e070959e8fe31bbcb7f479b937e4542119c5b91f9d013e61c804f001e08cc0e387a6890b29d41d58ade88c71cd41d48b1e81db0534781808326c2343406380c9018203b42988015233e1c54a408485005201541f3800b08dd03b6041898d1a1a030406380b118760534041814926c21fc45ea89a10a621b3c3cd88491b8211542238a6514be018cabd846301da3efa231c531018203240a480150e86066c817885308c600a486f89469b8311b43d0842a9a1b05340418531216930ee041960297e33704503ca071d7a373a532c4470821)) (q (ReplayFast.packedGroup 6 0x167e207971083cf079c6dc82bf08d5079e1d682890f3e0e840f981f103ce0e743d2859f0ada17c4a808a31056e2f1a2cfc3ad05124d7c3cf83a103420e7400a8105058e45744c2907d081227c4634428985020a24aed45638546041416343c59c120a8a1d9c3ad13450c9e32689c8864b080c7ba42fd8b262bc2102c2052a3e27e212ec6e10e1d09161d289cc84434afc8324193805e26c209dc5bb28c501a64f8974c805700ac0008f7505260914034892b1d5610ec1bd8d4306720d140c98e8880d3000411080691dae40b412e849c80d30bf41498eab1e5200041c4896115ba3ca41498eab071209140d482211bca3f4409d843b1a8601bc0348ebc827704447e88093006604ec400884310aa158c13f4245864a0bf4122425d8002097217ec2211bca3ca400082fb13f63b5c12ed3f300264e42122c43b1a860c940008f2905263aac110802b1eea09145428a7305fa0e241348ed71d120afc12e4325887608846f282931e5200ac7ba80011a861f54486832513ea27cc17d89fb04d23b5c9f9907d07663a22192c2211bca350c0bb8f6a85fb27d4539806f13510886149802b1eea00048e2832b0ad215ac2cf82fd04424dac192839d0f3a1e4c39292911ed50c967948f751ed61c0c5aa96c71d020eb2110c2fd000247142cf832b05263aac10f8f2904423b5c4958389064a07346ce8b2315ba258450f84911ec604649e1885b0876350c01680690fb10c967948f710efa1d745a34221800247142b682931d5600ac7ba8c030cd63ebc744833904410bf600091c50b3e15b41498eab1e5200ac7ba82fd1dae300c3358faf1d120ce49b58221832610ec6a14193870e484c41e883b11063f1483d8f5b14de110422393311e9d03be02484030e06592c84d908880570004b8780ef032200ac0eb83251ee23ca47bc877d13f61d74549402b800a064c149800103223ca44fd8f792e1e367411080ef21b200ac009800f0b3644a47558b23064e378c76b43279d56087c79489fb1a8635347448049064e40b41e2874d1ed646dc0bb89f4864f0c9c7b143c5a05a076435094bd26be0d1c9e9848c864f0f1c0899436864b00044d241938cfe064a110c1911bc9064e2cd800104461c848778785076a279a077c0012e1e06444868f2880030bbc1938d9b053a03bc0888cd70002064c192822103620ea456c885b100e24dc14d8d54848b0a6c4864221848a064c6cd8cd7005e03bc14e82211e9e3dac0bb9359100a0f146ce42218536335c02583c3048a366c01780ef0222088414e82ef286e0a4c5914325848a064c0008d9b01de0a7419282ef053624341498f611d5534462dc931e848b0a6c1778d9b01de09140c94c13858a2852574c75b1ec1201600080ef053a0e2414c8eaa8fab02c47e843c59b3600040d8819319ae00bc077811104420a741778de31d52050c7558339100a4ac44718f5b1d120f1404a80490fa909162c88cd7005e00043ad909302ee344423982931aed064e1938245032600040778d9b05de0a4c14d8eb31baa369a122cd9b19ae05dc0c98001005e03bc19382ef053604446cf81b10276200442192971d59064e14e83271ef100061938f2b19ae00040c98f1d07fe3c8a0c9c00107f60bbc6cd843b01de335c14e8ed5005e56ec79185b902ee2ba48df400185de366c0778cd7053a3b540178f211e4e166c00085b91e4605dc5748fd880030914209800105de366c0778cd71f9a0a7476a9071005e04441108f1d0786012c7918f99286e05dc3ac809326b23c940c98e9b063237e2122cfcd29a641c2000c2ef1b3603bc66b8fcd053a3b540178111044242847908f2715d244dc42a8c13000224dc79140018b3600bc40188050fc20004059867f11f2431c2dc8f1d1cde0f0c3ea40018672000403c8245008e58c47364f2185de366c0778cd71eb23c8a6fccdf91e4142866cd8cd702ee3c8a844c269185141c614e8f2895d3044437e8ae9028141b6223903881530b142fe80a899af0a7421d8d43087634ac077843b1b360bbc66b85910eb60a6c6888cd09ec30e247b04d11806606c47cc4cd7864e10ec6cd80ef05de0a6c66b8dd51a213f6620485fa9eef157c128846c863313a499c40ef86320a740778ed69db7072c05184e9255a2f4c2bd8eda81df0c6414d80ee995b32b40544f61a6162b62688c2931a21026e1c4809b1ce13d6608892a69d5b0a4c7564df9822637e2754c68b21ed36260198f589aab3aa46c44d2f9a5e35543ad8d529e5f3cd479c84311e5d3d660178cd088eb11d41634ed58b223ca2754cda70eb636926f1c1b100660444345838920da050a6eac111006606c494b91eb02850b4e23982d31eb513e601e805526e906760ce84f89b370a746cd83251bc9366e6ea8d9b064e0c946f3829308e636f26eac3250632370a47cc59b28e51ace2c888f90d65366e1928dd099570d2c9b64c958d8a33ea632cf6504052f46a3d8a0102ea270247bc0150a664ec436281832205218ea2c88d5122e134c3dd88630dc23254844486b95ae5602417c4d122e50ab632182ac8e031ee4a1e468786f24752342c593258918ae2c98bd08767004c99242039eb210d46cd810d821a00ac71d8f59007e378c31582031eee3c9c7b48593046a20bc47b86032c8e1d6c41888e7195e32ac49a86af0d0e1a1438082951fb2429475442039c76) (q (ReplayFast.packedGroup 6 0x23f4825890711b20a742cd80bb08c256f480b81dd041a28ac8148a1a8177394431490d71a224be2056c0791ca205345bb836119c20a743148d0280f3031c10880ad057e091c14e80790f3602bc05d823d0ad215ac7d380c281770afc108800f008640ec864964129de15cc60c4079848e02b415f945d018e0844162836104322b4c11c80790442431c8ff81f103da0c7c19084ec80f3084406380151aca091c11b8293053a02b415f945d029a03a40d4827f1d3633541c4835105aa0c7c10081d703ca066c2838047078a356c75a8ded02ea00b404980bb0fda1f848fd8078878b0b14b6885d50bae541422b972a871324ac72283c504e234d468c83891a1d0f167a18ee71d6909fe1b093ac848f09fcaa386ef057e053405680c704220d8407e824708fe16ec1e2447f84220b1406194dd03e206646078855168e3b1415143c5818e02b40a682bf01fa0844162857311660a8cb648201015e0d44b62427f829a02b406382c506c209fc17881512dd60cdc19687cb2d0e0d4c455427f8422031c1b082bf015a0b14151827f0442066423f82f1076909fe06382a306c200546b280ad078a2664b78827e933308440639224815f482c057427f84220afca2e81f103322fec1cc827f06b64eac0eb8551159a157a1e2c1511bf902be50082711c7502b61b080c7002a0844162814d1cde3a2475491d5127607e40b480ad0ad615b42cb8dff015e2d1c7558f3b078a053c4cc40af86c20b141088015018e39bc744814d05e23aa2056c361029a39bc1628211002a031c7448ea923aa05a40fc81f1127602b414b92ef11663b14aa6929f1bae183429f80af1bca2d1a056c361058a084400a80c71cde3a246ff814d1d5247540b4964105463aac0568dc89d5750e41358a009d530b141b0855b1d3637fa744c3610b363a2443483b516be08dc18f90bf215139be0a680c706c2338414e8d031d36475474481f91cdd3a6e16296d10c523b4c5e24e89a3aa24ecb20831f238939be149821106c215b411c85a11bd6551c84891b7168d39b64148b46952b2a548e94e51858a566271dce3b1ee9393e7a48d379a6e0ffc1fe8d409a6f34dc7a64e1f81320fca122c9ab048a26ea704c0710416235446b880d1f76061c0f1883a9bf302649a745a98b520d0a6f2c2111cf23e5c19a81250051378e1e98743150924be3da892e9bab0e949074da78c4652124e3c015138d35ae9b189e88bbb4d142ee830122f532ae33d846b052e5512503d55d140e35aa002c005195502a600280a89b3f001476d40fb800a03ea6cec005279d255e0028956877f00141df4d9b800a3b224e3c005138d365e002900293cf00144f34d83800a3b3a316c0050c592c7e0028b1e9aef001477b4d55800a3cf21fbc00507ed1b9e00286e6936b00144da4b61800a2d8259dc00516752c3e0028b0e9a9b00147274b67800a2d9a68dc0051b2d252e002894a818700140614be5800a2f925b1c00516c519a60028668814f00140534cd7800a5882669c0052d7d26e600289b8924700144914c93800a334a0e4c005039130de00295b0983300148264c11800a41da5e3c005211d029600280a496f7001495d4b6b800a5ab25a3c0051c3d2c8e0028d8296430014b594af1800a5c12575c0052a690496002812495bb0014b794ad9800a590a549c0051fcd184e0028612950b0014b844a73800a5b5a537c0052e5129ae002961e94c300148cd4a59800a4e12518c00528550fd600283f4944b001492b4a1f800a40324fdc005202527d60028c36939300147604367800a0d9a0fbc00503ed02660028098937f00145bd45e3800a178a2dec0050b7924fe002893e913b001444e48ab800a22aa41cc005107126c60028a6a93530014530499b800a29624b0c00514492496002899a9223001448848f5800a23d2093c005024d1e9e00287a68f4300143d04541800a150229fc0050a7d1036002840c87a700141e94201800a0802490c0e10545243615894f891cb50147664873a42e1204acd487180aa3fda113c005044e502a437c2c90d4a04c419a42098a3208249069047037d216e00294df144921560028c11052120ee1059174900b40c456a45c38b8624822bbcb7707522dacaf64543a15224621c9c16925d50e3616280e086934264aa842b382420c6c1a48aeb100a0e3443a843b052a0a5c39086fd03220acc341844914023e3c86a8c8718310ace0028aeb071a048418d8349100a21d439182b3276a3ebc1c98347058e0424a03438d800a1c8c18d8543240a1d14002831b02420d241c692050aee2c3a402c0050cde324a159c00505020acc90246d18d7e1b442c34801a03a11b23ccc2130a5a42fc8d188e503ad0ec62a9849e85f3111c8ee42258b3a089434b95690b0e1d9c3b6879884ff32fc68d400387120be42c9875f0c0a0ec44378873108620c413f800304691f56188803710e119ae000866b04791e1633a8333800a1dcc2cc8332866b0cd400083308e1f3c8c78e83ff1a551b861628b5f123119360028673167516b6083842f81c2022a199c4690ab655344df42f18d9a560a165c30505e20c1c6d641bda4be06f4492813110ce586419942898a2246aa0f3c5ad164104360868e50834300140f383ad05124d7c3cf83a1034210bc1ce87970f4a0054b9782a31252166c87595cb0a66118416382cb1309) (ReplayFast.packedGroup 6 0xa6c02540ab8012127a047c029002a0024006826d197614dc29a8c2f196a329c60f87590862325c0518f5d19ba32440d4808f0a3a30f446488cd0f9e20d413d890518b242c4626408f8a6e14d40d481c1038e14743d388c910f6229410f966101f23272014c00d0051012eb338c4c8053041461740098a6e14e429a804b194602ac0a18c3d0012040460f81770052298c2408a5c805314ec29b845b0a3e2952004ccbb1946050c61e80ab005209b465a804b0012313402082990196318c644808f0146087c169875b062a22444478c6f109a239c73886af070e1c1c8458c7a801300a402592b71976328c0a18c3d04da32d429d85370a7214d418b8905105620cc43d88071176087caa88c1f02ee24dc26c800908060ffc6578c9116ca325c301841c843f028c05087ec82871244055ccbb04da32d40258c9d0d125984452890b191224d414d8c4c805332ec1368cb50b22012c29b81cd187a32243ad8315005232747d28fec805332ec0258c89039a30f41368cb5062a06a40558c6315d231bc06480c1018e00540e281cb1b3e04b464b80292cde016c04c888b18b2324443e827a81570c543ad853b0a6e0a64626803720023fcc41588331062327443d880711ce0c640a18935192e002499a404b985e00361808cbb043e164400685370a7214d464b804b193a0f1c3449661115a229c3eb884d10fa02ac2af8447192209ec62c844b2672265c5f78c6324761814a148567054a4b4a225c301192e02ac0068cbb043e012c2af8447089610dc653868509e210842928437194e14e429a852708e62fe45618629017259ea239cc91193a5984453887d2476594413d8c59044614e44fa82012c6225b4657803d251a307a055c21f086e329c28f821f1976012c64e9661115a21341808c972672318c94a838717a610dc65385530aa214ec29b85390a5a14ac57580ab17e62f8c560862908b2116c4f540aba672318cab38fef136231bc2398c888097087c0258437194d012e1808c970a6e14d42748bb30602325c18c8c630126087c30284e92ace2f4c3428cbb0b2200342a8855319460d9c2488c3d006602ac22384591922012c65784b51a3a31bc2d98c58896b27c400091570bf902ae0558a85096a0802342c301192e087c0068cbb189a10dc6538685193a0c642748c63110620ac4219295070e222463792a120aa47fc223855f0aa22daa444ccbb189a087c1808c970d0a327421b8ca7110620c447384e9006a14ec29b853510364994314888917fa2fac2a8901d08b62b1c4f5c0b913d5222665d867f195e1c0c6514883920a124461e4685806a5984342831319110c0621a821e84f714ec29c947684e310d464b421f84da32d2025c5390a6a0ff4444402da22a309a006c26d196a32ec2c883fb0a7614e4006840f0812328c60f8c9100960f5c4428881106a1f5c45c802d0a7214d426b966109b21c1c64e817718f630f40c88c4d046a50bc13082ef060231646188c6e801b32bc65d83fb0a7214d40068c1f081632444448ca2801b32ec10f800d200e313210fc3fb269100360168cbb0b220fec29d853904e232441e192af0b563f54025888518f6213414980011912318c94b821f0c0a024c94a8c6f1cfa00341c3868302160baa138ccbb07f609c429d8ca30e0609ec3958435192e111c589427b8e0609c429c853504f63164614966911e109ee82885c500be238c637903b06720a9413d829318c509ee302827b191109c6016859104d209c462c8c7b052600046448c63043e1814049888319224144a2e88e318de0a9419c827a910714e41e192af0b56209c441882502161a0c345932518dd26662048cae92f72fa4481c481131122263818e97255d1fb663183c5acde325a136c29d053e30bc6448cbb04da0a7c3f680e1189a00d414b88890cf611bc0408337078a15442a983130c1e4ff40e78c3d0a6e14e40d88a8b16162a32444d67110562294b308491193916562ca8e768fdb0a7c65d8ca70fda32240db8c2e8fdb322429b85350eba14744668835189a59c461743c598c6325c64483c5120509b63f6888919760a7c14e82c50102041c63d89991456157c569826d2b423a9c4bd4ad38a6a2bea515c53b08b60854b0982c50bfa4ef472e90e2933331ec162853516761cacb3295051232116c7478e4e91130a7416280810fda32ec14f80e9052e26645158107111128ae62f8c45185631d464080930b2a0c4cb9348898c1e0b1429b8535111209b497785fd2b4243c43df96db1bc61d0c22d8bb284db09b460a827118a122265158889183d28ae30782c50a6e14d497785fd2b4243c43df96db1bc61d0c22d8b18911332ec29c8d1711123f5465748898a7622246484999989a1fb40838c7b058a2cec4cc826d84da09ac6124999858a2cec074853b1112307c64892e7195d22262238af48fdb14ec29a846108ae2e8a2cdc7c722ad11fe2af86210aa20fd21e2c8892cdd0e262078ff886c716ac29d853904c6013411893ef07b909fe22b80e0848f3ba47b541dd80e220ec8b68180817725540f68868815b4f3403c80ad06c202ec48c886915a60e8c5038361123251bc719848b17b64f5c601969e81770d8403c808b2c461bbc9d68362815b0b1c03cc10700f20afc0568fd706c609fc48c40ad80f20d8c48c814d16ee0afc1b080ad05e2172472886290cc6)))) (q (q (ReplayFast.packedGroup 6 0x124c0818c9d05de0c8c1948c6f18f6017401a803f02321a3c05588ad10ba0b4419d80fb1be63162081c841006903e602e8035002a248a02ec0071921013e2cc85b9260900a602e801b007e07040e38b7a800f328c0048007193a040c6518029195e0ff4957887f111a00d410f8007193a040400a9551009e30f480880f8809f328c0148caf07fa4abc44088b9009e316400485390a6a13640bc8c7b27d231342c7803706c5013e9f380348097271c3b3853e80530024027869504da00a433a802d802a265401685730b6e22cc047876707a500b64ca85992c52012c2c3402984da09c40168271198a00a4027426d809e09c4207827b198a309c014c26d0052310213dc04f0a7614dc29a80e104fe11844bd404f84e2001c0274271800e32741388035081e26340838009091e00d429b853518b2329c13d888110fe232c446821f2aa206a428e875f191109c60038009193a328c081cc1f092600a461e4087853600d2027c035053e3302006c29f0069001e6518035000e229c43e827b001a30f462c8029009e307c95780390202014c8058cae801b229c43e827b18b2013c957800d195d013e01a83fb07fe263460f40078a7614dc29c9655015611ec23c80070ac20f7443f888d010e30f401a803f07fe0024637821f009e307a043cc3d001231bc7d680872755013e191804f020508ce13593f483672c2c3ca81b2812b12e46c984ba811f16743b686770c71021e004853b0a6e14e429a8495092649447f78bef17c6114c5e74035806a30bc0438ca7012a32bc180808f194d05ce33f80090b320fec2fa87210e3a1c5c3098db4811f19fc00483fb002a05cc2cc860f011e4a7c38e89790ece24420e8c5bb0ce6567a04ac087006a30bc04a8cb51946100c60f8ca707f60ff464883010c1e111c65b82f90abe109c2e08b0b03671e4c4394095810e329c21b8c2e810f00d461780090a7614dc0438cb50366325c04a81d108d202043008c7b083a223c65188b90f0a32bc38480090a7214d424a84db02f230f20e8c0870cf632d20d9c0090ee616741fd929f0ce632bc0e88c1f03ee0b4c6484087806a0fec61781b3058a09c41198c1f010e0a6422494fe85330b141fd8087264e07dc6488009053232bc169c3fd19450a662cc867d0a7e24442fd423383a219fc65741f7888e015423f41b3806a30bc0d981f7183e0fec63941f783ee074465741f787f610d464b8d390c42157c65185530aa20ffc48881f7192107462018ca2836700d46178ca3086a325c2238c9107fa0ffc2258cae806b06cc169845701c232d46178035036608cc14c81d105a6115418b85370a6a149c2988c010c522ff218bc23303660b4c00a8c2f006a0a640048ca7282a418427b86910866325cb39817285a707446178035036608cc14c82d30a6a14ec29b8be908da0e3465a84370a4e329a169c0350a6a074429d8c3d020e295c60f8177194507466178035036608cc14c853b0a6e114c22f93611f6a32d40e88beb0c522fb214ccc3d0532114c230845f0a7614dc18b8ab9157a038465a84370c52329c2908abe853314ec29b853505322fa455d80b9194612044f18c9d020e597460f4299802a115400485370a6a0c5c5628acb04fe32d421b82710c52329c224841f09de2b3c3b783d314c232242d09321189a0c445474233836630bc29c853504660a64561898908ae02e44f242998a7614e42308453156e02e44f04233836614ec29b853904660a64229852317c50a6629b85390a6a2fbc4c4852908ae11545fc80e12cf22fd2119c0350466329a0e8c5230336084c0e841b3806a30f461780090a7614dc29c853505a60e2465381b315522abc556894908b611642198437192e32d420f859d253e1db43a1829887130b4c61783890a7614dc28f8aad1792116c05c89de87130b4c01a8c3d185e14d4557831783623222169c5370a6a0b4c296852717ad0b4e617853b0a6a329c1698389062e2f2a1c4cca7006a30bc29d8537042607440cd8bc9062f111c180c433192d0b4e6538035185e002429d853705a64d8410981d103e6066c5e4845913fa05ca169c535172d08ce28381d682870c4480240358012125401a403b8b3208ca01acc2f194e00ec0b9867b0012167401a8ca70866325c223929f29c2324a01dcc2f006a00ec004840b183e0f1c4cc403b905621ec1698c970286329c01d8173886e32d201dc44700121674635838d253e4d9424990e0806b324400480350b3200344428835060232d418b8673192e183c94f84690ece1db400a891102e659cc6ab8449143d003629d8539001a0f5c60f804700760e22180c30108974f3460f4301801219fc1958c4d0b2650bc135826118f631642dd9032806b002465792af110a20d41808cb5006a307c1e3d00706563132180ccaf255e220446583170602325a18bc0090866125465343018cf6183c004859d0a6e14d494f84690ea6329c64481b70a390a66237846b26c211245308aaa806b32bc2c58299189a00d41b1937718b10b4eb37843518c60a5c65a429986560022136c4930011050e24a800881571a3c08c891c811f183c4e392da8097183429f40298a7214d40bb83ff26f2003629d85392c9d00260068c2f197609b465a8009194e10c464b8759005214dc29a804b0a3a06a49d480aa809732ec1368cb5001a30bc04788cd106a) (q (ReplayFast.packedGroup 6 0x18a450a444d897a12e40b58f36889713ac27984b901323cda224c0d101ee445c8cb4437a1aa1174381820317ed07de20581f6805b00b435e8ec4801b1c5c309800c883b56f457d43f7a0fe565a1f9c7690ede0f4a05ec2112346005405e87e503ad0fbe9528b3687d3020c81743d182be082c03883d0854f15a42b582a6875f17240838c5685bf19d4070802c8313270c0c4846e85531e5c3d2935c84a7364422e422d820a16d4162822d2b3e086c224844d08ba1e943cb82c50f3e0be439485b52b3e4be42c482bf2b92041c0748f8f140236446438ff116925034b73422d858a0afc6dc411794ce045a06cd4330839016e603817a80af145458c40298f8a036433f83af1f860ebc33f802900ae10ec2084057875e19c4512867f0d8a0a6c14a829f01b200a437e82c50cb61e0c02b85a526ae2634727805b0abe185c7db89151e4e0aa42ed88eb108641a42a996a1070e41ec78f405b8cfe00a41d7867100ae4d5c4c68e4f01b21b14512829505820b1402d825306f5016e2b9801504aa0d1411680411f662d244d985df2d12374202bc3af0e3219fc362829b0ce20b0406c80290f8a005402d8cfd00ae0fa47fb8e4f08d22bcc064891b06f633e4ae782df24c50fa667e8719002a038c22886c90839015e67e8719002a40ec12b86c900ad016e16082c50abe0fa402d903a87d319fc01482c50116393c2af86c50536036492585df122a374467c9460875f0b141d7845f1fc50ebe14a867f26b61ba484180d90dde36dc33887c5077a1bac14f82c10e561b14376829b00520b1400a814b07d2104401c83af2e6639521d7c2571b2e0e444aa83ef2a96257c75786ff075e14545c643ef940e2b7a1f4c9551e05052e1628fe280b7016c92492b681b319fc366872b01b219fc3e286cd2c4a0de414a833502964d7c634414ba92e1f14ab989b081b319fc3e286cd2c4a0a7c160843b00020de41778029058a005432d803f02a20c6c0a592b72752457412a816f01424c4c66b82171bb21c94b63845f0aa61ba493f937307d2391c67c8e67267e250c20d87f90c0a345435980d887d32bccaf689531e5d0d8e24b89611949015e02b8253083a11420aac7bb1b1500d614d840b02aa117c2048029006a0e0c3228e4706c6058c1364363805205541b18384806b05541f4836300690fa60aa8029070900d622f82c502aa0d8401a8029066a1a94160838323722bdc4d78ae315f50d8e18e825082ab102c00540358816002c0ff82c50bbe0ca41284029858a00d401f802908aa0d8c95b92fd0cbe449cb11832902a90d8e01a81ff838e070404c801501823722014c67f0f8a0b1401a8029002a1c949ad8329092a177c0e381c1249202642af844f081a246a014c0150dd60fdc01492b6806b0d8c33f87c5058a112c1f4879d0dda1c641fb8c7103fe00d424f43e9852a0a7c338867f0c660b141b1844b10e21f1400a84370e4a1b3436483e925c2406c1f792b725fa11cc1f9837b1fde123c8348db1122a333c0398a4888e711641f590ae87df00547db892b07de0dec16f891a87d319fc3e287250d9a0a6c31982c506c619142258871002a0fa47db80c10192113c1bd95cf12e22f1ca9e43e9875a33e4add8af286c719141f483630f8a19c422f845508160b1400a800b1eee1c6436686c925c20b0406080c906f6259cae783f9003626a21f4c3630f8a115420580150ad215cc2f488c507ca0fa4255906d0d9a11cc24c8c8d223e39d41bd44738dd6072c16280150582030406496a706f50d8e22f845508160fec338867f053e1f1437e82c50cb64adc97e82950536191432f87830c6610dc1e991270d9a1b241b183e5215e137c9af8ff5075a33e46e88f2920d2080c275855911d623cc452883503b6389a1b1c0152dc21d1c1d685330d6a3c9202ac05f00aa0f9c1b1446985361a62225d35b1566002a21bc61320d90fde3ce86ed07ed10ce7888ce08863069c100441d87a61d1c57843fdaa661c4a1eec82d0669025e7f7809687af032402243c78a36353a1e2cebf26e50e3610787bb00de134c1ba958f244246843c781e303be48621c4cadf14ea0e94577436399ca157a19dc31d27190c5e3e191808603041c208810901fa115c04c847704010be62cc89110bf10b4e7de924285a30e14076429981a2132213dc2a5059a2612138c7670eda18b4669426daaf6131426384d3175d001e0038f56848f001c32e421f800e17fa0b9c0072119046600388228207001c3ed4101800e208207dc0070f2103e600388e08197510c6ed831120d102ae4fa825a810f4244b6d405d848e3d9a020d2631256245201acbc7256d00362cc958d0b0d001e0038ca28013028c7ae4007800e324401a8009183e040462e400980ba00d4004802f001a32bc2dc8087189a01043908c7b061609ac14f8957002a32d46319595105602ac43d817307890106004867f009d003602e8177008214ec201800d192e111c52240ab80ba05dc29c8535106622ec26c404187f601742058c1f2cba32740bb8999026200d429c85350156087c0068c97088e413c26c8903117a118441a9007189a0104b4880ca815701740bb85390a6a595c447400d8156003465a40ab80120174b2e8c9d0862123c653405d987a00d402e80c1006a02840518009092637ec1778323193a325c6318c6f10ae322202ec0f90012) (ReplayFast.packedGroup 6 0x45414d811b20f21fbca6d84830de252bc213802703e20e0c19e849903aa421208dc11524da0a6c0918223012a0f940d984531f6a584c3e3924b0d721bb472a848f092a2a1425e87e317ce3ac40f8811b23a50cf62478fef1f6a421ca3d416b919e571421495df0fbe080208ac001012a0f9411185a10d82161c08a86cd08be06cc7da88e3053605ac48c8bd328f505ae14991f1058d025622f8461084605ac23c8e292d1e0254245833c812b11e400a837f0daa2c7c21181f123fe52c4930809523c60bb204ac47908be06cc2298095085238a4b47846128b64264208409588f200541bf86d5163e12e43d2879d012a125429684231f6a128430e83d7081e12e43ce8fb50f4a187400a828b12da0a5402243d785de10443c190091f1e2704b908be7105657cc45293eb1af24a1c6ca437f88f20254b47842303e211848ff81230366114c1eb87ef084e421c7da837f0c3651ea23cc48f2c2647fc0d984531f6a24641c18332884712ec25f848f189d0ffe3cb8793002a1b3436086d50366114c7da8001063a0e0c0b191ff23723f1c252942505450f5e24794b12d1e43e4208433da8b61042091c12306790e4e843837f066742d482788488247048c7da8266824724c40f490bb002a4d847da8c39066624c40f490bb002a14ac3e1936108a63ed43ba90c1097e048c79b85a2867b24c40f490bb002a3ed4a4783338d9e25d418b41b38a3e06ca13fcfb3122109ae3df857e847758fc6a441c3809a0ffc62386c2824b03fc30d40ef90d21fc44aa405794da015c58d40c5866e0cd4092834705d9030e0899268817b08748f740bba65a0e12047c29d018602ec04082f1053a038406180bb0102023c459833d1d8a0a5c13f80551f6a187c14f8dcf021203f44fb80ef081a02f43778ef329ba0c8c16a872b0e52165c3d8929f02a6169c5ac823f0442062c062961b17462eec0dec84f1665031639585c92c0e540c0e181bd1de902f6077808f053a030c05d808111660cf47628153018a02f2077c0c301760154b8340c581c20a5c08393ad0d9a0afc20494412556095c27040bd8d9a4baa05dc29d01860204070808f11660cf47628297020e01547da80bd018a1cac2ce96872ce603bc35a866d2cea4d7c64c8493075a40b40f880bb2a9503be3bf8db11e49031602a808f01c23b144598081018602f419e8297020e3ed420492ef132a183415f853f018a01a424b40c58b922b6c17983ad0cda34c4715826b1ae502f6070810707f6084406382bf1f3a3b0c7d580bb03da095c062859f0179031607487a881870204070808f1d8a041c02a8fb501865be4062829d053e373c08480ef2d163b0c0cd82f310be07ee3bf8ade81df21a407788451c7e092413640ef96aa19b46d440c5811e156a061c08f0ab60a74040808f01c20a5c08380551f6a03143bf8d2119ce030cb66935f0d69031607080fd1b9e0a7c04081071f6a023c3e588b31d8a0a5c13f8055160203142ce96870c1a22acab08ae51e4a57b47ef940916060c8c12b86fb03e20114ace86a6818b187c19b8151160203a457280c504921aac0fd40c59232095c7868d231e2e360478980ef1cc9030e0639560811f020406180150c62038402a808f093d030e00a80e11f6a020ca818631020e09fc02a861f053a0314204823b053e373c24990f10432493c2dd833304da47fc79980c28667398c199423b8c62038424b808f811e08ea062c29d002a03847da80832a0618c431b827f0c3e366c1c980c5057e0cce78196d110d65992062c39301c2041c31b86311b36104413f80551f6a03143558333090609ecadf439381c2041c6e78acc86671aac2548e4c818b324c24b408f820e023c3b381c88187109c4db405581c2060c061808100aa038422b82970a0e3ed430f8533092a124414e833318b60314a81839303863baa1c9c0e10102030c7da805509220a5c29988b3092a0cf414e83330b2e316c282840903e244040c580c50e8e129c76289950b92115c283861f215606f6a81813107264bac49387b103863c8c1eb92b9170a06f455043d786aa25cc551439385d602ea199c72b01d2041c208845700f633841fd87a912324d7c7f795ed0d563c8a061c08100aa038422b82971f6a030c3b9853326be1e14247829d020e10440748fb507f601ec67087a92bda336c23b40c381c23ed402a84570102540c14b85070c3e0a746e7810901fa0cdc19985331d8a22cc9af8b470386597c77580c31bd50cce0c180e08433396c31b8d870cd2308a0e4c9110b7a10420e1cc052a1a5aeca1d85c90e5635d202ac05501c20204076833d1d8a031c1088457052e3ed430f829d01fa070cb03872b236e17242048c5b1c060724b20922d00fe5a7a0e4c507039208645a382f316a6395c3058b5084330e4c73c41c381c203f414e8055010203b4459833d1d8a031c22b82970b3a0ccc71184950422041c07483fb2c82123c9d6842308222d1c8598deb0f510156070808101da041c15f80c70422115c07485071f6a0fec30f81c32df21e1424a8219217e0a741eb8acd082237cc0f287a900aa5b44b3286ab15ae33b20e1cfb5010203840768457057e22cc0638211053a42ac0e18f3b039e1e1c19b819b2ca5070e108810701d20fec0e18301018624643d44477982628644f99037142509ae1358ef488e72c8412d44699432))) (q (ReplayFast.packedGroup 6 0x321206ccb552aa62f12044d54916a5015e082876500ae071c0e0812503fe10440e69249005211ba02bc057028e03040e687230e3600a4924801508de03842f885eb01b2017202bc03f018200540a3871b039a4924014846f08121c5407087211b5617ac2f887230b920a6c0e381c1024a02c4098836102a2468c24b8dc913ea11b406c80891abe320c06f83c5191a055c4b883670e9218ec02b8e13135a34fc4ce8a2900de4dec513405790be015c2b7811700de4a720a3c0c1038e070400a803f070a549c0a38201071649da282c46d2bb211ba27dcc69066906be0d7834289ef0f2c15144f3a3be49541828c5689e3083c4ed44e197ee1ce478144db856a27d44e444d98e9a3f72047c2c5011d0a9e2b882a6871b17541c643d189960f4226bc7b9299100160f88004832b07c40ca44c5802a325225dc61309f512de378858081430044050426b8d8a09aa02ac67300a912d6230822c896719bc43a44ab8c6218d2146c001051909ce00a8272835702440d544a98786209a19fc33f16bd129e7a383d28887144422141978b32279a0cac197032912861b08dea89073554a1a447f9b5e12aa187cd2d1c6d0bde17b830f1b590bd66f38ed905ea177223dcb251dba2d4a23cd7372bd9108e28a952487ff03b4041853107eb58041c243e58f6e50fa1ebd5b7149d08ee11d89bd15c10ef63d39374848f1a943da85c9077a091a1dfc19905aa24ca1dec6d90e490e4e162845f01150dfe13d95ae814300840508c3e8133111c2af8d390c42154c2a8809907e90d26314892e81ff03fc1a4416182c243f210fc20b147d03d61dd864301ea082c5178a43148228e439a87b30c521b7c10f40f58c8603443f580f50ff6241c33387b91789029e053833da6720a8a199cfb303910bfe35c822685b704ec49d42d9990616120f7d3171fa633a201bcdcb03de00dc6b342cf8dde0b541d194f7057e04ec84142bb859e1efc363879d0b6e363211acbd51e0508ce2138cbd08510206162808101dd08c65ad8f0a84331344704946c822b146408a4189880611720c1cdd12a960c2c17a8e0c82f3338467f41718cc642748d8416b85b20cd2077c183023600543b8876b0ee605ac07796d50ed61dc40c1816b02360054703891882d70b14488959e828347544aa411b8282060c2958f03023600547038dba8283046c00a8e0702821dac3b9818882831dac3b990bc823719d408d412faa364ca4550411b8ee21dac48880150ee6086208ac1df02e24d02086c7950f3a1e948db89a8810f1b1404340c3a52e04448f34035806a1042052c67b011d026e2bb8a952bd9025e2c98f08812b0eb477540278366114c7da854509420fec04a83e707ca009c04b86fd2c261f1c36686c90d7200542478495025e161c2058f371fde1f8c300828f16ce238c05280c31b8a377c08d809a81871e0c26b81150236030c04d83112b4d030e26b88bd106a22d445281db1c6a4a1c70740a59e46374408d8c2105fe029204bc097018604342498dd0821b030c04b810d092a3742086cfef09323f2c7da810d1fde2464424410d812e025409181b308a65824ae295df084e2f4c1df87ef040215440b684b309320ca448c8eea818702540d984530262030cb0495c52bbe2f4c1df82010aa212cc24c40c3812a0f9c2298f370816009c7da816b018604340bb81791a3d030e02e848f1e0638dc7af8d3d01863da2086c16b012a009c2058fb507ce114c79b87830366151425083fb09b222d445e88b9114a20d4477810d091e0ccca218233149104360b58141012a009c205811b1f6a0f9c2298f370f061284086823504620c2c37b410d9c32043471a8ce90aba51d20b5c0971f6a41a424794b88283025c7da8be6825f1884ae295df17a60efa08dc03728a1026e3c180a5023604bc11a882b108605040bb8f551da23dac04d8ea4828334ec6a18d0b0c56344a097cc0d14f5046e3c18dc31b6637747498dbc814b02946ef84d9022b22d44528b0c814b029426c86cb1c8e3fa453d40a5917a2024af98140812f02941c18096814b3fbc2478557012e0ffc1c24097812a0f9c2298f3708c2005401383e51f6a025c0b694af1fde51bc249848f0aae1e4c3cb8799014a080415d82a3056a2272052c1230366114c7da95c50236384406583331bb601745438709036a3dba04bc095002a009c1f380970a5a40743ca811503e2065c0cc84bd1b924a8419680a4822b468c48d81d4812f118400a8027012a0f941f381231f6a025c24a84931f5a155c3ca87930f2e12f40f8839f075a1b5436081531b0a161cb998e90812f025400a802707ca06cc2298fb5012e1a5424784b30aae1e4c3cb80a50daa0cb4a5e92a102d6046c8f140a58366114c7da8392812f025420583e708a6005401383e5024606cc7da84990aa2025c3ce87a50de202940f995c5022a31f4022811b052a0ef208dc6d5065a161caee861c822b30dc08a40a5812a025c25b87a50f3a12642a8840b07ce114c79b8461004e048c0d9820117a6029497e812f067a0b6c4718ce12bd9029605289b1022b0cb41d640a584020e8448680a4812f12642a8809508a6005401383e5024606cc54284bd13fe025c0f881150f3e1a4c3a685870daa27a419e8295073504561e9839f07421a5ca9186152e31025e1d686c1012e0cb2013c4610246168404a81b308a6) (q (ReplayFast.packedGroup 6 0x9fa04dc00f058e022c38b871d01be166404d8ca92d9e406c3668955005a041408480fd2c224c4c216947a817f037c833409b802a003c163808b0b3217aca2082e30a7e026c366952281370e7422b84b28117003c38b871d01be534404583fb0bd6537434b822720d622ac30986cd058e041c2308457017e510426c91e3236e4d7c0f891d50f3640ec02388f70d8a068435a809a817f2b646cc816506b9026e17e8d3081171b3438b80df0b324c3c1ae816502d217e42dc893b222a5b3c38e82f929a2003c7718ff50e8a0e5416380bf01160cac14e823d1e7600442168be704a62452045c02d0545003e38b80df0b32003c0f6808b261e24ec1ae81f9057a0a0404d408b8b32037c007808b03db09ec15b91fc8117003c0f680df0e2e09342cc82a5059a17ac19d808b057e0d64366853f01be17a49d2829b0e3a0bfa1acc0e504f90bfe40092fd10820eb49c88561030628820f6c00f0bd6022c0f680a5054a0b342cc8697044e41ac13d82a309b20c8462141ed81be02942f5808b0b321c5c15282cd06760d640f682b70bc62d6456d82a3046e010cb208241875a2f9a045c2a5059a1c5c38e80df0b32003430982b71e59003e15282cd01be022c00794410481003e9e6800e848315dc29f400f8b321c5c15282cd011617ac19d82bf001e1c7412082b70bc658c4511853f2b1a006c3a382ed091a58c447180df07f61bf436689551e06347c17f8dcb02ee1bfc7788eed08fa3ada17fcc390b7e2482120c08b01be166438b82a5059a17ac19d82bf0e3a1b3417f8e550aee255494c918d23e23c0c68f81eb03f209046f7848909de35bc1d944ef9b9605dc37f8eea8913123c2ab846c8483102403f408b8b320afc987808b0b6a11aa045c0df0b324c3c045809b8d9a3b8a045c0df222a166415f871d261e003c38b808b249e037c88a8d1f0b3217e42dc82bf261e09fc833846f16223e24ac38af2811716642fc85b90e3a435c25086c704fe1c3c04d8b1108dd003e15282cd0e3a037c2cc832b05360a7414982bf0116003cae5930f0bf20be4b6784750b7207cc0f581f90c1213042c1839b0a820b3438e80df1a3e09040cb848909de09fa2c1c3211c5d0906781961318920902244cf891af63bbc21a8ef8801f0a4c15f808b05360cac15282cd0e2e1c7406f85990bd60cec007848903e607e430482b90f5e160c6e58f031a3e05dc8e98eea8b07037c2a0c6cd01c1003e2cc9631001e503a244c2a5059a037c2c1408b854a0b3404593ed24da00f471997310d75114686381ac884b17bcb0a432386464fea17ecef51e6a3cfc17e8e2a86771adc13d854081c74a14244842481bf1c841ee80e325d2005439083cb0b32114416281070676431c2fb85b908ae0e0c06f950f02ca02fcba844518cfe2694194831d002a1c842cc90c70bee53342db843b07060b1c06f81f9035a0af414180452b9d038e33f80e287bb00041c240e387ba0cec2cc8721218e4ba400a80e30796269441f838328b6037c00086d30b6e05a40b2845708a202fc1514451870610ec1e58fe102ca05a400a80bf008a118438696cd17cd0f762cc8721218e10ec00a89a5058e20fc1c1945b299a000418e924703f20af40d68283008a25c2071c9a50e42086c19480e32c82005418e87210b3219fc30040e38cfe0ca407182132d2214b401390a314d5038e0828721076a1664a668409002a0ca418e846d0b1e180c293902708a207e407183dd1235180e00a911f0c03037c1c144c9a8ca421a1f7c0d309910cee19d87dc81eb550c7ed8ccd01ea0fba2ffd0f90fde4562297c09920cd10c67c790d511da14ba16bc335018a0b5c4cd84308bf721a411a45f58aea15ec2b689fb25fd17a6a2090828bbb263c483922e8bb7145c85645c18f021e2433345bd93de2c3ca3c4087a8aa2f1a025c7bf010e567cad086eb00961ca2043c0151c0e021a041c0832c0916ee362900e8b6b0a048c645b3899606022d3c58b0bc1164e0528d0c8b1f07cc8c5402d8cea00b22c4c1d9205a51bcb5245879e0605d469e45838aee0af22c0c1f303d626fa2bbc65127ee195472a45718dd2160c2b685752dfe150454991af1b825682126c00f0032093467145678c821ef49044155899e03440aa42e18af60b8414844e189c21cac57f456199b646521f8c2c515fa0afc30f8a0b15aa0fc44178afa87e3282c047845b07e23a3c57643f1858a023c753861f08b62b5c9768aff051e1f1c1f88727124a1d9c459455d858a28fc551813916a5156e87880ef004915661628a688a770004335800f1ad114e628d881c8a6f4d4c8d845358da6270a08dc77702361de21e2c6ed29ad0bde1d581fe85eb177417a830d05ed0d2610380b906910b4607883c50a0e020cb00960505a114a63a1808301da580464f80ba878b0f14580851515f50f16580850f01e2492c1e28af903660e2c57f8a0b15ee133428ec3851e050f16925886902a25a4457c438b82a25a42078ca7501e2146c58040f187162bec8eb8a0b0a0e29d428883c515f203c43a1887915e606cc57b89af00e22bf41028aff163a1ee440888690da62162078caf9135e2bcc98c81b314162bdc078845915e90f162888af91f6a25721c5c51714e907fe3db890f243d051e3d087450e5e192474041418dde1b341bc924c822f24641c18f0281c3050443440df876a) (ReplayFast.packedGroup 6 0x3f41b3412b88b6118410a81d10f8e584c0c8812b020e393c0ce412b924a387c0958958833b116c23081d10f8e0854b09819109220f2c08281071dca123c1298d63000209340f6419188b608540e887c72c263b941298191249621941e582bf020a118408382c508ba2804192840304fe06744928e1f18225b1c72c83970d9a01045f342538c4234e4214956717a6080400c8021094d067623083cb020a041c0748a01064a06743148b9c833b0f2c0158e3d25ce3d3a0c8c1d11dca492c43283cb057e0414230845b020e0b1407484b501be5b3c742967f093a109c398819120b2094c5008f8f1fe209fc5c88b2b033a03541448b9484ff2f345588bd9167a43445f0425387960414083825283db3ac450641d1870a00041c183cb057e0414230845b054607b47f081d1063633248dc8461058a17f408281071c9e2c14126cf6518ca3dd20e8c45b020a041c23082bf07960e1400082a31fc20e0c16285fd03a20c746648e4f1d6228d20f6c105070a00041e5845b2ea107462308107079602a41c2403bacfe00ec2cd41c395fa18a498f41a38626570a0ced4cb1559065e170971505d5064e1628afc82cb1a241fb41238126479ca14411d935e386c5794117938a4f3483340558142015432640f59afa0fec05080f50a5e3e8a07ac3fb0c9a028685a80a5012f038c85a867b012e165c9878caa812f028404b40e3a16a3ea407a80e3011e0284045c08b15e503d604782c50c1e111c98e912b0abe1f0c31c40e3a0ce0286083842f2169025e85a8f05053a1bdc168408b9a3e0a74052905b03a21bda030d5b320dd015e02b94d4809f18a46f4400d809e0bbc06f8599001a19fc863806128de028408b8165014a0fec9e6808b0926246407a408b801a19fc03082cd02c9013e006867f00c2059416681650b320054030800d0cfe013c0a794b121f2048c236865301be0294863946f210e123c8cf84bf03f206b485a4061822e0034136808b0142045c0b280a507f64f342cc800d0cfe431c06f8061092a14ac071811d1a3e372c04b817703261b5c3f790ed0d223cb20c9c2ef074622dc8e98e5e823b038c03085510a3e14ac0b28015279a1664006867f218e037c13f83a30666516a071c00d12320594030855108a6003404584950a56123c071859927f60bbc0508117014a0fec9e6867f218e037c07acd1f1b96025c0bb88b71cc1038e050822b279a003433f804f0b32431c06f832d210e28c40d089a280c30594045814f0142029400a93cd0b32003433f90c701be1724030849301c6390408e86c10da6054c0c982952752457495b9565013e02740d188390aaa0ccc01180f51091064e229822b032504762ef90872169038e191919d2755018603081970aaa059424c869508a6022c0a780a5001a52a40718585150a4bf449440e3801a1a54a54816508a6028411580a512ba0a949af84b320350186006867f009e4f340cb81eb0b32431c0f4806109320284115801501be464c720835d0ae641543d2811d008a038a0cbc1650932114c050822b014a1664006867f218e037c498855729ea1e543cb832d025a41540c9811d052a07e41ae93e483275cd4494411d829e003433f859908a1022e04582130a5a0474851969114d504762cc800d0cfe431c02793cd0116084c296811d02ca4d84052801501be05440e085ff04fe212208ec11d03ad022e0a7800d0cfe013c2cc90c708da0b1c193808b1abe0ac499c85270a5206b4ab090ee829f045c0b2800d08c209b40b280e9014202941fd93cd001a19fc2cc90c701be51bc48c8d1f012e1d5a08ec14f0239028633f8197058e037c0068599299a064c1958015218e067401f80a1049a38620cec1970cfe0b1c06f81930656059405282a305024eac0f68e18832f064c1958165014a19fc15f810508ae158c7f08f8e8327045c0b280a5002a4f34006867f009e166486380df0326347c6e5817703860a6cae3829311f20ed485a848f032e43b4a7e8237033a121c16382d923a6268a16cc1952869070e06f8e190327045c0b283fb279a003433f804f0b32431c06f82d91c4a33a46d98e311bea37dc82d83070386064c71a81b5091e38e208bc0df1e060b6471b8599001a19fc863804f279a05941fd80a501be3c0c08b82d91e46398c69e8e8d00620b8c41987e700fa05d427e42e3860a00c4aca8f6a85b3003416c8868822f3c8c06f8f03001a583c08b42d9864207b208bc0df1e0616640068117064607b208bc0df0b32003433f90c71e060b8c00a827f05b20e8c08b42e3801a53f40f642d98b32037c0068f03002a19fc863827f279a0cb424c812d254251bc82a82e32ac2447cb48819b020a464c2b982d908d90b8e8e985871bbd0b36714945a854b037c34a849325420cb487c427fa7f61fbc264424d8cfe003406f8599076a431c2a14227814a5b8a0f6c67f001a037c2cc833f123105a61418c3e82cb003410d409b803200449ba408ba18e4632016d3bd15e9003633f800c801f28749c0400d801e0b1c04d802d002a1c742f5879f001a022cb8580a501be02fa04dc00f058e00b404d80a50e2e1c7406f810508ae35dca3d40bf820a51ea04dc08b2e1500b6045970b0e3a0be4045800f058e026c2cc85f902ca3f5c36681070b72037c05f8743005a3b8c93189a31df2123c27a940282cb1c5c38e80df249e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc52186ef207e54b416a83a304f22b24b4a813b173a08dc47b877e837b00eca81917e822b031c1b080470076540c0538077020e2a0459c8a1b06d22c9c08a82cf1651045690688d311d2411428c83a908c6082439a88af1316420431280b11b120daa063c077014e031c22b80470076540c08a8b392be22cb208ac077014e04543de80470076540c2a688d711f6234444c904b018e115c04783fb0dfa041c8158105032b174432185e51a662ea420995772222079c5004115808e586c03b40c7808e00eca818077014e1ef406381150a9a235446b880d11f606f40ca8b9c837b1ef401d95030a9a235c47d88d5101a06548bf8b2a832b3d2c50d881f164d045628a85170229031e0538077018e14545ce8a43027f09e459c411594062a0c13c8ab4818f01dc05387bd008e00eca81854d11ae23ec0638a1b1e9628d2063c077014e1ef4023803b2a06153446b88fb06f2045459580c7205504562688f02814f01dc023803b058a04fca8195eb03ca0654108854d11aa203408a80a71f1a207c5d68ef316e5045603b82c5027e57ac023803b2a0607940ca82110a9a234c82283611ca22f0c51f8aa30446134411781150f5604c4366833105920b540de422f8dde0b14a8694f705aa1e4c7f24211858a37320f2c2650422115c0478047007604fca818077058a08bc728893b28de0b2416a81e4845f0b141178413017d09961088457011e00540828077058a04fcaf580470076540c000837904ca09fc2a688d116e62cd4abc8ba484ff17ac2f8800115a21d1c6a6856284cb041c1628e67199610d4117cbc3166a2a8c6298ba4842304fc08396770822011c01d950300ee0b142f58fd727aa503437794dd059e0b240f2c7e9037b57ac2a788d117862a8c5c38867071d06561628b98827f0b1409f84570bfa00ec2ac8077069e041cb6880a717822c74111877b234234940ca86a5026202a209fc077058a5b440538bc109a63c0c03b82c5014e2f04a2c88d120962e9400083cb166a464413a8562814f0b1451f4077808e00ec08382c500ee029c57d8bbf147a04fc22b8b970c52175c03a81bd06c210740f296e32759079651e8b9700ea2efc550851b1ab214cc8f488511aa506f608382c51a8606561e596e31a4904fe03b803b177e1ed451e804715422bec0538ba30c8204fc30f83cb011e2e5c2eb80750cc2240447e88872096219c2038bab032a0afc65841959d963fecb0c8b84827f00ec03b8bbf0f6a2bec0538107057e04fc31481bd04ca350a09fc13f0c523c2209fc03b17462ccc06a87b506f22dc431491ba818f17249d640a7807628f403b8047014e1ed401d8afb15422ef42ea80c708ae2e8c32095f70c52146c5d9884711fa23fc82588e923a22e1481f94211961031e01d8afb177a1754b328107058a17f45cb80751a4a0f2c3148d5a814f00ec5df407780760b145dd40478422041c06381512c8250d40cd819500ee011c1e58001014e0932023c07700f2065408380c704fe08440a881e5008e50d40d482ef01d203b46e58d89045e3c1c68f82e1017e04fc90e8803075e4dfa170c10700f2347c6e581771e0508be07e803b020e0b14047829d045e157c670967713f901de0ca80c702a2075c283803b058a2bf403b80ed15f6282caf5820d0a9a235c47d82e10c3e023c14e866315e60bc499742e1941650d40838bd129de487422b82d99c9e2bca03bc107018e09fc108815103ca011ca1a819b2c820bbc07483cb000206740538a011f1e3ac403b4257879e291a0cac0c702a250d40cd810704fe08440f290bf2c823cec00a80fd057e003416c8195066a10242cf84fb04ae0d4c38a42cdad8a2f9a158cb010c523ce20cac2c52d9e041c063827f04220afc2418855032a5724acf8562854b158c7338cbf18c909fe11b8fb8845f0f2caea4223858a3a545cc41bd837a2e8a10ac2c514f2134c23441ed941e465c56a41d186ea5242078c0e91ef6348407841c398ce2d22071c03b10a1035e16282a3057e2c74b628da2811729f457e403b81c607b44aa82c508c207440fe810708b6035c2fe803b01160854b0982bb16762ddc98f81c30c5239420f6c2c508c2074406b812b0bf90746071808b01ae118422d81071c9e3a3c117891883232bfc26a94ea81c7064408380d70116347c20180e28323035c78140e381ae041c082808b01ea3c1a045c46101c6035c0458215058a541486b96131676312a045c0e308c2035c083808a81c70b1423081910bfa064407180d7057e08542308107058a54147818af3086624c40e88a4d07ae29443148f1883a32ffc5cd419da0b2053c3c141918322035c23090d70257312c377800d2499038e09580e30aa2088c06b819d03a215a42b986eb0586053c39641d188c2035c16295c918964eb41b2419d82560646071855101ae041410a845b28f63b94129412b88c2035c16285fd02562c74783412b88c25412071c461020a035c10a96132a0a038a06bc2bf042a118422d81d10256064425a8e8501ae0dec4bf91ff19920e5c6fc40d7842a0744b0982c508c206440fe812b0dda116c22684b51d0a112c2bc96cf01be0f2c0008379126208540828491020e011422d8621057e1d4435680d716ea0cd41518715191e23d20c8c1d1042a584c095966b091e3fbc86e412b842a0744b0987c7032204ac25a8e8509d6) (q (ReplayFast.packedGroup 6 0x4ce4232809908ae36ea03bc6c5000e01dc434808100ee0d843ff408180ee001c4aa4077803e580c0408457003e001c01d80771c0a0e140a94097ad122d2203bc08108ae01dc00382c5015202bc54c8b7f173235fcb448517012d02be0548077003e035c06d80af01de3de206bc077000e1bf4267851c815f02a401d9503010201dc00f800701b603c426880e10a92157409c88d511a2221c45f80d7015e175c53a40f18076540c00f82c5148228fc4fc8a2f04d61ef482e83a5031a28ec469873d208a3cc421a923481df00eca81801f058a03bc5208a3f13f228bc13587bd20ba0e940c68a3b11a20d5439e90fe81df00eca81801f09a21524468886701c20c5409c8303154a2a5c811826b153d038601d950309a21524469904511aa20340c2807515de375453a40db8eaa145c1358aa481af2a9454b826b234e2a7a057c45701b6104c1018405045a46ca054c03b2a06020422b80770ea6007c00382c5169228844b28963150e2d145a984d10a2e0edc3de905d11aa234446c8887117e02a45aa826b169e1a74a59873d082e02bc06b81650b9a18fc07d85b10809035e003808108ae2d24510810715be01d46a240af8c4e41640158f088153235448b84d10e22174c9cf923d0db61b742c88da68103007c00380811fc21df423285250133109c214856b16f1025e3de94828103001c03c801f070a00ec262855e80ef02040988077003e00ec08381051d6228f203cc01f017d01de00f800700f209ac292838500ed01e60408079003e001c01d81072672559c04b837b070a02ec3df8e050dde5824b198af108ae111c0088a4b08ca43648ef4097800e00ec04b904f08ae111c08b8a4a812f4ce400f90b5012e34e484b84290022109c2b5801f216a141c003803b020e0afcb428a77047a3c3a04bc0070076041c22b8447149603d462b4081807601e400f8007020e02046e58dfb10823c0ca3d90b50a4a10a422b84472c9a2e5a040c079003e001c01d83851c0a58cc040408f803e04144e04081803e001c3be91031ba23dcc6fd932717cd01e600f960280ef041485a405587f60264727404787f629648fd404180762bea00fc01f0b2e023c14b83cb000e041c16289a103fa4c3c02080e1094207c40f481f9168e0034b0383a08083007c08283cb00a9007e0478041008e2bcc1e58107003d011e0208007053a023c1e5810726960fc42798ade80830afc003829d011e0f2c30f803b020e0b14670967700824d2c03c969b1a6e13cca81847a8083001c14e83cb020e3384b3b8ce7057e042407e8105052e023c62b8047008224549318e151051011e0778096803f0fc462b4007800e1b4c00f4025820a028200fc10500ee001c02383cb0efa000400a8753020e149400f8cfb0706020420491ff004a13ea040c007008e0f2c00a801f19f6041403b80010ea6041c6568025863610c200fc007008e0f2c082800100ee1d4c08382c5003e41647c7824d21aa2f9c1928afd15e6174c0d1401f800e007c162803b00ee260c02383cb020a042407e82bf00020a8c08381ef004a005417785f50bfa2d8c39186fd06f21d141cc8d9d127e3e3c42590d480ef0414003804707961df4000807701320204135833c810300ec02383cb0002041c63f83830152544c18d80d680ef011c1e5800108ae5cd2023c0070076041c03b8081011e115c3be8507008e02bc08282bf28f6285c68f8f0701e2398413488c10a4a001a078c457057e001c2929684815f115c0478007058a0ed4af280be808f001c040808f0efa141c22b80f1047201dc023803b2a06005448c829b015e102437091ff063e149427d40af858a5b4401d966520ba234444c8107032606f486a80af0e0a2bfa0dec2c52da2104c15f81bd0baa07440f641bd95fe4ef48cb8b36832741744688899064a104c15f9381001e07445a0408180ee03c40038107058a17f40c996d112320a6ca828e4f265e3a3c22383250102438a0c9c03b02a736ec78140f1865e0cdc003855b002a01dc08282bf032603c43be82a3000e4c6c16285fd000e007c01d8107130651740bc80d481e3001c16280770bfa045401d8297010218c42af849702a652f4078945d088e0fac7168c8a81e30b142fe8007003e011c01d810701e2171c7888bd483270afc0828077000e041c04784570efa0a8c7f0850703262b3421b8afe8327115c7f0808f008e00eca818107058a1724a3d96652da2470c500817d001d01de0038571057601da08ac6372b250356082845c818f041477d407798c2001e023800701aa01dc06382bf14fe00eca81917f14e103560038b0100ee483446b88fb11a222fc44c80c70f7a001c08380d508ae2bd432087ad0c52198457c84630b922bbca1082570821035600380c715e618a415f800700ee282c26880470076540c86780c78326001e15f8006814f18a45e2400780ee011c053800701aa1ef401d95032c36153446a88d7122e23ec08a80c7007606f48bf8b36837b134c2ea83fd0f161c0208acbc509ae2ce206ac077008e586c0238077014e001c01d95030f7a153446b88fb018e0dd459b917f1789031e50d84d71481001e06380470076540c0538077022a190c0de85e50c860d8401d95030f7a2ddc5218aa717161bbc13c818d173a115c5d4961b01aa001c2a641bd822a031c1b080a700ee011c01d8107037a) (ReplayFast.packedGroup 6 0x10e604898680830afc01282c515fa01045058ad52e262c02002c00f029e0414012801f000e041c00281f1008636c41d6804719b20124b3b84111c9e2452024cce1070a0dec38c835e808f0014003802500860eb40d2800f029e041400f803b020e0a4c83e9079008e2454727855f0a6636fa023c105003e001c01d8457013223dc4944043801e053c012801f0076041c162804700860cacafc8afd0562308423b4043808e003c0a7810719f2010a023c00f029e041cadd82bf020a007c003967708222bcc023846519ce0dec1a282cc808f0cac04b8dd0800b003c0a782bf021203f40128007020e08040239677000a10447278af3146a2454673832b0ac1011e08480fd0402003c0a78105004a007c003803b020e011c14985a1065608f40088049012a02041d695bb2bf2205ca30856108ae0e145398be6812b0e6c1d093fb068e420a024c10901fa08040238293001e0094003837b2c2225541cd8094808f007c232800f029e04140128007020e010c6708cf906f60d1c1d6968326720932021c01f08ca003c0a78105004a001c0838db12b762bcc20892b117cd003e024801f020e001c05483852d8e003c1bd86ef008602fc0f88347073e05b405782bf0076011c733846526a2511c06a4047800e02a41bd800f003e041c1c286ef008602fc0b681f1015e0124084802520be035c2b480db008e498c73d40bf821203f41af80bf26d620a460140438086042407e82bf015200140039677020e01247278411001e4c4400f8385292e0414012803b058a11940708915059903864148cbf1305010e00380a906f659dc8ff82bf0212001407e800f081a041482f8043210a15b45b08f53194902be0578025058a022a06dc00701520dec0248109020e0c0452c82d8817f0afc08480fd020a007c003820106be336423293b50af62152057c01f020e001c054838506f61bbc02482bf021203f408282c5017e02bc06b80db04020d7c66c82a481b7001c00f8105057e02a41bd80bf015e035c0248107070a5b1c16281f1068e0e7c15240d7800e02a41c2837b0dde012408480fd001e103482f90850ad215b46c181f1060102fe00380a906f60124083838515221ec437796c7011e042407e800f081a04c4012803b2d5e417c1499085160e15b48db8d831d5e441437f40af803e001c054837b057e042407e8105007602bc42891b902da25fc66c8200815f001c054838506f60124b63810901fa003c20682bf00760a4c84291b712fe2142054c107003e0124003808f057e02a478880af0e563c0c58a80250076085457f40af9a4e3c6473484e0815301243958007011e3c0c01d826c811f0d84395886880930afc00382c5009217f404780a906c2255425086ef027502a60478007057e02a48dc837b015e041c08280f4815f001c15f808f015246e41bd8049001e43ac1798b488153023c16280490bfa1bf40838105000e003c87581ef057e02a4781837b0e3652d40e18ed11eda206ca2940a980760124428408f858a01240fe8007001e43ac15f810901fa041400f803b020e51345a38cd9040208840b68347011e3c0c7878b08811f0424003800f21d6041400f82c5009207f407e8b4719b25134100816d16460afc110803b020e4d2ca2988511d463db41868ade8093001c00790eb021203f420682bf020a009400f810708ae012411484651fc20acc03c886912aa17c42f5819717ce5d44500828702fa1bfa024c007001e43ac024837b12aa115c00f84651fc201e2024c409000e003c87582bf007647fc02482f300ee1bbc16d407790d23aea024c01f020e001c1c287230dde01241e985eb0be2115c46786fd020a003c87581ef002a119430c906b0d06435464389131f1d012622b8007001e43ac082801f09660a8a007c2bf021203f40828025003e001c01d82c5093a049c24f800f070a0dec024872300ee115c204885b23fe5a7c5f284dd03422f9a03bc007001e0e14024872306f60afc08480fd045a02a437391b88093012415f8007001e0dec8dc8077070a525c37780fd0212127409381050076157c047969f0af6073c0f8858f2cee0d7a047c2bf000e003c1bd91b900ee007c24f8105004a00ec26e80e308b901de00f8107000e003c1c2837b0dde03f4084849d024e0afc0828025082259dc02491b906be07c4180857514665a7c5c7968304810126003800f06f6127c24e810901fa009401d902d068e3cecb2f8200801f127415f8025003e001c01d8107058a03a4007872b0f9621a4781804907f6115c20896770f5208ac149858917e22b7c5aa8b5312b617545b58e3a80933c0c3958235198609240ec8bf0801f003c003807712aa372c24e81d9020a041c07a82311691003e24e800f0902001c03b89551b963c0c15f8fd703b2007c08380e907f6115c05f8e611a3e02640248177033a386417a8cf6801f001c03b89550b9203f4084849d024e04140548457001e2824b4f857b084e01e203bc5c901fa042424e8127057e041412480a9001e2824b4f90550d61003e24f8507004a00ec26e80790076540c22b82bf020a007c00381072d362f44047800f00ed02a624f80fd02121274093802500760b140fe822d09da5a7c49f84dd130502061d68dd080ef001c2ae4025800e009403b8384804b001c03b8869004a01dc0038869003e00ec2928f0300f2))) (q (ReplayFast.packedGroup 6 0x9a470e83071c5509a6188830b1de903561018f8a800b001406a41d3800a0fba08ec0050239005600a81d28477001411d4265800a160212fc0150b79095e00284f0849300543684245800a1412120c0151cfd08f600a82c28467001416f4231802a246a117c005053108b60028caa845700546b54229802a1e62102c0050409088e00288008443001423a4217802a366a0d6c0050359085600a8a64842300147db4209802a179a0fec00520c507b6002894683cf00144a541e5800a0dda0e8c0050add073e00289ec839b001420d41c7802a11fa0e1c01528c907060028cd6837b00544dc41a3800a3b7a0cec0052631065e00293a8832b00146674193800a557a0c2c01514dd060e0028e3282fb0054a20416d802a41aa0b4c0151f050596002915c82af00149944155802a12920a9c0151cb5053e00a8746828f005467a413f802a1c5209dc0150c9d04be00a8990824f00544ba4125802a25c208fc005058d046e0028216822f00144dd4109800a26ba083c0051399041600289d081fb00144e740fb800a276207cc005139503d600289aa81e300144cf40ef800a274a074c00513ad039e00289da81c7001423640db800a277206bc00513a901861ef9228801f338400680611a52003c67940619cd6018205fc0bf0b3503561499544812f0a8c7a096c4810b01bc070405b8cfe016c01c80d7058a021202dc035012e14ac06b82c5256e3fdc02d80e30016025c06b86d321e652ec16287c10cf60a6c014811f0abe036c1608383042e039c68082d7089e0352073c3610a0e04c401f831b0922335c72791b9101e055c5ea8e4721ea2bea071c525012d016e7fb80970a4a0b1401480db0582035c04b85070162016c073812f01d20dc457d80e3135d03a65de80e313b5016e162802901b60b0406b80970a0e02c402d80e7825e2d4407189ba80b70b14014811f01b6035c058812f00b6039c4d789d513ae276c2ec84cf2272511412286d90e5d039e16280b101ae036c01480970a0e0b0402d812f0536047c0718b3315f62ecc5de80d100e6063c2ec8ea11a4a33bcb19837d0bbe28146e340e381c62bfc0aa8ad481c701cc0798fbb11ae36ec2a4405b954a29d455089ab099e01cc02d40db81ae0b1495b8ff7007600a41c1800a81af14c404b40d58b4609ca04bc09701da0b1495b93a5058a4adc06a8035058a4adc04b8ff70015035604b867b2c2a00542128d071fee268204bc02901ad00ee002803b08b22e4457989cf146a01bc06980c701ee1fcc825814b0fea411445f88990f9219c404b8b9d05822cac8cc9191172a09d44d38b7f22322c4454c4097a6c22a6406a80970176110c3a18b9481ab1f2433d86d31a8e4edc5ca8a5b22d22dfa01dc0d5146a036c00289cf018e2e5c579806f01c22e6c2dd8b9d0f6e35b45c9803b01ee3eec46b854d23d25cfa01dc0050076273a070ce4928b1036e0028a99139e2bcc51a806f236228d454c8b97000a273c57987f70fea3eec406904511ae4834a2c8b9d17361bbc33f92b51692036c80f903d10a23ccc5ca40db8cf6051c6bf40d78cf60fd206ac3612a0a19fc7cf40c7841628d205fc00d051d02be002846e815b001423540a9800a0294655408182ba1b8c07c868d0681014e0e680fe806f00dc02993b3081e02a40408393058a426416080e7015e02b4214842b0e965072056c0150cf651ec4248f83178d00de02993b3081e02a41fd86fd05824d6c39580290dd649b48aa8391006e3c1c5038e19266e3982054c6710d02025643489552106249a040c4552765014e04082c500a6122c33d937705824f9c84c832d22aa499c151857305aa0a42040c151012a0cdc00693ad058203b4054946f07260b1403180808153025419b832d0d2e00341628e3327660e4c00a867b12320bb40cc91e301521e5420580af03ea51fc26040a992324ecc1c9840b015e07d425f4095a7660b14245845500a20b0427c829301da025411c803d275a0e4c16280630152020605780ad214e599435582d1010102be1368f0281530b1484c867b2c7a12fc25b879d0c8e50742144095881e4eca044c2ed0669020604087b7160102062a388d71f76083c07b80d115a901e60e381c1024901264fc951d14e9011e3e1811a808302e48e4403b81a20b045954017802a1d9c3b68911002e09c2012c1830596372c18882fb1c15007e010801102d1003e12f8d04800f51bc00082a2800b001c00281051ea5001e020801f000e0afc01d8f1128de25547818005001e053c0848105004a041c219832b21d257e468f8dcb02ee1bfa01dc005001e053c08480fd000e041c01d84112cee01242508697008e2d1a024c107001e053c01d841108ae08cc00f80788077007c002800f029e042407e80070076041c0248e4f2cee011c2fd86b9168e12847818b151611012600f800700764d2c4288f02808f3cec0cc83c8803f001c1c2800f0e321c7c002801f008e141c063956709765a2a023c041000e0e1437e82bf020a009400f803b020e0b140238bbf1786290c59c95eb041a04fc321854d173a4e044688457209622640ca4047800a003c35282bf02120414012800700760b140238bb5147e2eec39995eb041a153446988e90ec6022479d84952129011e31487b500920204599804717650206106804280931ed451d8a1b008f1ccc32190730ec1) (q (ReplayFast.packedGroup 6 0x14ea6094c6809b569c26182028067363c72395ec8013508408f4005806e03fa001c003279a347a001cd1f000606a407f8d7d000a372c0d88eea800b347c0028003035203fc6be803300123c12019ce190afa16b478480ff1afa3bac9bb8a07285e20c4473849509223c2c6758ffd1e0100260db8eea8007347c0028e190afa00cc6be8eeb0006014c07f8dcb0396071418887a704624f9c0858a071fd5000e77582951d3216b47848e190afa3c143af80031d724f9c7308a071092002477e80ff00f2372c18887d5294a076c1c38f011056092c95040339a3e001405880a1016216b415180331e0616b470c857d1e0e3e8c0fb8fe106325ba477e84411e0216ac251937707aa281c684888480673c0c6e58eeb1c3202c42d68f091e0e050c151882b0f9e10d477f81f71fc20c64b748efd08823c042d592c6800b0a6c68f9115014a3c242058efd078635f49f68e61043a013400282931d32024c19593d71dd6372c75c80330185001688a8f03081e3c1c9f680a508163bf404d8f0b1e121594780947b014213a421484550009023e0478324822f02e40f840b7822e056c5438207016e11040df8b53042e02e411281ed03e22d5a112c15b150e045c05c80b7037e2d4c0698b510f7a176a0adc0b7088206fc0ad924b01c5056e05b8441037e2d5410b822d02b6288405b81bf16a6045c80e8793229a506c2098225113e44ca116c0b7088206fc293821682b7045c0df8b53016e28845a8945911aa22c426985670826110410b819b044a13fa05bcb4b045a08d4229815b1cae2d4428a81bf16a618a402186a5022e31b42c685c9202e235c7dd88d5116220342f2863f0c7a1e2c51087bd046a258c4b28adf00de3f048e680b5016e078c0678243169a1cacaec837a8487131c0c08241a6fa12b211acb49037e2d4c11a85d715bd08d651081bf16a6012c5ab823511f618a43314235822e2d2403881bf16a6012c5ab87b511ae51b45a881bf16a6045c0258b570c5205c49258a86845b21a411642338baa08ba116cb55037e2d4c08b8a21045a2d441c68ade845b2d2c229822c845f3074a44878b127108b65aa81bf16a6045c5a48a2103bb174c3dc84d503ba242448f962b2b1507763fe88131076078c90841bf837e08b45a5845503b908b608b8a21041606fc5a8822d16ae0f9446b8fbb01a608bc07b422d8096045c510822d045f01bc56f422d837e2d445108b5528b2235c7dd811704164122112c471090248fc5a641dd83ba2d220dfc1171442082c22f8b4900e21164338867f16960f448248b4d0fe61fd445f9045044a012cb3580bf16ae28948da8a870172524c28d81bf0e9e2d12112c1171442117c5a48071041611645a590490fe622fc3fb880d07a22d3433887c916aa090c5a186f907a646d43988a87044a06cc5a742258a222f7a10bc11716a62d3c5a58fa1113223f410b8f8116ad085e08b8b4f16a62d2c7d0889911a24f1c5a888a30ffa4d840208a86841318a4287843c83e3034c72141dd96a2077408b8a2128da235c7dd883b022e03441608b2483db07b40258b5483db045c0d98b4d14422d4c99e8ade83bb1eec3db8b5502b7012c5ab40b38a3243f446988e9208a234443388dd0f6e0edc8e8838f031a06fc39a886d01661d8c345815b04d6040c067812283571874120404b83561b1402591030e7e1d040ee8209015d0776362963700970f2c33d804a83b3472c57e4041840e010208ac2390229070e32b835880570f2c01541ab814a13120c4c545045d03160f480c482f3082c0ee415385de392a094c033035504866b081c2815318a451f408f83122802023c0d30e660a2200dc2d30799005e05282730036005c33d83cb1f6a011c92686eb2b3d011e00d867b1f6a17f200dc047014a4454052829d002e0f2c395801b0cf60a5c1798b5d011e0dcc37b8ae0811f1cac7278c171ff6421c7834017811e18c42ce83cb002e085c143801b0ee61db42ab81e9291a421c14f80a0811f19ecb7c859d0cf60f2c1438ec5253e18440528233051e011c7a280ac808f19ec08f401b853a011c052808f0036548c1e582e90ada19ec090930f0e5602a4090808f00360ba434d856d0aea0b940ec89f1097a4b040f882af1bad0486047801b05d215d4a91867b079604840f6872a8243011c047801b05d215d41e580a5222a434c0bc90871e05011e047801b05d2548c34f83cb0d364934843867b0796011c76240a9a10e08d200dc0a90252006c047867b04e2096c12a91bd1165023e052828707960acc625808f042608b409082970cf6054c762957305d64d7c6d085530531054e14382b3045a0f2c625812102a61cfc4e14153845a19ec158815282431a5c90a82250ae6054a047c28707960acc625808f0d2e24c490a408f82420f2c14391150566312c33d808f0f0e08ec5ae8d2482430a1c11683510cf624c44598ec5024241047364121824219ec143893111660acc047822d06a20d4ca6a8c392076410415b87a307a615441e580a08323064458242b3879604ac9b342b1849e047a14cc30905322d52152ccb924850a666d48b691f221c1c7c242878cf60294057427f9ffe09e60f090ac84e719ec057423f847e463209fc6ed027d0976a2c88d5122e218426987bb06da0574a11825d10de494a138c2e505ce006c9a1426b8776034408042699bc2) (ReplayFast.packedGroup 6 0x47fc9cb8214815b00041988239052600f416e801880d30a6c04d8183007a4fb4028806900024dd418f8bdb015a029400c93c1123251ea056c03d27da060c056406980020aa40564051807a4364028843b0e55014614d829300a20e04843913b0ad6026c052806924e251ea034c1e70141014601e937500a24fb40c1809b09f210ec1ae800b00d20434b2441538ebe1d747bc414b850a47c20a1c7f91a5504be2a2801e824f1e247d84009823619043da810914ea034c10380b925ed00160028008824b00140ec411f800a2e62045c0050115046e0028afc81f7001410f40e3800a068206ac0050445030e0028220815f00140d640ad800a07f2054c0051639028e0029740813f0014113409d800a5b4204cc00528cd025e00295ea812b0014a844093800a1962047c005166901e60028ba480ef001407d4075800a2a8a02fc00516e5016e0028bc080b300145dd4045800a2e1a01dc005176900e60028a3e805700145d64025800a02b2010c00517850066002811e80270064064803f007200ec143804b0536004c292919f2c023ccc1c2886900ee347c6e58f0304d205dc33c81b51dd5007e00280ae8027006401f801300760a6c00f80052bd2012c4348f03016e1e1c0129523048a09b200fc019007e00ec002804b070a0e0c369824509f500660228295003214c483a8ae725ba4af4292801f00760a6c02c84950da61b3c35e800d27220094010813b025e0dfc54440218ede1da4143804b07e600ac37a81c90041016602280190a620a6c0a980b7000a00ec1438e87008a006429888db013a0a5495e96ef092202bc0718cfd07c209f408a812700561bcc0d14045800a006429888db013e027483a803b050e011424a8c7709223a1c08d81c100b220e425c80af07be004202cc005069606b2022c0190a6200ec0258045070a1b4c19a40458096046c0e083470705006601d8287009658041c28018804300145ea8dd304762d746a84019803e03b401d82870efa0034b0082950536011400c8021013e028c6fd8ae7225a4e4401287d303f5011607688da803f0a5401d801f0a6242e200fc005023e0a1c64f93e7003e30fc0d688db03d6468a01dc29f0a56012c14d963704ce46740228013007200fc9c88385007607ac4984045ac6e14ac8ce826726c2012c14d92dd11b621049c8809d01360e1401dc0052c6e003418b87410d9e14ac64f82670f86012c0128869035a347c4728411047500ae093861d2d61005600280a91485004600280e2801704941ab4007846e08e42e196b0800b001c22f8004800f0054003805b0cfe002cb3694468017001c366802a800b002c015828d0cfe0044002867b00be0056015800b051a00ea003c02b0016001433d82c1070600543e480450df247fc8dc91e90c8a001c1338671161d011600a800b0876016c01d845f032100ee005802b000219fc00880050cf6093200ac00b087600ac000805b0cfe0044002867b002a0934355401580160e0c21d802b0002016c33f8011000a19ec00a824d19fd005601580050cf647fc322800700160b048dc831b0df2000433f947f008a0554145801480570b0400880050cf624a4015800b070a1f1402d867f06f62a4421d848f1fde01e422c85530076016469b402b80160dec1c286ef0f8a01d429e867f15221b1421d802b000a104422f86710c8a406c0478533092a13dc364964104bd023e002801125a101e6015805b0cfe0044002867b049a2c2203ac00b06f625fc1c287c50cfe2a4401580050cf60a8c56e8291003201d422a83fb00160e1433f86fd087600ac20883f90b4a00140f7867f002219ec1268c33064901d6005867f087600ac00880050cf6093402fc08f15e500ae002800b0cf6004403a82c10cfe4fa4047805f0822517450083250cb60dec19c802b0b1620dc4a74075800a004433d867f00ea4454047805e80eb0944005405f801600ec1bd405b8022001433d845c80ab01cc6a840358262075a005c00b0ce21a041c991150816103c00880050cf651ec22e8095275a24648ff826c802300d40088455029500d633f8011006a115488a84471c9d00d6008867f08aa015401a8af30582000488a8e47069a016a01ac0350022116422a805b0dda214202dc0350582015400087c50022192c002867b012e0f4a02ac0110cfe111c22a9115000a19ec02a837b203200ea02ac37b002219fc22a911500aa00ea029c10900ea03c201bce0902f500d600884550cfe111c88a83831c9e00ea008c0051fc24bd401a8001013200dc008842b0e9653fc1c2837b0f8a3a145398a90806f00d400093f321b20e141bd87c5152100d601a84290136002a01ac00b000a00f41c98037006a017c05040359fc24d7c33f80350d0200f402980370726016c02fcd3902360ef202dc0050cf62842029c0370cf6014c2bf847880a700f433d926b1a8e00dc23c40358e561b34b7e40338a2e14da014c0cf01ed00160148005087600a633f800b005200d402d867b07ba0e0c1c2833900760bbc727830f2b76014c22c844f088e00cc03c805f02c62f5406a8d3d27be20aca948e8280bf017c2e29149238251545e3956a80f3393c33d805d17aa19140b14033806a00a400583830076393c02d95bb00a6113c1c283dd068a0c6c1a3831d05aa00cc5e3849e80a70e141c183dd0bda014c16a82110065)))) (q (q (ReplayFast.packedGroup 6 0x282c0a680ed09a603841c1806500d6078c0ac815f00362bdc05a864100e1036613a808b0212046c1408ad5025a134c505408195e6022c06c808b0dfa02a410d811d0101036626a8a0a8117040400f81091416082c08d82d102022bec82e88d1117e0364580862918da010c2c686a50b92022c5778735084618bc2f2863f0c7a0d2453a8aff129a25441fd91ed0d1252cc0a893ad15f20cd4b6383790a4e066c95085008203046c06c8b010212022c577834914ea492c57f40d980962bfa05ed1e114e9022e00c942101162be2048c0d91f01022e57f81090236022c57a809115f6005c9258b01008e29d2048c11b01162bd408480d30f7a02440348a748123046c084808b15ea282c320820b15fe3e6c081408b8212282c1058aff02360b440458afb20ba235c47d809114ea3e6c580862922c631b40218ad50b921a94b63957081230424505820b02360b4482e88d3208a1ef40c7825900d217cc0ba81e302ee0194781408b8212046c1688a0b04162bfc00b924b160229d40ce87b50c5220148f98485050205045168413087a22548a3400988a6002457a4081a22a3542038caf514160574aec8aec80cb0474084820d0f7a1514048806509a6511c57f86ed00e2020416890ac81031514a23810901a62bd4aec837b05a2164c045917080e304243de87890c86190456a8af529ae0f7c2408d5f15f2104c168827909cd0196048810900e20474032806b129a254410683610f7a151492980bd0036074c0668af5010202dc1bd81352bb21f643e88af711e221f408084af26620f642d78c1c82031e2c372958f0b4e5602040c0bd15fe042492188d711f6235443088d106c21ef4929820d06f22bb4040810b0266044453a834105421e2c08140bd821202441b087bd24a60474032806b129a254410685450dfa0e0c00d81d3045e033457a95d915ee1b7c62a84af0226331a048c10901d60474032806b129a254410683610f7a02f4921925311a2235c46e809110ce23ec2e48c2d0cc63074117878f0c762bfc0808e850be217ac087812902fa30ec0a7812305de2bbc317915b15f102f608480eb023a08343de854509a6511c57f86ed017a04ecaec91e923fe2bd457c83cf2086507c2e4850b2bfe2c0209dc545023a134c57f94470dda02f40b3820d06f6067415081038bca2c0205ed4470162190457a95d920c20dec4b7819c812303ac038811d00ca01ac4a68951041e05dc92188d511a2235c46e886111f602f43c5878f0c8218fc0808af5021e024404087d12bb221f457b83d9095d02f60bb924311aa245c46e88d101d601941078103021e04d40b980b715da0de405e8afe820705dc92188d711f61ef433288d5122e218446880eb00ca083c04080bd15fe1bbcaff8a7c817b04c44a6895106c21bf41ee838505de04a4081878d076e3f2457786a522cd02d607580b515ee253457984a9088a576457a408180ca01ac4a68951041e0d841c18aed0dfa0ee40ad80eb020602443ec883d11e20204616813b183902061dc806500d6412c3de8219041e0554321812d1dba0ab404086050b1602f20aac13b02a9056e032806b0f7a0864107801b031203343ec883d11e204ecac781558cca162c9a685a90bc104ee3c5863f035d04de0e78a0b04662902096c49b2485048661a8018810f2cfc6d280871f0d043629c8907125a44fa06cc98f120d03560fa82130a5a08a489e83e707da009205dc041213a4472059c06f04b102b6841800d2c0d028687e88d3208a083c0598137131500a603380288127172c31f938280d302e42ed403f856e024a01ec03d2229005e01f86d30a561f0c0348017015a0284424895d1d3902b601f86d30a56005c8ce953d0f86155c0f480690d8a421c8cf835a80d3251401fc52b2c6e1f0c052802510b23f3c8788a530aae0d8c0f48976801700fc5e280e700b6002c552806920622cda034c03f178a039c02d800b154a0d24a108b88801700fc5e2800b177a095c02d80a70a2a405c46988d7112623ec8b18b370a4e007c0088069016210f4209819f1abe02361f1823080d3149c02d800b007e2f145de8257202e235c47d9163166e234c4748515284255845c480d918f100fe0058bbd01ce016c01f8069154a25ac59b808d034a46f2046c05b0f7a039c5c4953123c101a601f874307d203b43cb80ba80c741744698893223618f444d843c807f002c14385252c01002e073805b00c62e240058aa506922f143a1853500162a940319531016e2e2407380b9040e01a41db81b3175e29040af81390372206440a880d0206034c5d38453173601c42d9400b80c6016c9b080a70716005c06c819b0a46409410981d52d22468c02b803f018212c49da8ef90016421a034c063171206345528a4103be078407381b3175e01a45d384531736132cb48813102f101a602d8063171206345529361178a1ed405385230316039c220864101aa1e4c2818413235244ca031c05b00c62f140d2874f01ce508459b864301a2458c47e904b055609d41d04063834a1d3c04687c30a423e548ce909f212e18c431b86a1025a3f843bc813b0da608aa028c063000500f6028803d00c64fa4001403d80a200f49f4826524d616849f682930032003406191f102421f3448c405185260a6c01e80a509f2026c0c193ed00a2000411c8069093a0cc435080ad05da) (q (ReplayFast.packedGroup 6 0x4e640018b9f28ae0352013cbc5014e2edc5d387b50bb9008e007802f002e00246d08453004601340138bc5176e039c0238ba6804f01943149519120e21dc44b8027006302e421f4027820a1eb406b402380ee01d4010807900761eb44618fbb0081003e229924b004e41d49d280090046492c013829b006200fc3529075001e04ac80a403fa0ea029407f80df082210040288e66806300649258027005e0a6c01180310f3e02b483a92dd0f8e26d41b1816500f6154c4cd4031802e0294013829b005e413c004924b052a015c2f585f1279a41d496e8da100461f1c03886830af61ba411e83d3057200fc74580311d3e01ec0b281a707620802018d07525ba1bf403d899b0aa638e45248f250062326a03dc16f02820d1c05b94d50279015e3e396c7292e06aa013c453249600bc00b8027009a02e403b80db020a024406b404d80ea2a9c54d8091153d009e00b924b004e03d403a8aa7153608140f840278f8e00bc011924b00ae009c4628017014a00242a9807d0dde05045488253249a02dc026945500f6006415a8d1b040210346fd817d034d01f62a987c7118a029403e8019009a0adca0984730be213640be814707a5013600b80a500321f1c4628d7100fe07cc82982b9009a3e3c130826314024f34192404d8f8e005c052803d082228045f385f1009901fe05280190296071c03f8725279a28041308f8f018600040718be680ff1e940a3871b0186168a03ec8c51a7210a421380ab01ba0062013c7c7002e029435284950d9a009c05b855300f7081412989c1027203c401c8a43022e28da02bc0230f8e00bc052961308a607ac00c89292672577c5428429057a0d8c38b809b0801009e03a8aa7153625a454f4023805e002403e80230dda1f1c2298a85017e009cb35805723fe437202bc0a508160932013c0bf0032102406f85eb0be21bb43e391ff00fe5a3c9ea837b03f2052c0b694bd29860612011c07d005e002400c80bf052a008c01385f10bd610248ff807f2d1e4f541bd81f902960af40b694bd298501363d781cc804f10ec22980a52cd61044733807b0926009a011c0bf0876006403e86ed005e1f1c2298a850012008c1099249018203240b481c5027e42ec26d84090099008e83a92dd017e10ec00c87c70102059402b82a702821b3480a966b118a1024a588022810302fc00c807d005e009e37687c708a62a1405280810d9a009c05b8553019502063e382a70dda114c54280a52cd65c340b6827b09b210248ff807f06f607e4062407da49600f4376802f0f8e114c54280a5054e0a6c05f905f0002005c5f38eb117b900be0d9802e80e317c40b6827b22c901ae01080db1c422ea2032c0db01762ea2017c02f00ca01d400b802100ee147c229807900821fd48229119008a45047f0935e80cb00bc10280170012019403580db154e2ec4037815f23621fcc7dd88990a3e01c42298ba880e3036c0699133082645045c583b7031a0462035c065005e0814004801900d601c4229810480e303d428d86290f6a190433288ff11d24744a10810680d718a43da806f00d65c0c2298a9a80d702e41a481f108a650845c04065805e081400b80f1148627e405c81f108a628da028c3f9216615cc81c804c805f148c924800b002e0024a6281b3071600bc0108a4301b64cf45d8402f8012551c1c28003002e02940178629002a01bc03b402f816e1aa4aa3838500a2000c00b802f1e36172483c84011be100be05b9547070a1aa478d90f91e31002608d808b010200bc57d801716020b44004806b15f218a4052838b00c901ae0178afb0012282c10982d1002e2c0404080a50116046c314806b099a2bdc2968453004e2bd47c987032bed01ae08d802f15f6005c580862900120b4404080a50a5a3e1a032c6fd070a21a42968f14801300bc57d801716020024040402f85a2282c2a2808b005e2c0403584d30236042487e88d511620a1c04080710c52522c57b83df1ef900be04584d3005e29d408d810921fa234444c820f029a01941174071879e01ac08d810921fa235c47d88d311262c04314916315aa357c209843880d71514008402f8236042487e88d71f7600bc0208af4805f01c4577818d0236042487e88d3208a17cc098896b15aa06a40178af900d60e24af688d51162022c03e841f0842024c576825d1415024e04980e5088e02d40069270816b0454b58824f2069024e35f816a80fb020404586fd0956357c0e183cf07be0f8408a8b1708ce09240b596b0805f253408d808107f604244a8896b15aa01c457790fd11a222fc8d384132966063446b8fbb11a6411446a88b101161ee4020825900d217cc20c8af5005e033c0898d5f20ae0f3c1ef95aa80e3046c08490fd11ae23ec7dd88d3208a2354458808107f6022c3dc894d12a203640b0935f15aa2be4049818f0082096403485f315ea00bc06780cd0b6a01c479883db082611c40898d5f20ae40841e795aa80e300bc39b873b0b82173c46f88250fc21f64099807c80d7046c084806b15de001457c807121fa234c82280b514ea063c92d40b5823604240358aef000a2be400c820f243648e4580407180d62bbc0028af9003214342858a7524362c02035c11b01161ee408480bd0212083c08d82d120ba234444c88d311d231e458081491e4e019608d8109041e02041fd808b0dfa) (ReplayFast.packedGroup 6 0x74c4fc8039127a28dc921801b11a6033444985150c5210f403184130216357c046845c803b001c00e8008800b001c0048005003b036c0378a42800b006400980050352001c00481ff28420732007c00f0031005e04b802101b62ce47299242801f003c0038013012e002400b806f01d601a44fc4017800a03d2007c00700260034004800f03ca036ca1081070e6a01dc0588423074e0f0405b400f8162083c0378a4300725084517873508460f0437f40078026025c005800d050e002400b800f041e4eec00c8029003a00b401080792956235446b880d1f7603dc07981e3016200c4210841f007235740c08187016e04c41b083692c82017c34394a3000e30d2016c013001e490c46b8fbb01e602c446a880d054a078c004800d002e0064014801d012e083c0088031082600b48bb8527002a00d40c0402d8a0e1454ab08a431aba02da00ec0972776083c03a8a9b154e586c3148fbf016200c42099176801f005c06d80f50032004ca1081070e6a01dc3148b7d074e003c05b4017802e001606d80770352004c81b80050325005e00980970059004e00981a9001a01640748017004e2efcb31801c804f012c005401d8f6a18a428d810c802f00340748009002e01bc51e4017803a005c001401d801a004c0d4800b00962efc02c80e9050e10ec314851b20620d246ac8b33170a50842994017801600340258bbf002601640748361275a172400b4013801a0164074800b050e002451e8aa100de020c5df80270026000c0a893ad279a013a009c033001a2a8401380290026002c0418bbf01d2002451e806f00b20a1c21d80011a5600dc3668151066a054c314801d19be33c47bc8527120a41542ca8d4a806f0004005800d050e5a040fc816903ea3eac15181bd05060062019c00d154201640058083177e1ed40748a3d041600240378032804f003402c800b1542020c5df87b501d228f4105800900de009c019cba30c525c0a013c00d147a03a4004806f2d36000c1bd843b00162a840418027003100a6006801e804f34ac75781990051004e006800b1542020c0748009147a01bc009969b000610ec1bd8d2b1d5e06640138019005324cc1a285b4804f03a410580591746412465087f7079e20348ff914f1755004e006800b154228f4074800900de020c5df800f8016003414386cd001e10ec697400f8016003414386cd05e200f4697400b804e0034004800b0baa003c009803301e228dc01493a68067002400680270016003c00981e509a60e347bf8104802703a451e8e211745003e0058027001e0034004801301d2599451e806f267a000c5d595d90705004e005800d03ca009c0078009002617541ba838d10c64e7407c95d901dd004e006800b012a009c00485d503ca03c4014905d18da45e40098a1a8053145c28a89f907fe290a009c0f1001e00340058095004e00242ea81e5002a004c01495d907be432c1c18d5f01da104c4fc851700d202e49c181e11b021e242738c0a8053005401386230c4e250449e80f1001a002c04a80090baa07941368a392486563c09b870b0dbe235446b863f029a01244588fbb0a2e01a412c80b90052078c066806d048209fa005c00d03ca009c007800901ce2904037800b176e2ef43de80e7278e142412c88d122f23efc7638aa5117e2cdc05881e101a62e9c0188413228a469c5e2921b171100c61438d5f08162802017c50b006100b61078032804f003402d8059001201dc1078099010a00e2007c00d1b760024007807700b2047c02d8099006e00e2007c00d222a36ec054821b0012003c07380551735003e006800f01d259945cb81dd1479003e006809503ca44546dd80a90436153cac788d50f16245ca16950500463542006c00d001e002401180fd004b01bc51a4023801201cc02940178c5205c2006c00f001a086c01380a91a8100363e380270046003c004800d1a82175c00b8b9d01fa407454c86290172350c14f8cd0801b00b4012800d07610096013802d001a00643e38023001e005cb0985071dc2009480e849d01ca195c04f847106ce350c376862907a6036c5538bb90e6246c40c788c709c900b60179613092200b401380191a7a1f1c011800f002e009480e80e50cae027c6a18629002a036c5ce8aa7099602e45d88cd1204202ba017c027005a154c10980171a7e027c7a88197149100b601682130aa6009c011800f002e00246a08d3f0bae00645ce8a990a262e54a108142805b1f1cb09802d092a2a42016c00f0012008c0138d410bae03f40638017173a306c09887c716da28d486b815d1a3e05fc1e5837b1016350c19482471a89009e00791148047008c013803b036600ac28f80770012003c08f8073002e00849259115007201d426583c6804f01dc004800f023e01cc07d8023249601d40c780170042144c03b80b92362442c3f987f5075622fc82280b72ada06ec3668144804700e403b800f222a002408f807300b6086c0548e00801f114c011800f005e005c004802700ee01e401d80fb00720274037800307060e1420a802100ee412422487f3011e22fc1df944f0089009e007802f002e0024013802d00d6290a016c017005e003c01380090c525464483802d020a263c06b402d802e00bc0078027001200b45d08a3a805b005c017800f004e00243dc85d50046385c51b802d00de))) (q (ReplayFast.packedGroup 5 0x83c04b83e50a2a235c7dd801700de13442638fc12362412405883c115362a6454e86ed00c1005e28a820f07ca1b3404b8039002a17948bc8c6d0f12286c2e4916f28424eb4b6391d306f2214ca6281510111000e0138013000e083c04b800900060f9428a8017007200542f291790f12286c8b794210dfd005e0098007041e000c1f288d71f76235440685150012009c00b80b7012e01bc1b78fc101ee02c40f193f102621a8a001c0b7000e009c002800d00124ae4521969923d201bc1bd8002802f02dc04b961b002e0bdc05c8022802f083c04b961b0a9a01d4553862922f21794540878922de50841d64007800a004c00380ef098e03c2003c00b0026001400b80d7000e03f401380db001a1bb403b922907be0794af88104802f00140098017000e03f200bc01701ea009c06d80770026025c002800b001a18a400c801b0bba041200dc733003602dc03b81e501e2108c26383a701de041cb4095d903ea0a0452f401b81e2131c077815103ea5a0200bc02701b61ccc009850b00ee025c005800d0352055c0c79037196618a4798819503260414021841300321a9400f81c3231e0072003c4d101e100160138013001a002404b8005000e540c564854b11aa203400d801700762a7c5dc897d130200940f18a3b00de09dc0c081871f7e02dc09881b102660d841b480a116de2e0c4c9803d1a55009604b8069153d005e00b80210026025c00680072a060014564854b11a222fc03a914708260a1c299805c802f005c0048013000e2a9c00d80b3148500761408a2c8037036c03b801780260034003800515920a1c29986291f0d001e0098097001a001400b81d10a8e235c47d88d311d2224c46888bf01b6035c39980070052002c14380090c521994ac28761003219042e486a5020a006c2099339234e08248a2918d020e02c40c58c352ae224cc29d9090803703946af845d0e560f8420580b1010d005e00380050026025c00682870012490c46888d7117e3eec00d80171772228400e841308ba02c4011cfc1148500761078097234e2e2cab88a430e6247340f084e68037001400988a1000e004c92188d31126025c0068287001e18a422e84130c0d003e31480b1087d001e0028013012e008401d80a3000e104c00980770012003c7e08038801f003414380b108b9001e0098077041e491446b8fbb11a222fc8a281e1024a00e2002c009000e001400780730049003e0028007004603f2002c007002600341438009001e0074002807703ca145482e862911a65614449826f087a104c22e829b1151001600c80070012019c036806f0026083c00e8005001e137c04b800d050e) (q (ReplayFast.packedGroup 3 0x39cc8bc8c6d008600bc50d800f0b921a944fc872b2d8e10ecab886ff0002048473340178006004c003820f004e025c005800d001222842a688d311ae224c47d8011002e290c51d8039002a31b4021954f0b921a9451a802f0e5657644fc803706f5005e0098007041e009c45080970a9a235c47d8fbb11a222fc46a8861000a0034004806f09a23f0407b80b103c2078c068801908e2005c5dc8b9500762cc4aec85e500622dbc3c5933906d208fc1a14019801600341e2801e802f441c27284e3024e0082001c013000e083c0138005001600340048003002e008495c8a430dda48a403783cf025e32841ef8ba8802f) (ReplayFast.packedGroup 2 0x9c0068005002e4ae442880030026001c10780970012228400883e511ae3eec000806f098e3f0407b802b016203443148607165e104c0184001800e0024009800b041e009c0068005002e4ae41f288d311d2224c00188a1012e0a1c51d8039002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39391 : (runProg 6 (evenMask 217) (s39391,get4 s39391 0) p39391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4919 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z5865,Z1828,Z1828⟩,⟨Z2700,Z7187,Z2700,Z2700⟩⟩,⟨⟨Z167,Z3647,Z167,Z167⟩,⟨(R u86 Z1051 86),(R (R Z5091 u32 32) u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2110 106),Z6479,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7356 u34 34) u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3828,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1297,(R (R (R Z5267 u32 32) u84 84) u96 96),Z1297,Z1297⟩,⟨Z2344,Z6776,Z2344,Z2344⟩,⟨Z3083,(R (R Z7646 u34 34) u98 98),Z3083,Z3083⟩⟩,⟨⟨Z587,(R (R Z4535 u32 32) u96 96),Z587,Z587⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5655 u32 32) u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),Z6978,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),(R Z7809 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R (R Z5992 u34 34) u98 98),Z1912,Z1912⟩,⟨Z2755,Z7236,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1121 86),(R (R Z5144 u32 32) u96 96),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2189,(R (R (R Z6550 u34 34) u98 98) u108 108),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R Z7444 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R Z5309 u84 84),Z1323,Z1323⟩,⟨Z2377,(R Z6824 u108 108),Z2377,Z2377⟩,⟨Z3112,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),(R (R Z5727 u32 32) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2576 113),(R Z7027 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R (R (R Z5010 u32 32) u76 76) u96 96),Z922,Z922⟩,⟨Z1977,Z6163,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z7267 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3735,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5178,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2241,Z6667,Z2241,Z2241⟩,⟨(R u106 Z3001 106),(R (R Z7583 u94 94) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4079 u32 32) u76 76) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1364,Z5486,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6845 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3152 127),(R Z7729 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4820,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5750 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7096 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨Z973,(R Z5045 u76 76),Z973,Z973⟩,⟨(R u104 Z2074 104),(R (R Z6310 u34 34) u98 98),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2880 u40 40),(R (R Z7333 u34 34) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3767,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5225 u84 84),Z1274,Z1274⟩,⟨Z2300,Z6748,Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z7624 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4375,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,Z5574,Z1394,Z1394⟩,⟨(R u49 Z2515 49),Z6889,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,(R (R Z7756 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),Z4877,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,Z5787,Z1797,Z1797⟩,⟨Z2671,(R (R Z7133 u34 34) u98 98),Z2671,Z2671⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z4925 u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),Z5870,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2719 49),Z7199,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3661,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1058 86),Z5107,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2116 106),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2920 49),(R (R Z7360 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3832,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1301,(R Z5273 u84 84),Z1301,Z1301⟩,⟨(R u38 Z2350 38),(R Z6782 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3091,(R (R Z7650 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z591,(R (R Z4542 u32 32) u96 96),Z591,Z591⟩,⟨Z1452,(R (R Z5661 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2541,(R (R Z6987 u94 94) u108 108),Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R Z7845 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4976 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z6028,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2767 38),(R (R Z7243 u94 94) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,Z5149,Z1142,Z1142⟩,⟨Z2210,(R (R Z6556 u34 34) u98 98),Z2210,Z2210⟩,⟨Z2978,(R (R Z7450 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1330,(R (R Z5443 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2384,Z6828,Z2384,Z2384⟩,⟨(R Z3120 u108 108),(R (R (R Z7695 u34 34) u94 94) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨Z1510,(R (R Z5731 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z7031,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,(R Z5016 u76 76),Z940,Z940⟩,⟨(R u104 Z2006 104),(R Z6192 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2837 127),(R Z7285 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3742,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨(R u106 Z3005 106),(R Z7587 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4150,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1371,(R (R Z5532 u32 32) u96 96),Z1371,Z1371⟩,⟨(R Z2476 u40 40),Z6860,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3163 127),(R (R (R Z7736 u34 34) u98 98) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4825,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5763,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7107 u94 94),Z2647,Z2647⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z149,Z3593,Z149,Z149⟩,⟨Z980,(R Z5051 u76 76),Z980,Z980⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6408 u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7341,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3774,Z353,Z353⟩,⟨Z1285,(R Z5232 u84 84),Z1285,Z1285⟩,⟨Z2326,(R (R Z6754 u34 34) u98 98),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z7631,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4426 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,Z5583,Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R Z6906 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,(R (R (R Z7760 u34 34) u98 98) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),Z4894,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1801,Z5828,Z1801,Z1801⟩,⟨Z2679,(R Z7165 u108 108),Z2679,Z2679⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4931 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5956,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2733 113),(R Z7222 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3670,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1075,Z5112,Z1075,Z1075⟩,⟨(R u106 Z2169 106),(R (R Z6535 u34 34) u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2940 113),(R Z7390 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R Z5288 u84 84),Z1305,Z1305⟩,⟨(R u38 Z2357 38),Z6792,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3095,(R Z7681 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4550 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R (R Z5709 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R (R Z6992 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z7850,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),(R Z4998 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1932 38),(R (R Z6064 u34 34) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u86 Z2788 86),(R (R Z7248 u34 34) u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u88 Z1158 88),Z5154,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,(R (R Z6560 u34 34) u98 98),Z2229,Z2229⟩,⟨(R Z2989 u42 42),(R Z7480 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨(R Z1337 u94 94),(R (R Z5459 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2393 106),(R Z6835 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3124,(R Z7710 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4776 u84 84),Z688,Z688⟩,⟨(R Z1525 u22 22),(R (R Z5742 u32 32) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2608 49),(R Z7042 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,(R Z5020 u76 76),Z962,Z962⟩,⟨Z2029,Z6223,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z7290,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,Z5191,Z1259,Z1259⟩,⟨Z2260,(R (R Z6721 u34 34) u98 98),Z2260,Z2260⟩,⟨Z3009,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4211 u32 32) u84 84) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1381,(R (R Z5538 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u104 Z2494 104),(R Z6875 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3175,(R (R Z7740 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z719,(R (R Z4851 u32 32) u96 96),Z719,Z719⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨Z2660,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2660,Z2660⟩,Z3319⟩⟩,⟨⟨⟨Z159,Z3601,Z159,Z159⟩,⟨Z990,(R Z5058 u84 84),Z990,Z990⟩,⟨Z2083,(R (R Z6412 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7345 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3799,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1289,(R Z5254 u84 84),Z1289,Z1289⟩,⟨Z2330,Z6762,Z2330,Z2330⟩,⟨(R u127 Z3056 127),(R Z7637 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z568,(R (R Z4514 u32 32) u96 96),Z568,Z568⟩,⟨Z1409,(R (R Z5604 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u113 Z2529 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R (R Z7764 u34 34) u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),Z4900,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,Z5855,Z1812,Z1812⟩,⟨Z2687,Z7176,Z2687,Z2687⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z4936 u76 76) u84 84),Z811,Z811⟩,⟨(R u38 Z1880 38),(R Z5988 u94 94),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2744 113),(R (R Z7228 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1108 86),(R (R Z5138 u32 32) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6540 u34 34) u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u113 Z2952 113),(R (R Z7424 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1316,(R Z5303 u84 84),Z1316,Z1316⟩,⟨Z2364,Z6816,Z2364,Z2364⟩,⟨Z3101,Z7685,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),Z4694,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,(R (R Z5714 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2569 113),(R (R Z6997 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z908 86),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R Z6128 u94 94),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R Z2800 u102 102),(R (R Z7253 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z3729,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1165 88),Z5167,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2236 u108 108),(R (R Z6566 u34 34) u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z2994 106),(R (R Z7568 u34 34) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z471,(R (R Z4006 u32 32) u96 96),Z471,Z471⟩,⟨Z1341,(R (R Z5463 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6840 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3137 63),(R (R Z7725 u94 94) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z692,(R Z4783 u84 84),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5746 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7057 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R Z5034 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2064 104),(R (R Z6255 u34 34) u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,Z7304,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1265,(R Z5218 u84 84),Z1265,Z1265⟩,⟨(R Z2264 u42 42),Z6731,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3018,(R (R Z7596 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R Z4234 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6879,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3194,(R (R Z7745 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4856 u32 32) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1788,Z5780,Z1788,Z1788⟩,⟨Z2667,(R (R Z7128 u34 34) u98 98),Z2667,Z2667⟩,Z3325⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R Z1044 u22 22),(R Z5068 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2104 u42 42),(R (R Z6454 u34 34) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2900 88),(R Z7350 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3814,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R (R (R Z5263 u32 32) u84 84) u96 96),Z1293,Z1293⟩,⟨Z2340,(R Z6768 u94 94),Z2340,Z2340⟩,⟨(R u127 Z3063 127),(R Z7641 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,(R (R Z4530 u32 32) u96 96),Z581,Z581⟩,⟨Z1424,Z5611,Z1424,Z1424⟩,⟨(R u113 Z2533 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3226 u94 94),(R (R Z7768 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R Z2696 u84 84),(R Z7183 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z4920 u76 76),Z758,Z758⟩,⟨Z1838,Z5867,Z1838,Z1838⟩,⟨(R u49 Z2706 49),(R Z7191 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R u86 Z1052 86),Z5101,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2112 106),Z6482,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2912,(R (R (R Z7357 u34 34) u98 98) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),Z3829,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1298,(R Z5269 u84 84),Z1298,Z1298⟩,⟨Z2345,Z6777,Z2345,Z2345⟩,⟨Z3085,(R (R (R Z7647 u34 34) u98 98) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z588,(R (R Z4536 u32 32) u96 96),Z588,Z588⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5658 u32 32) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z6979,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3233 63),(R Z7811 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4969 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1913,(R Z6012 u108 108),Z1913,Z1913⟩,⟨(R u38 Z2756 38),Z7237,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5145 u32 32) u96 96),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2191,(R (R (R Z6551 u34 34) u98 98) u108 108),Z2191,Z2191⟩,⟨Z2961,(R (R Z7445 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,(R Z5312 u84 84),Z1324,Z1324⟩,⟨Z2378,Z6825,Z2378,Z2378⟩,⟨Z3115,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z659 79),(R Z4747 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R (R Z5728 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2593 u98 98),(R Z7028 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R (R (R Z5011 u32 32) u76 76) u96 96),Z923,Z923⟩,⟨(R Z2001 u40 40),Z6168,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7278 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨(R u88 Z1218 88),Z5179,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2247,Z6670,Z2247,Z2247⟩,⟨Z3002,(R Z7584 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1366,(R (R Z5510 u32 32) u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6846 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3153 127),(R Z7730 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4821,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5751 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z974,(R Z5047 u76 76),Z974,Z974⟩,⟨(R u104 Z2075 104),(R (R Z6311 u34 34) u98 98),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7338 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R Z5227 u84 84),Z1280,Z1280⟩,⟨Z2317,Z6749,Z2317,Z2317⟩,⟨(R u63 Z3031 63),(R Z7626 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4377 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,Z5577,Z1396,Z1396⟩,⟨(R u49 Z2518 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,(R (R Z7757 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4879,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,Z5823,Z1798,Z1798⟩,⟨Z2672,(R (R Z7134 u34 34) u98 98),Z2672,Z2672⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z763 15),(R (R (R (R Z4926 u32 32) u76 76) u84 84) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),Z5871,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2727 113),Z7215,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3663,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1059 86),Z5109,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2125,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R (R Z7361 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3842,Z406,Z406⟩,⟨Z1302,(R Z5274 u84 84),Z1302,Z1302⟩,⟨Z2351,(R (R Z6783 u34 34) u98 98),Z2351,Z2351⟩,⟨Z3092,(R (R Z7651 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z618,(R (R Z4544 u32 32) u96 96),Z618,Z618⟩,⟨Z1453,(R (R Z5662 u32 32) u96 96),Z1453,Z1453⟩,⟨(R u49 Z2542 49),(R Z6988 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z7846 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z864,(R (R (R Z4980 u32 32) u76 76) u96 96),Z864,Z864⟩,⟨(R Z1920 u102 102),Z6055,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),(R Z7244 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z5151,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2211,(R (R Z6557 u34 34) u98 98),Z2211,Z2211⟩,⟨(R Z2986 u42 42),(R (R Z7451 u34 34) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1334,(R (R Z5454 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u106 Z2386 106),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3121 u108 108),(R (R (R Z7696 u34 34) u94 94) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z676,(R (R Z4757 u32 32) u96 96),Z676,Z676⟩,⟨Z1519,(R (R Z5739 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z7034,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R Z5017 u76 76),Z941,Z941⟩,⟨(R u104 Z2007 104),(R (R Z6194 u34 34) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2840 127),(R Z7286 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3746,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1236,Z5187,Z1236,Z1236⟩,⟨Z2251,Z6714,Z2251,Z2251⟩,⟨Z3006,(R (R Z7588 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z495 106),(R Z4206 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1375,(R (R Z5534 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2477,Z6872,Z2477,Z2477⟩,⟨(R u127 Z3164 127),(R (R Z7737 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R (R Z4827 u32 32) u96 96),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5764,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R (R Z7108 u34 34) u98 98),Z2652,Z2652⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z152,Z3595,Z152,Z152⟩,⟨Z984,(R Z5052 u76 76),Z984,Z984⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6409 u34 34) u98 98),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2886,Z7342,Z2886,Z2886⟩⟩,⟨⟨Z354,Z3793,Z354,Z354⟩,⟨Z1286,(R Z5235 u84 84),Z1286,Z1286⟩,⟨Z2327,(R Z6759 u108 108),Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4428 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5587 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,(R (R (R Z7761 u34 34) u98 98) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4895,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z5829,Z1808,Z1808⟩,⟨Z2681,Z7168,Z2681,Z2681⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z4933 u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z7223,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5114,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u106 Z2172 106),(R (R Z6536 u34 34) u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2943 113),Z7392,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1306,(R Z5290 u84 84),Z1306,Z1306⟩,⟨Z2358,(R (R Z6808 u34 34) u98 98),Z2358,Z2358⟩,⟨Z3096,Z7682,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4552 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5711 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R (R Z6993 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3248 127),Z7851,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R Z5001 u76 76),Z888,Z888⟩,⟨(R u38 Z1933 38),Z6104,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2790,(R (R Z7249 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z249,Z3721,Z249,Z249⟩,⟨(R u88 Z1159 88),Z5155,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,(R (R Z6562 u34 34) u98 98),Z2230,Z2230⟩,⟨(R Z2990 u42 42),(R Z7482 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,⟨Z1338,(R (R Z5460 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2398 u102 102),(R Z6836 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),(R Z7720 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,(R Z4779 u84 84),Z689,Z689⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5743 u32 32) u96 96),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2610 49),(R (R Z7043 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z963,(R Z5030 u76 76),Z963,Z963⟩,⟨(R u104 Z2061 104),Z6232,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2849 127),Z7291,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,(R Z5208 u84 84),Z1260,Z1260⟩,⟨Z2261,Z6728,Z2261,Z2261⟩,⟨(R u106 Z3010 106),(R (R Z7593 u34 34) u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4212 u32 32) u84 84) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1382,(R (R Z5539 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u104 Z2495 104),(R Z6876 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3177,(R (R Z7742 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4853 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1782,Z5776,Z1782,Z1782⟩,⟨Z2664,(R (R Z7123 u94 94) u108 108),Z2664,Z2664⟩,Z3320⟩⟩,⟨⟨⟨Z160,Z3602,Z160,Z160⟩,⟨(R Z992 u24 24),(R Z5059 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2096,(R Z6450 u94 94),Z2096,Z2096⟩,⟨(R u104 Z2897 104),(R Z7347 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3800,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,(R (R (R Z5258 u32 32) u84 84) u96 96),Z1290,Z1290⟩,⟨Z2331,Z6763,Z2331,Z2331⟩,⟨(R u127 Z3057 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z569,(R (R Z4516 u32 32) u96 96),Z569,Z569⟩,⟨Z1410,(R (R Z5605 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2530 113),Z6929,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,(R (R Z7765 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4904 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z5856,Z1813,Z1813⟩,⟨Z2690,(R Z7177 u94 94),Z2690,Z2690⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R (R Z5989 u34 34) u98 98),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z7233 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5140 u32 32) u96 96),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6546 u34 34) u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2953 113),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,Z3862,Z429,Z429⟩,⟨Z1317,(R Z5306 u84 84),Z1317,Z1317⟩,⟨(R u38 Z2368 38),Z6817,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3106,Z7687,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),Z4713,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),(R (R Z5715 u32 32) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2571 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z909 86),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R (R u38 (R Z1947 u34 34) 38) u40 40),(R (R Z6130 u34 34) u98 98),(R (R u38 (R Z1947 u34 34) 38) u40 40),(R (R u38 (R Z1947 u34 34) 38) u40 40)⟩,⟨Z2806,(R (R Z7254 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z3730,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,Z5168,Z1167,Z1167⟩,⟨(R Z2237 u108 108),(R (R Z6567 u34 34) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2995,Z7574,Z2995,Z2995⟩⟩,⟨⟨Z480,(R (R Z4008 u32 32) u96 96),Z480,Z480⟩,⟨Z1343,Z5469,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6842 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3138 63),(R (R Z7726 u94 94) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z693,(R (R Z4815 u32 32) u96 96),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5747 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z5042 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2065 104),(R (R Z6256 u34 34) u98 98),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,(R Z7321 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3763,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1267,(R Z5222 u84 84),Z1267,Z1267⟩,⟨(R Z2265 u42 42),(R Z6737 u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3019 63),Z7604,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4238 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1390,Z5547,Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6881,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3195,(R (R Z7746 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4857 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,Z5783,Z1789,Z1789⟩,⟨Z2668,(R (R Z7129 u34 34) u98 98),Z2668,Z2668⟩,Z3327⟩⟩,⟨⟨⟨Z164,Z3642,Z164,Z164⟩,⟨(R Z1045 u22 22),(R Z5069 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2105 u42 42),(R (R Z6455 u34 34) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7351 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3823,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1294,(R (R (R Z5264 u32 32) u84 84) u96 96),Z1294,Z1294⟩,⟨Z2341,(R (R Z6769 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3068,(R Z7642 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z583,(R (R Z4532 u32 32) u96 96),Z583,Z583⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5613,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6971 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3227 u94 94),(R Z7787 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4911 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨(R Z2697 u84 84),Z7184,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4922 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1839 u34 34) u40 40),Z5868,(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u49 Z2707 49),(R (R Z7192 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3651,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),Z5103,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2113 106),Z6492,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2914 49),(R (R Z7358 u34 34) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3830,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1299,(R Z5271 u84 84),Z1299,Z1299⟩,⟨Z2347,Z6778,Z2347,Z2347⟩,⟨Z3086,(R (R Z7648 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z589,(R (R Z4538 u32 32) u96 96),Z589,Z589⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5659 u32 32) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2539 113),Z6981,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3234 63),(R Z7843 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4973 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,Z6019,Z1917,Z1917⟩,⟨Z2764,(R (R (R Z7238 u34 34) u94 94) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5146 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2198,(R (R (R Z6552 u34 34) u98 98) u108 108),Z2198,Z2198⟩,⟨Z2965,(R (R (R Z7448 u34 34) u98 98) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,(R (R Z5420 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u106 Z2380 106),Z6826,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3118 u108 108),(R (R (R Z7693 u34 34) u94 94) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R Z5729 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2594,(R Z7029 u108 108),Z2594,Z2594⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3519,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z925,(R Z5013 u76 76),Z925,Z925⟩,⟨(R Z2002 u40 40),Z6187,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),(R Z7283 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3739,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5183,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2248,(R Z6683 u108 108),Z2248,Z2248⟩,⟨(R u106 Z3003 106),(R Z7585 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4146 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1369,(R (R Z5521 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2454,(R (R Z6847 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u127 Z3154 127),(R Z7731 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,Z4822,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5752 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7102 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z146,Z3582,Z146,Z146⟩,⟨Z978,(R Z5049 u76 76),Z978,Z978⟩,⟨(R u104 Z2076 104),(R (R Z6312 u34 34) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7339,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1282,(R Z5230 u84 84),Z1282,Z1282⟩,⟨Z2318,Z6752,Z2318,Z2318⟩,⟨(R u63 Z3035 63),Z7629,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4379 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,Z5580,Z1397,Z1397⟩,⟨(R u49 Z2522 49),Z6901,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3201,(R (R Z7758 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,Z5824,Z1799,Z1799⟩,⟨Z2673,(R (R Z7135 u34 34) u98 98),Z2673,Z2673⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z4927 u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,Z5872,Z1854,Z1854⟩,⟨(R u113 Z2731 113),(R Z7216 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3665,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1064,Z5110,Z1064,Z1064⟩,⟨Z2135,(R Z6532 u94 94),Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z7365 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1303,(R Z5275 u84 84),Z1303,Z1303⟩,⟨Z2352,Z6790,Z2352,Z2352⟩,⟨Z3093,(R Z7678 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4546 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1455,Z5697,Z1455,Z1455⟩,⟨(R u49 Z2543 49),(R Z6989 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3243 63),(R Z7847 u108 108),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u22 22),(R Z4987 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1922 u102 102),(R (R Z6062 u34 34) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,(R Z7245 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z5152,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,(R (R Z6558 u34 34) u98 98),Z2212,Z2212⟩,⟨Z2987,(R (R Z7452 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1335 u94 94),(R (R Z5456 u32 32) u96 96),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2387 106),(R Z6830 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3122 u108 108),(R Z7702 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z682,(R Z4770 u84 84),Z682,Z682⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5740 u32 32) u96 96),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2598 49),Z7040,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,(R Z5018 u76 76),Z960,Z960⟩,⟨(R u104 Z2009 104),(R (R Z6195 u34 34) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),Z7287,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3749,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1256,Z5188,Z1256,Z1256⟩,⟨Z2252,Z6715,Z2252,Z2252⟩,⟨(R u106 Z3007 106),(R (R Z7589 u34 34) u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z502,(R (R (R Z4209 u32 32) u84 84) u96 96),Z502,Z502⟩,⟨Z1376,(R (R Z5536 u32 32) u96 96),Z1376,Z1376⟩,⟨(R Z2478 u40 40),Z6873,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3165 127),(R (R Z7738 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z4838 u32 32) u96 96),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5765,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,Z7114,Z2653,Z2653⟩,Z3317⟩⟩,⟨⟨⟨Z153,Z3596,Z153,Z153⟩,⟨Z985,(R Z5053 u76 76),Z985,Z985⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6410 u34 34) u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2889 88),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z364,Z3794,Z364,Z364⟩,⟨Z1287,(R (R (R Z5236 u32 32) u84 84) u96 96),Z1287,Z1287⟩,⟨Z2328,Z6760,Z2328,Z2328⟩,⟨(R u127 Z3050 127),(R Z7634 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4470 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5598 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6914,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R (R (R Z7762 u34 34) u98 98) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4897,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z5831,Z1809,Z1809⟩,⟨Z2684,Z7170,Z2684,Z2684⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R (R Z4934 u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1873 38),Z5963,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),Z7226,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3675,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5116 u32 32) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2181 106),(R (R Z6538 u34 34) u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2946 113),Z7395,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1307,(R Z5299 u84 84),Z1307,Z1307⟩,⟨(R u38 Z2362 38),Z6812,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3097,Z7683,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z645 79),Z4634,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R (R Z5712 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R (R Z6995 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),Z7852,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),(R (R (R Z5002 u32 32) u76 76) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1934 38),Z6120,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2794 86),(R (R Z7251 u34 34) u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u38 Z251 38),Z3725,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 Z1161 88),Z5156,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2231,(R (R Z6563 u34 34) u98 98),Z2231,Z2231⟩,⟨(R Z2991 u42 42),Z7486,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨(R Z1339 u94 94),(R (R Z5461 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6837 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3128 63),(R (R Z7723 u94 94) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R Z4781 u84 84),Z690,Z690⟩,⟨Z1553,(R (R Z5744 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2621 113),(R Z7048 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R Z5031 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2062 104),(R Z6252 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2850 127),(R Z7296 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1262,(R (R (R Z5211 u32 32) u84 84) u96 96),Z1262,Z1262⟩,⟨Z2262,Z6729,Z2262,Z2262⟩,⟨(R u106 Z3011 106),(R (R Z7594 u34 34) u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4215 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1387,(R (R Z5540 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u104 Z2500 104),(R Z6877 u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3182,(R (R (R Z7743 u34 34) u98 98) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4854 u32 32) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨Z2665,(R Z7125 u94 94),Z2665,Z2665⟩,Z3323⟩⟩,⟨⟨⟨Z161,Z3604,Z161,Z161⟩,⟨Z1023,(R (R (R Z5062 u32 32) u84 84) u96 96),Z1023,Z1023⟩,⟨Z2099,(R Z6451 u94 94),Z2099,Z2099⟩,⟨(R u88 Z2898 88),(R (R Z7348 u94 94) u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,(R (R (R Z5260 u32 32) u84 84) u96 96),Z1291,Z1291⟩,⟨Z2338,Z6764,Z2338,Z2338⟩,⟨(R u127 Z3061 127),(R Z7639 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R (R Z4522 u32 32) u96 96),Z579,Z579⟩,⟨Z1414,(R (R Z5606 u32 32) u96 96),Z1414,Z1414⟩,⟨(R u113 Z2531 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R (R Z7766 u34 34) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),(R Z4907 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,Z5857,Z1814,Z1814⟩,⟨Z2694,(R (R Z7178 u34 34) u98 98),Z2694,Z2694⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R (R Z5990 u34 34) u98 98),Z1897,Z1897⟩,⟨Z2750,Z7234,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5142 u32 32) u96 96),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6547 u34 34) u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u113 Z2955 113),(R Z7435 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1318,(R Z5307 u84 84),Z1318,Z1318⟩,⟨(R Z2371 u42 42),(R Z6818 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3108,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),(R Z4737 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),(R (R Z5716 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2572 113),(R (R Z6999 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5008 u32 32) u76 76) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6131 u34 34) u98 98),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z7255 u34 34) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,Z3732,Z275,Z275⟩,⟨Z1181,Z5169,Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R (R Z6568 u34 34) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z2997 106),Z7577,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4077 u32 32) u76 76) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1349,Z5470,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3140 63),(R Z7727 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4816,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5748 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R Z5043 u76 76),Z969,Z969⟩,⟨(R u104 Z2066 104),Z6292,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2860,(R (R Z7322 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3764,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,(R Z5223 u84 84),Z1268,Z1268⟩,⟨(R Z2266 u42 42),(R (R Z6738 u34 34) u98 98),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3023 63),(R Z7618 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4326 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,Z5548,Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3196,(R (R Z7747 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4858 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨Z2669,(R (R Z7131 u34 34) u98 98),Z2669,Z2669⟩,Z3328⟩⟩,⟨⟨⟨Z165,Z3644,Z165,Z165⟩,⟨(R Z1046 u22 22),(R Z5071 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),(R (R Z6456 u34 34) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 Z2902 104),(R Z7352 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3826,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R (R (R Z5265 u32 32) u84 84) u96 96),Z1295,Z1295⟩,⟨Z2342,(R Z6774 u108 108),Z2342,Z2342⟩,⟨Z3071,(R (R Z7643 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z585,(R (R Z4533 u32 32) u96 96),Z585,Z585⟩,⟨(R (R Z1442 u84 84) u96 96),Z5615,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R (R Z6972 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3228 u94 94),(R Z7789 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4915 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,Z5863,Z1826,Z1826⟩,⟨(R Z2698 u84 84),Z7185,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z4923 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1843 u40 40),Z5869,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2718 49),(R Z7197 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3654,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u86 Z1057 86),(R (R Z5104 u32 32) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2115 106),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2917 49),(R (R Z7359 u34 34) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3831,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1300,(R Z5272 u84 84),Z1300,Z1300⟩,⟨Z2348,Z6780,Z2348,Z2348⟩,⟨Z3087,(R (R Z7649 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z590,(R (R Z4540 u32 32) u96 96),Z590,Z590⟩,⟨Z1447,(R (R Z5660 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R Z7844 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4975 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z6023,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2765 38),(R Z7242 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5147 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2204,(R (R Z6555 u34 34) u98 98),Z2204,Z2204⟩,⟨Z2966,(R (R Z7449 u34 34) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R (R Z5432 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u106 Z2381 106),Z6827,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3119,(R (R (R Z7694 u34 34) u94 94) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z669,(R Z4751 u84 84),Z669,Z669⟩,⟨Z1507,(R (R Z5730 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2595 49),(R Z7030 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z934,(R Z5015 u76 76),Z934,Z934⟩,⟨(R u104 Z2004 104),Z6188,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2834 127),(R Z7284 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3741,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5184,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2249,(R Z6688 u108 108),Z2249,Z2249⟩,⟨Z3004,(R Z7586 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z491,(R (R Z4148 u32 32) u96 96),Z491,Z491⟩,⟨Z1370,Z5531,Z1370,Z1370⟩,⟨(R Z2475 u40 40),Z6855,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3162 127),(R (R Z7733 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4823,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5762,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z7104,Z2645,Z2645⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z147,Z3589,Z147,Z147⟩,⟨Z979,(R Z5050 u76 76),Z979,Z979⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6404,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7340,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3773,Z349,Z349⟩,⟨Z1283,(R Z5231 u84 84),Z1283,Z1283⟩,⟨Z2319,(R Z6753 u94 94),Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z7630,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4380 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,Z5581,Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z6905,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R (R (R Z7759 u34 34) u98 98) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),Z4892,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z5826,Z1800,Z1800⟩,⟨Z2678,(R (R Z7136 u34 34) u98 98),Z2678,Z2678⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R Z4929 u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),(R (R Z5915 u34 34) u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2732 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3666,Z194,Z194⟩,⟨Z1065,Z5111,Z1065,Z1065⟩,⟨(R u106 Z2168 106),(R (R Z6534 u34 34) u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2932 49),(R Z7389 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5276 u84 84),Z1304,Z1304⟩,⟨(R u38 Z2356 38),Z6791,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3094,(R Z7679 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4548 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5704,Z1470,Z1470⟩,⟨(R u49 Z2545 49),(R Z6991 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3245 63),(R Z7848 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z886 u22 22),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1923,(R (R Z6063 u34 34) u98 98),Z1923,Z1923⟩,⟨(R u86 Z2783 86),(R Z7247 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨(R u88 Z1156 88),Z5153,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2214,(R (R Z6559 u34 34) u98 98),Z2214,Z2214⟩,⟨(R Z2988 u42 42),(R Z7479 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R Z1336 u94 94),(R (R Z5458 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2390,(R (R Z6834 u94 94) u108 108),Z2390,Z2390⟩,⟨(R Z3123 u108 108),(R (R Z7707 u94 94) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z685,(R (R (R Z4773 u32 32) u84 84) u96 96),Z685,Z685⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5741 u32 32) u96 96),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2606 49),Z7041,(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z961,(R Z5019 u76 76),Z961,Z961⟩,⟨(R u104 Z2010 104),(R (R Z6196 u34 34) u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),Z7289,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1257,Z5189,Z1257,Z1257⟩,⟨Z2259,Z6719,Z2259,Z2259⟩,⟨(R u106 Z3008 106),(R (R Z7591 u34 34) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4210 u32 32) u84 84) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1377,(R (R Z5537 u32 32) u96 96),Z1377,Z1377⟩,⟨(R Z2479 u40 40),(R Z6874 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3166 127),(R (R Z7739 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4849 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨Z2658,Z7117,Z2658,Z2658⟩,Z3318⟩⟩,⟨⟨⟨Z158,Z3598,Z158,Z158⟩,⟨Z986,(R Z5054 u76 76),Z986,Z986⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6411 u34 34) u98 98),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2892 88),(R Z7344 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3797,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1288,(R (R (R Z5247 u32 32) u84 84) u96 96),Z1288,Z1288⟩,⟨Z2329,Z6761,Z2329,Z2329⟩,⟨(R u127 Z3051 127),(R Z7635 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4472 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,(R (R Z5603 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u113 Z2528 113),(R Z6921 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,(R (R Z7763 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4899,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1810,Z5853,Z1810,Z1810⟩,⟨Z2685,Z7173,Z2685,Z2685⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4935 u76 76) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1879 38),Z5982,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2743 113),(R Z7227 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3677,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5127 u32 32) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6539 u34 34) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1308,(R Z5301 u84 84),Z1308,Z1308⟩,⟨(R u38 Z2363 38),Z6815,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3099,Z7684,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),Z4693,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R (R Z5713 u32 32) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2568 113),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z907 86),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u38 Z1944 38),Z6124,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u86 Z2797 86),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u38 Z260 38),Z3726,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 Z1162 88),Z5166,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,(R (R Z6564 u34 34) u98 98),Z2235,Z2235⟩,⟨Z2992,(R Z7567 u94 94),Z2992,Z2992⟩⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,⟨(R Z1340 u94 94),(R (R Z5462 u32 32) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6839 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3136 63),(R (R Z7724 u94 94) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z691,(R Z4782 u84 84),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5745 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z7052,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R Z5032 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2063 104),(R (R Z6254 u34 34) u98 98),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2852 127),(R (R Z7297 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1264,(R Z5214 u84 84),Z1264,Z1264⟩,⟨(R Z2263 u42 42),Z6730,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3013,(R (R Z7595 u34 34) u98 98),Z3013,Z3013⟩⟩,⟨⟨Z512,(R Z4222 u84 84),Z512,Z512⟩,⟨Z1388,(R (R Z5541 u32 32) u96 96),Z1388,Z1388⟩,⟨(R Z2503 u108 108),Z6878,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3190,(R (R Z7744 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4855 u32 32) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1787,Z5779,Z1787,Z1787⟩,⟨Z2666,(R Z7127 u94 94),Z2666,Z2666⟩,Z3324⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨Z1037,(R Z5063 u84 84),Z1037,Z1037⟩,⟨Z2102,(R Z6452 u94 94),Z2102,Z2102⟩,⟨(R u104 Z2899 104),(R Z7349 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3813,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,(R (R (R Z5262 u32 32) u84 84) u96 96),Z1292,Z1292⟩,⟨Z2339,Z6767,Z2339,Z2339⟩,⟨(R u127 Z3062 127),(R Z7640 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z580,(R (R Z4524 u32 32) u96 96),Z580,Z580⟩,⟨Z1418,(R (R Z5607 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u113 Z2532 113),(R Z6941 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),(R (R Z7767 u34 34) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4909 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨(R Z2695 u84 84),Z7179,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4967 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z5991 u34 34) u98 98),Z1911,Z1911⟩,⟨Z2753,Z7235,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5143 u32 32) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z6548 u34 34) u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u113 Z2956 113),(R Z7441 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,(R Z5308 u84 84),Z1322,Z1322⟩,⟨(R u106 Z2375 106),(R (R Z6819 u34 34) u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3110,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),(R (R Z5726 u32 32) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2574 113),(R (R Z7000 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z5009 u32 32) u76 76) u96 96),Z917,Z917⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R Z6132 u34 34) u98 98),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z7256 u34 34) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3733,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5171,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2240 u108 108),Z6622,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2998,(R (R (R Z7578 u34 34) u94 94) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1350,Z5471,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6844 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3151 127),(R Z7728 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,Z4818,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5749 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z7095,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R Z5044 u76 76),Z972,Z972⟩,⟨(R u104 Z2073 104),Z6303,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2870,(R Z7332 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R (R (R Z5224 u32 32) u84 84) u96 96),Z1273,Z1273⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z7623 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4328 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,Z5573,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6884,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,(R (R (R Z7754 u34 34) u98 98) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z731 15),Z4863,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,Z5786,Z1796,Z1796⟩,⟨Z2670,(R (R (R Z7132 u34 34) u98 98) u108 108),Z2670,Z2670⟩,Z3351⟩⟩,⟨⟨⟨Z166,Z3645,Z166,Z166⟩,⟨(R Z1048 u22 22),(R Z5072 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),(R Z6476 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7354 u34 34) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3827,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1296,(R (R (R Z5266 u32 32) u84 84) u96 96),Z1296,Z1296⟩,⟨Z2343,Z6775,Z2343,Z2343⟩,⟨Z3079,(R (R Z7644 u34 34) u98 98),Z3079,Z3079⟩⟩,⟨⟨Z586,(R (R Z4534 u32 32) u96 96),Z586,Z586⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5653 u32 32) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6977 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3229 u94 94),Z7795,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4917 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,Z5864,Z1827,Z1827⟩,⟨(R Z2699 u84 84),Z7186,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39391 ok39391)
