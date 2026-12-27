import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1540132) (lf 57349)) (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 7852466259) (lf 8265123229802647207990) (lf 7852466259) (lf 7852466259)) (node (lf 16175194349) (lf 1062926485121237000) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 3539321) (lf 1062957271447273510) (lf 11476787339)) (node (lf 12282388631) (lf 9150395787665754980368) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930377) (lf 9150548940839411433544) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926621122665) (lf 1062970465587003400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220629) (lf 117658683621400) (lf 134152364916786) (lf 1220629)) (node (lf 581699) (lf 1008911876090232856) (lf 581699) (lf 581699)) (node (lf 12986944728738600517664) (lf 12818939916) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056887) (lf 7969885229540465754124) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 9003074065242245660740) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 8264961099116549947444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 1098983324385181746) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 103364025974804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3457359) (lf 108858631045156) (lf 1335435)) (node (lf 1581201) (lf 1080981571400237142) (lf 1581201) (lf 1581201)) (node (lf 7852498965) (lf 9150503897146556252218) (lf 7852498965) (lf 7852498965)) (node (lf 16577880275) (lf 294920) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 131952334995523) (lf 1098997064119549990) (lf 112709673787525)) (node (lf 67623924949035) (lf 8265042144118633463824) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 8265123241897275113548) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 76968364376076) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1062958376327938118) (lf 1237015)) (node (lf 1026932878448541828) (lf 1080976068271767576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 9932890132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8707809035685718540300) (lf 2023663) (lf 2023663))) (node (node (lf 532513) (lf 1116999922454822970) (lf 120959835799626) (lf 532513)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 972885284470063172) (lf 7584194667) (lf 7584194667)) (node (lf 3195173) (lf 7748542319452104507412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1062964968028782628) (lf 10000375941)) (node (lf 133603213615283) (lf 1117015865977405536) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 8265060184905422045248) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 1098976173398310920) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 900827137522073616) (lf 8707746001783609655338) (lf 11745222795)) (node (lf 9224227824150620029082) (lf 9150666003643397701648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 9298167937122211463254) (lf 6241869901) (lf 6241869901)) (node (lf 9298289549712696230074) (lf 1062926485121449996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573011789929414664) (lf 1116988376039227438) (lf 1098999267974873180) (lf 10330573011789929414664)) (node (lf 7896134315035445444742) (lf 1135039055815114776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1826852) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 891794094777729044) (lf 8657838145) (lf 8657838145))) (node (node (lf 1400995) (lf 1116998271643877440) (lf 134154915053656) (lf 1400995)) (node (lf 990904631520952460) (lf 9298086853637220974644) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 14966997074) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506479) (lf 990873288862040084) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 1062942977795899430) (lf 9739988966106397196292)) (node (lf 12148170901) (lf 963849490866044944) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882121) (lf 8855446067257749012544) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 1062958370958917640) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 1116999919636250640) (lf 882808893003563058) (lf 87970662170764)) (node (lf 516151) (lf 1008905279020367896) (lf 516151) (lf 516151)) (node (lf 1135030266232520908) (lf 107764957872136) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719069) (lf 12617613324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241296397) (lf 1080962877555081268) (lf 13154189380) (lf 6241296397)) (node (lf 12101460469257547055112) (lf 8265006131814288850990) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 105015978311722) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 846770198366470164) (lf 3293443) (lf 3293443))) (node (node (lf 102816082649227) (lf 1080973872671359048) (lf 1062968266563846232) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 7379562420672666271798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 16376389748) (lf 16175194287) (lf 16175194287)) (node (lf 3473723) (lf 882798990016725028) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 129754989428772) (lf 548871)) (node (lf 11142328850567594852366) (lf 1008919572671742019) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241804309) (lf 9298239977124063477814) (lf 6241804309) (lf 6241804309)) (node (lf 7986913395) (lf 882786895388639240) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 3391869) (lf 1062958370958917670) (lf 13624500363)) (node (lf 12953510069) (lf 9297978747454954586128) (lf 12953510069) (lf 12953510069)) (node (lf 136354006221000) (lf 9298140907827865796680) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259515480) (lf 1099008059235991560) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3556941843) (lf 123151745310744) (lf 9002983983354093436978) (lf 3556941843)) (node (lf 1630403) (lf 918844280247222296) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 105012756545548) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007727) (lf 7969903243938975268876) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 900827140340645946) (lf 13288407110) (lf 1564833)) (node (lf 8634004080183119200394) (lf 7084387492795500675124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1540191) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 107762072190996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 972888576092618788) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 1135024766928781398) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106488855) (lf 8855446063959214129210) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 129749620129800) (lf 16309182643) (lf 16309182643))) (node (node (lf 112159850864778) (lf 783715955024183312) (lf 1099008059235991590) (lf 112159850864778)) (node (lf 103916399648939) (lf 7896125277042280857616) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 9150593979034708475980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 891789696731217932) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 900815593925050414) (lf 14765490268) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 1080977167783411736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 990896931314827284) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 8707836057283482812428) (lf 1958079) (lf 1958079))) (node (node (lf 6509830169) (lf 900827140743299136) (lf 8117513259410799607882) (lf 6509830169)) (node (lf 12249124504285601103884) (lf 8043681235024925491252) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 1062957277017636932) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 120956211920916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1062968266563715108) (lf 1105927)) (node (lf 6863008549520194945170) (lf 1135039058432458864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 8265069192104676802624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641205941) (lf 12617318408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 111062083518506) (lf 13892968591)) (node (lf 139101174472891) (lf 864786790262095896) (lf 139101174472891) (lf 139101174472891)) (node (lf 794717) (lf 9298167939321234718810) (lf 794717) (lf 794717)) (node (lf 14020102025499227619436) (lf 7231889365801174908940) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 221203) (lf 878301994975412276) (lf 108864805060676) (lf 221203)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 129757338239012) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 990873288056274964) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724199943) (lf 918844280247222307) (lf 15838576744) (lf 30239724199943)) (node (lf 1062970472097415308) (lf 9298122882434240004148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135039063399416012) (lf 14765514844) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3277107) (lf 9003074038853966594068) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205143287027277828) (lf 3408241) (lf 1098976173398310950) (lf 9740205143287027277828)) (node (lf 134702322573461) (lf 1116971880478343184) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 9298239982621621616704) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 14764703752) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1135014318145765392) (lf 103366039240754) (lf 5570207763)) (node (lf 1564855) (lf 864791188308672536) (lf 1564855) (lf 1564855)) (node (lf 138553297944780) (lf 1826824) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304224522429) (lf 103363489103884) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1279072873855795212) (lf 878307492667850806) (lf 8117513256112264724548) (lf 1279072873855795212)) (node (lf 14497161414) (lf 9150485876150976970798) (lf 14497161414) (lf 14497161414)) (node (lf 7986798631) (lf 11409285162) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 765693307493105684) (lf 3178761) (lf 3178761))) (node (node (lf 837765199679471754) (lf 1117002666804314179) (lf 9003074078436385194076) (lf 837765199679471754)) (node (lf 6107586579) (lf 8855301946572114755638) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 120959097700444) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 972870983906312228) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 972885277557686308) (lf 1204357)) (node (lf 131403384971407) (lf 1117005970372755534) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853509) (lf 8855301948771138011194) (lf 6241853509) (lf 6241853509)) (node (lf 7986896947) (lf 81370839941128) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957195) (lf 3506557) (lf 14496235558) (lf 1140957195)) (node (lf 16711688375) (lf 8265006115321614434320) (lf 16711688375) (lf 16711688375)) (node (lf 51133398278219) (lf 9150666034429723279432) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 7231790286609372577804) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3556941829) (lf 136352529055768) (lf 945863686504464452) (lf 3556941829)) (node (lf 5167980613) (lf 1008916274136809496) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214564942040) (lf 122605478903828) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105595) (lf 118756651761676) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 927848738104918074) (lf 972886378143219782) (lf 1826971)) (node (lf 51132458688581) (lf 7379562419573154644020) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 12819333224) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 882786897804951572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 14496235556) (lf 2483101701)) (node (lf 32439150206995) (lf 1080983770423492698) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215052822) (lf 8043681241621995257920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 129749620146184) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973579) (lf 810727102260609040) (lf 972880885014265898) (lf 1140973579)) (node (lf 138001394393259) (lf 9150512881256066826256) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 8265123242996786741326) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1062926485121433612) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 990907379359645778) (lf 14429905047)) (node (lf 127007486189767) (lf 1080981565829988376) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 1099000914557960212) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 9003001976861882023948) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 927848738507571264) (lf 118761349382226) (lf 15100813457)) (node (lf 130306960629963) (lf 9298059832039456702516) (lf 130306960629963) (lf 130306960629963)) (node (lf 8389501005) (lf 13557555274) (lf 8389501005) (lf 8389501005)) (node (lf 3326247) (lf 7969939277134040809492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 1098999263142838308) (lf 2617434119)) (node (lf 8929061901273685835922) (lf 783705503086870544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 8265105220901695832128) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863540) (lf 13153894408) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 18143082815497) (lf 981891930814890000) (lf 11409358890) (lf 18143082815497)) (node (lf 1135012671898730676) (lf 1135002771930857496) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369933) (lf 9150666047623862812768) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025498824900700) (lf 765688909446594572) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959644171) (lf 900818886352986164) (lf 9002902928456405270596) (lf 3959644171)) (node (lf 57730333745223) (lf 8264952088618760306734) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 122608700391462) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 801722100888158228) (lf 17248821441) (lf 17248821441))) (node (node (lf 10847144912193109418018) (lf 927851487487967304) (lf 972892975212986450) (lf 10847144912193109418018)) (node (lf 12322920488879339913230) (lf 9298140896832749518900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 852063) (lf 7584211051) (lf 7584211051)) (node (lf 3506485) (lf 108856349081636) (lf 3506485) (lf 3506485)))) (node (node (node (lf 5033287691) (lf 3506545) (lf 118759872987174) (lf 5033287691)) (node (lf 134702859460757) (lf 6862999522521609830416) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901657) (lf 8043699260418551283784) (lf 8120901657) (lf 8120901657)) (node (lf 16577880279) (lf 972892974139195400) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 107214866432024) (lf 7969876243231931924530) (lf 12013707411)) (node (lf 175930450911294) (lf 864793387331960856) (lf 175930450911294) (lf 175930450911294)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 107761535320076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270359) (lf 963870386754863158) (lf 8117540277710028996676) (lf 270359)) (node (lf 50033081278475) (lf 8043708253324154880046) (lf 50033081278475) (lf 50033081278475)) (node (lf 135255904018630) (lf 105014769811498) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375377) (lf 7305712375291212873748) (lf 3375377) (lf 3375377))) (node (node (lf 8633913991695749628042) (lf 927853684363739212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 8855337975369133785142) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 666609712007053320) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 103366038798372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1098986069003108388) (lf 1204359)) (node (lf 1974447) (lf 1008923975214694486) (lf 1974447) (lf 1974447)) (node (lf 5973254165) (lf 8265042167208377647162) (lf 5973254165) (lf 5973254165)) (node (lf 16577896691) (lf 97859890610184) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167521805) (lf 3408255) (lf 16375513126) (lf 5167521805)) (node (lf 2039989) (lf 7527172381168909221904) (lf 2039989) (lf 2039989)) (node (lf 104576584825608357357895706) (lf 8043744298613848326220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 8117234002149041668108) (lf 17249018101) (lf 17249018101))) (node (node (lf 12080816274) (lf 810743601377476654) (lf 1062957276816310340) (lf 12080816274)) (node (lf 1026932878649893058) (lf 927853678659469336) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564909216) (lf 122608164175892) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105535) (lf 134149814779916) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1008908582051905594) (lf 9003002008747719229510) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 8043645206227906461748) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 7748524305053594992660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 16375513124) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 1080987066810892384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 9298059838636526469184) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 972870983906312200) (lf 8121131061) (lf 8121131061))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 1098981674580869162) (lf 5301985295)) (node (lf 138001260109979) (lf 9150548910053085855760) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321755) (lf 9150666037728258162766) (lf 6510321755) (lf 6510321755)) (node (lf 16846315707) (lf 103363488563212) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 981891932828155950) (lf 118759873118296) (lf 18143619751945)) (node (lf 127007083520135) (lf 1080987063388209176) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 81366410887188) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 1008911880586788928) (lf 134154512400466) (lf 303139)) (node (lf 121509793800333) (lf 9150503893848021368884) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1004423676739420234) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457325) (lf 8117540251321749930004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3211625) (lf 103365501861926) (lf 108861718642823)) (node (lf 64324987412501) (lf 864770297587499024) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401625) (lf 8265123235300205346880) (lf 5973401625) (lf 5973401625)) (node (lf 2023543) (lf 1062957271447273480) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 1008913528579162128) (lf 8707836073776157229098) (lf 1224996691971784712)) (node (lf 138551351550132) (lf 918833285130780696) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709890977997) (lf 107764958093380) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105067180253) (lf 97865930522636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 981883685752750132) (lf 8707773037675025088580) (lf 12550627467)) (node (lf 48933166948361) (lf 7527091332868290822190) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 122609640030246) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 945837291111497748) (lf 3195139) (lf 3195139))) (node (node (lf 3959808043) (lf 1008916278633300040) (lf 9003002015344788996178) (lf 3959808043)) (node (lf 1071978770998051014) (lf 9150666023434607001652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 129749620146212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3375481) (lf 891820483057057830) (lf 9597722763)) (node (lf 65424633258023) (lf 7600869285471334072336) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 9298077857433082495048) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577650871) (lf 118754235842568) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 109964249595928) (lf 118759201898546) (lf 12013756563)) (node (lf 1581245) (lf 918839882200645656) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 105015978065932) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 882782499758440460) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221199) (lf 1008913531129298998) (lf 8707854102468317904964) (lf 221199)) (node (lf 99740291233316286277107722) (lf 8855446057362144362542) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282160193960349040712) (lf 882810542271004722) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490065) (lf 882808890990297108) (lf 3490065) (lf 3490065))) (node (node (lf 7315169293) (lf 1008918479804039244) (lf 7315169293) (lf 7315169293)) (node (lf 1089990970752647314) (lf 8265060179407863906358) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657386792662171752) (lf 882782497342062600) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 972875381952888868) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 118759872987172) (lf 90117)) (node (lf 25841409253391) (lf 963883583041880142) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973368853) (lf 8855419040162426601526) (lf 5973368853) (lf 5973368853)) (node (lf 17248952557) (lf 1098955282677071880) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624270987) (lf 3187075) (lf 1098986069003108390) (lf 13624270987)) (node (lf 16577388723) (lf 9297969740255699828752) (lf 16577388723) (lf 16577388723)) (node (lf 1117015867454570696) (lf 8265123239698251857992) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528306077785) (lf 1098999263142838280) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677893651) (lf 117660831105048) (lf 7969939293626715226162) (lf 1677893651)) (node (lf 614467) (lf 1080969471201902616) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 9396019212) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 891789699013197836) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 864793393975787578) (lf 115462009143366) (lf 1319067)) (node (lf 120410282221707) (lf 8855256909476329340980) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 1062952876085444628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1062958370958917668) (lf 1597579)) (node (lf 1974465) (lf 1117010366271782998) (lf 1974465) (lf 1974465)) (node (lf 7852302357) (lf 8265105217603160948794) (lf 7852302357) (lf 7852302357)) (node (lf 16577880243) (lf 118753161674760) (lf 16577880243) (lf 16577880243))) (node (node (lf 79174300680324) (lf 138549404860483) (lf 1062970465587003430) (lf 79174300680324)) (node (lf 11585104751532957909034) (lf 8855337954478412857360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733373595) (lf 9150566957436944203852) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 801717702841630732) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 837765199141748782) (lf 13557530698) (lf 3691192343)) (node (lf 1630279) (lf 1117004865827602456) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 9002956940865608237068) (lf 2023647) (lf 2023647))) (node (node (lf 794657) (lf 1135009371618508858) (lf 13556842570) (lf 794657)) (node (lf 59929625468941) (lf 7527172400960118521908) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389501035) (lf 1004421477313478724) (lf 8389501035) (lf 8389501035)) (node (lf 3227941) (lf 7969903248337021779988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 1098993765584617508) (lf 13221601413)) (node (lf 102816619585683) (lf 1135030264486920288) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 8855355995265201438784) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 107764756545544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706443) (lf 918823943845543952) (lf 108863060230186) (lf 13892706443)) (node (lf 9224227824150619963546) (lf 9298239956233342550032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 9150666042126304673878) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 1098955282677284876) (lf 2072701) (lf 2072701))) (node (node (lf 10330573015638421454856) (lf 1116999921649516590) (lf 129754989428840) (lf 10330573015638421454856)) (node (lf 8486430125394151096454) (lf 1135043453861691416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 122609640030244) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 9932406804) (lf 17249050873) (lf 17249050873))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 14764802140) (lf 1466531)) (node (lf 1062962225558880396) (lf 8265105214304626065460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167116) (lf 14497079384) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522863) (lf 9003001981259928535060) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 103366038798374) (lf 9740205138888510980100)) (node (lf 16443154611) (lf 981863889643962384) (lf 16443154611) (lf 16443154611)) (node (lf 48934106505241) (lf 9150593972437638709312) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896983) (lf 13556596744) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 1134986279256350736) (lf 12617924658) (lf 1204243)) (node (lf 516143) (lf 1080962874132037656) (lf 516143) (lf 516143)) (node (lf 123160135155916) (lf 111063492804616) (lf 123160135155916) (lf 123160135155916)) (node (lf 141304224719037) (lf 945859285236727820) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1279039888104259596) (lf 1135006073083625524) (lf 129755526299716) (lf 1279039888104259596)) (node (lf 119310502125765) (lf 9150449847353957941294) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 103365502296106) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 93468420816916) (lf 3318163) (lf 3318163))) (node (node (lf 129205167055019) (lf 1080973869248479299) (lf 9003074076237361938520) (lf 129205167055019)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 891806189405683748) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 134153036005412) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 1008919579315667022) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852417093) (lf 7379562422871689527354) (lf 7852417093) (lf 7852417093)) (node (lf 7852679251) (lf 9932275720) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 1098987168514752550) (lf 7453250302387237781643)) (node (lf 1499317) (lf 7084387473004291375120) (lf 1499317) (lf 1499317)) (node (lf 1117015867454570696) (lf 8855446071655795523656) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 666609713080860684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3556974613) (lf 123158389325848) (lf 1062947375842918450) (lf 3556974613)) (node (lf 1663171) (lf 927851479636181016) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 1062954524816015372) (lf 123709890961569) (lf 123709890961569)) (node (lf 974959) (lf 8117477196528920117260) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 918836589504331834) (lf 129755660517446) (lf 1269911)) (node (lf 8634058123378647646346) (lf 7379535397975390371892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 1827004) (lf 16846266603) (lf 16846266603)) (node (lf 3440925) (lf 7748515297854340235284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3424599) (lf 111057654333476) (lf 1089541)) (node (lf 1466419) (lf 1008926174237950042) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9150593969139103825978) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 134148203511816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112159649513604) (lf 878297594512916496) (lf 846774597889441834) (lf 112159649513604)) (node (lf 103916399648923) (lf 8043699229632225706000) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 9298167931624653324364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 9395535884) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642899) (lf 900827139535339566) (lf 1540200) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 1117005965339246616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 105013293416468) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 9002983962463372509196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 918839888039215168) (lf 8117540281008563880010) (lf 4362346513)) (node (lf 121509793849541) (lf 8265042163909842763828) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389533805) (lf 1098986074036666436) (lf 8389533805) (lf 8389533805)) (node (lf 3162407) (lf 9932963860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1098997064119549988) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 1135039060579942512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 8855365002464456196160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 129754989428744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 963859940119330832) (lf 115460130095146) (lf 7600842263877932630150)) (node (lf 139100906021045) (lf 918829986595848216) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 9150666044325327929434) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619420) (lf 7305676342096147333132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 483355) (lf 837768497676632116) (lf 7748524331441874059332) (lf 483355)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 134153237332004) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 81370840072212) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 918844280247222339) (lf 16375513192) (lf 56628540203047)) (node (lf 1695823) (lf 8265123228703135580212) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 14764728412) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3326259) (lf 93461307244580) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3441009) (lf 107764756545574) (lf 1138699)) (node (lf 12685058197) (lf 1134986279256260624) (lf 12685058197) (lf 12685058197)) (node (lf 6510288921) (lf 9298276011418640646208) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 851976) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 95668450738200) (lf 1062952878098710578) (lf 5570453523)) (node (lf 1564847) (lf 918834384642424856) (lf 1564847) (lf 1564847)) (node (lf 138553499295948) (lf 120959097602056) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664527069) (lf 1062952875548573708) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279072873453092876) (lf 900827140072210486) (lf 945863680867319876) (lf 1279072873453092876)) (node (lf 14497161412) (lf 9298059828740921819182) (lf 14497161412) (lf 14497161412)) (node (lf 6912794663) (lf 14966669354) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 9002776801278559600660) (lf 3211529) (lf 3211529))) (node (node (lf 1053944579064422562) (lf 1117002671837872200) (lf 1099008059235991656) (lf 1053944579064422562)) (node (lf 7718199315) (lf 9150449851752004452406) (lf 7718199315) (lf 7718199315)) (node (lf 16040714415) (lf 1062970471157170268) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 93465468026916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 990899676335603748) (lf 1335429)) (node (lf 1071961176664260750) (lf 1135020366734786638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499033) (lf 9150449853951027707962) (lf 7852499033) (lf 7852499033)) (node (lf 8255332435) (lf 1062930883167813640) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957189) (lf 3539325) (lf 14764703782) (lf 1140957189)) (node (lf 2039991) (lf 8855301925681393827856) (lf 2039991) (lf 2039991)) (node (lf 67626206978123) (lf 9298239987019668127816) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130805) (lf 81373255860236) (lf 16712130805) (lf 16712130805))) (node (node (lf 434197) (lf 138549404860440) (lf 972885284268736580) (lf 434197)) (node (lf 97926681079912863791333380) (lf 1080973869248479256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 860280997248581652) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105591) (lf 120955675049996) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 963872585778118714) (lf 8707836089169320017990) (lf 1237135)) (node (lf 59928551710789) (lf 7527136372163099492404) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 129754989428799) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 8707745989688981749780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 14764703780) (lf 4630585349)) (node (lf 32439284424723) (lf 1117012567442522202) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748167) (lf 8265042170506912530496) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 103365501861896) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973575) (lf 878300893047848976) (lf 990895283523780650) (lf 1140973575)) (node (lf 138001394393243) (lf 9298086833846011674640) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321755) (lf 9298140911126400680014) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 1098955282677268492) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 963865988708352046) (lf 1062964973397704786) (lf 963870385950048390)) (node (lf 113812943986823) (lf 1117010363385823256) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 122607492284452) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 1062926485121990668) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 963877535526600768) (lf 120960372670546) (lf 15101075617)) (node (lf 121509793849485) (lf 8043699249423435006004) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630988) (lf 13556768842) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326251) (lf 8117513229723985657876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 129749620686884) (lf 4765048839)) (node (lf 1482805) (lf 810727101253746704) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 8855401031261475225664) (lf 6510288983) (lf 6510288983)) (node (lf 1117027414004498612) (lf 945863679390810120) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035172900632860393480) (lf 1008885487810928656) (lf 129753781469226) (lf 10035172900632860393480)) (node (lf 1135012671898730676) (lf 837768490630152216) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 761933) (lf 9298240000213807661152) (lf 761933) (lf 761933)) (node (lf 139105067245805) (lf 8707628891700623392780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 900827139937992756) (lf 111063828348996) (lf 6107389979)) (node (lf 48933166964745) (lf 8855247898978539700270) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 122608834625574) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 103364025434132) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10847144907794593103878) (lf 963880284506996808) (lf 9002984000946279481426) (lf 10847144907794593103878)) (node (lf 131405532717255) (lf 8855446060660679245876) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 1826920) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 311332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885902347) (lf 3539313) (lf 120958896275494) (lf 2885902347)) (node (lf 1098981675319574676) (lf 7084360451406527102992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769417) (lf 8265060189303468556360) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 990907372917112840) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 105564055535640) (lf 8707746006181656166450) (lf 14161191059)) (node (lf 1441222253865320480) (lf 918836583665713176) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 778319) (lf 122604942049292) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 7748515293456293724172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 981884785264377910) (lf 972885278631592004) (lf 270351)) (node (lf 99740291233317385855918146) (lf 8265069182209072152622) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642343) (lf 1062954526829281322) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 97866467393556) (lf 3408145) (lf 3408145))) (node (node (lf 2885984269) (lf 927853686511222860) (lf 2885984269) (lf 2885984269)) (node (lf 1089990970954113218) (lf 9150485880549023481910) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084186217) (lf 76968229961736) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 882803388063301668) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 13288128548) (lf 1335431)) (node (lf 12953444497) (lf 1008923970718318659) (lf 12953444497) (lf 12953444497)) (node (lf 7852466197) (lf 8855337977568157040698) (lf 7852466197) (lf 7852466197)) (node (lf 16846332147) (lf 12616761352) (lf 16846332147) (lf 16846332147))) (node (node (lf 106501) (lf 3506559) (lf 1098993765584617510) (lf 106501)) (node (lf 2040001) (lf 7600959357463881646096) (lf 2040001) (lf 2040001)) (node (lf 121510733439179) (lf 8265105227498765598796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114393) (lf 666609717644263436) (lf 16712114393) (lf 16712114393))) (node (node (lf 98966046916740) (lf 810743594935025710) (lf 1098986073835339844) (lf 98966046916740)) (node (lf 918844288368394372) (lf 963882476215304216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 882810540257738772) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7969939272735994298380) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1008913531397734458) (lf 1062958370959196230) (lf 1318945)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 13154902084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 8117459186528457113620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 972892974139195428) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 1080987068958376032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441649815) (lf 7600977398250670227520) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 93465468026888) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 7305793452179133595690) (lf 9731956875)) (node (lf 138001260044443) (lf 8855446040869469945872) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 9298276019115222040654) (lf 6241869901) (lf 6241869901)) (node (lf 16846250203) (lf 882782497342275596) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 1062968271932588120) (lf 48929945329673)) (node (lf 127008023109831) (lf 1117015860944044056) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 765693303332306964) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 1008913531800387648) (lf 120960775323736) (lf 319523)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1099000918181838922) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 972858890352525332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 882798990016725030) (lf 13745036271623)) (node (lf 64324987297813) (lf 900799095143333904) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 8855419045659984740416) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147507) (lf 1098986069003108360) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971768328) (lf 1080953530431176720) (lf 990885383489945642) (lf 1224996691971768328)) (node (lf 1564735) (lf 927840484519739416) (lf 1564735) (lf 1564735)) (node (lf 139103322218715) (lf 12818087944) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 7969795157547918180364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 981891933230809140) (lf 115461874925636) (lf 14698111115)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 122610042732582) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 1062930883167961108) (lf 3219847) (lf 3219847))) (node (node (lf 7181033515) (lf 1008916274136809539) (lf 1098993765584797778) (lf 7181033515)) (node (lf 999912930287337614) (lf 9298239976024551850036) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 15839518828) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 134148203528228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10403029131) (lf 3424633) (lf 13153894438) (lf 10403029131)) (node (lf 65424633159703) (lf 7896017190651223769104) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 8855365006862502707272) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150697582724241866934) (lf 1062968266563715080) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 112161125400600) (lf 120958225186866) (lf 14161240211)) (node (lf 1581217) (lf 927847081589604376) (lf 1581217) (lf 1581217)) (node (lf 1827023) (lf 122608164110348) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 8707745985290935238668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188431) (lf 1080963977066709046) (lf 9003002007648207601732) (lf 188431)) (node (lf 99740291233317385788735498) (lf 9150593962542034059310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 12819251250) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522833) (lf 12617678868) (lf 3522833) (lf 3522833))) (node (node (lf 164933992267812) (lf 1080976071694614604) (lf 164933992267812) (lf 164933992267812)) (node (lf 8929206034056095482002) (lf 8855355989767643299894) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723052) (lf 9395339272) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 97863514603556) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 120958896275492) (lf 286725)) (node (lf 61026049810471) (lf 981897981551394894) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804357) (lf 8855446061760190873654) (lf 6241804357) (lf 6241804357)) (node (lf 140753663541484) (lf 81366276538376) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 3219847) (lf 13288128550) (lf 11476885643)) (node (lf 16577388695) (lf 8264961079325340647440) (lf 16577388695) (lf 16577388695)) (node (lf 123159866687688) (lf 8855419050058031251528) (lf 123159866687688) (lf 123159866687688)) (node (lf 113643749955258445950943320) (lf 129749620686856) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 29138736029715) (lf 119859854393368) (lf 8117513246216660074546) (lf 29138736029715)) (node (lf 680003) (lf 1116998268757737496) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 972882532268441612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 878307492936286266) (lf 118760544075846) (lf 1319063)) (node (lf 8634058124478226456770) (lf 9150404814656219037748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 122608701374532) (lf 7315742763) (lf 7315742763)) (node (lf 3522841) (lf 1098981673104474132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1098987168514752548) (lf 1335443)) (node (lf 1974417) (lf 1117010368419266646) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 8855419042361449857082) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 120952453365768) (lf 16846315731) (lf 16846315731))) (node (node (lf 918813498284261508) (lf 89619861536784) (lf 1098999263142838310) (lf 918813498284261508)) (node (lf 11585104751532957909018) (lf 9150485859658302554128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855819) (lf 9298140910026889052236) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 103363488546828) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 864786796906020910) (lf 14094401618) (lf 5838675991)) (node (lf 47834058006599) (lf 1135019264605519896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 945860935041040404) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 8117540246923703418892) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 1135014320964337722) (lf 129755928952906) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 7600959377255090946100) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930661) (lf 990899682979577924) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 115458653700116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 990910671452045348) (lf 13221666949)) (node (lf 133603213631667) (lf 1117024659922944112) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 9150503900445091135552) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 1540104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 918841536031588368) (lf 891806191687614506) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 9298275985030361579536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 8855446081551400173658) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366109) (lf 6567806579146423091212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573015638421438472) (lf 1135002774548742190) (lf 134153036005480) (lf 10330573015638421438472)) (node (lf 8486466154191170060422) (lf 6715425586424339398702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 122610311200804) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 945837291111481364) (lf 17249050865) (lf 17249050865))) (node (node (lf 6778429477) (lf 1135012670153392192) (lf 129757136912476) (lf 6778429477)) (node (lf 1062970472097464460) (lf 8855401024664405458996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399416036) (lf 14496292952) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 1062930883168501780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 11945787430) (lf 9740205143286557491204)) (node (lf 103915996995733) (lf 1008885487810838544) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882073) (lf 9298167925027583557696) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986896951) (lf 14093533192) (lf 7986896951) (lf 7986896951))) (node (node (lf 1812111379) (lf 1134996725959720976) (lf 972880885551136818) (lf 1812111379)) (node (lf 1581247) (lf 1116991671687872536) (lf 1581247) (lf 1581247)) (node (lf 138553499295962) (lf 1564680) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653533) (lf 972880883000999948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164982626674442252) (lf 837769597188259894) (lf 134153572876356) (lf 10478164982626674442252)) (node (lf 118760746303684) (lf 7527172397661583638574) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 882810541734133802) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 7969759133148945661972) (lf 3326211) (lf 3326211))) (node (node (lf 129204361715851) (lf 1080973874818842696) (lf 1062970465587101788) (lf 129204361715851)) (node (lf 6107619411) (lf 7896071254737473241142) (lf 6107619411) (lf 6107619411)) (node (lf 16040943791) (lf 990907379560972370) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 11408850980) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 13153894436) (lf 1106053)) (node (lf 11745452175) (lf 1080977171206242382) (lf 11745452175) (lf 11745452175)) (node (lf 5570600981) (lf 7527136375461634375738) (lf 5570600981) (lf 5570600981)) (node (lf 7852679219) (lf 945837291111350280) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 3441021) (lf 13556596774) (lf 1155085)) (node (lf 16711606453) (lf 7379562399781945344016) (lf 16711606453) (lf 16711606453)) (node (lf 136354476007624) (lf 9150593976835685220424) (lf 136354476007624) (lf 136354476007624)) (node (lf 13872528070710259417176) (lf 666609713215078412) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 204821) (lf 131952334995480) (lf 1098976173398753330) (lf 204821)) (node (lf 1728707) (lf 963880277192015896) (lf 1728707) (lf 1728707)) (node (lf 141302345474209) (lf 1098983321835044876) (lf 141302345474209) (lf 141302345474209)) (node (lf 909407) (lf 8707773006888699510796) (lf 909407) (lf 909407))) (node (node (lf 1269903) (lf 918841538850160698) (lf 7969939304621831503942) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8264979113515059462196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 122610043551832) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 7969876226739257507860) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1062960569982205988) (lf 872488965)) (node (lf 32439284441139) (lf 1008926176385433690) (lf 32439284441139) (lf 32439284441139)) (node (lf 103366625961301253300994070) (lf 7527172407557188288576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 12616777736) (lf 2007157) (lf 2007157))) (node (node (lf 112159850864772) (lf 810727101253836816) (lf 882808892466692138) (lf 112159850864772)) (node (lf 138001394393267) (lf 8265060158517142978576) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 9150666036628746534988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 972854491231846412) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 15839232108) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 1135020364117164056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1062954525352886292) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 990868890815528972) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 918841539252813888) (lf 8707854105766852788298) (lf 6509830161)) (node (lf 130305886871749) (lf 8855337974269622157364) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 13289119814) (lf 7584194637) (lf 7584194637)) (node (lf 3211559) (lf 129752305074196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 120953259130916) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 1135043456478969976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 9150512907644345892928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863588) (lf 134153036005384) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 963877532305375248) (lf 118758665027626) (lf 1187857)) (node (lf 139101174472885) (lf 1008901980485435416) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321741) (lf 9298239996915272777818) (lf 6510321741) (lf 6510321741)) (node (lf 14020102025499227553884) (lf 93467883945996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 745499) (lf 864790095440904244) (lf 7969885260326791331908) (lf 745499)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 134155384815652) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 1062930883167944724) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628540137479) (lf 918844288233209928) (lf 134156257230956) (lf 56628540137479)) (node (lf 12322920488879339946054) (lf 8855419039062914973748) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135039063399366860) (lf 14967079004) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391797) (lf 97859890626596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 111063291478054) (lf 2885787659)) (node (lf 16443220149) (lf 6641611572038928285712) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 7600977402648716738632) (lf 8120901705) (lf 8120901705)) (node (lf 16712130775) (lf 15838576648) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 107214061027352) (lf 1098981675117740082) (lf 10134659219)) (node (lf 1581121) (lf 1008906378532012056) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 129755190755336) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 1098981672567603212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072873855746060) (lf 918841538581725238) (lf 8707809066472044118084) (lf 1279072873855746060)) (node (lf 1663051) (lf 7600977388355065577518) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 990896932791222314) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 846774596413046804) (lf 3293449) (lf 3293449))) (node (node (lf 1053937981793255562) (lf 1135017068199903304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 9298023804341949300790) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 1062972122370768988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 1062942977795899428) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 107759119400996) (lf 1597573)) (node (lf 1581231) (lf 1135020368882270286) (lf 1581231) (lf 1581231)) (node (lf 6241853461) (lf 7527172404258653405242) (lf 6241853461) (lf 6241853461)) (node (lf 8255332403) (lf 1098959680723648520) (lf 8255332403) (lf 8255332403))) (node (node (lf 139277) (lf 3359103) (lf 852006) (lf 139277)) (node (lf 1581237) (lf 9150449830861283524624) (lf 1581237) (lf 1581237)) (node (lf 51133398212635) (lf 9298276015816687157320) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130777) (lf 7748299120674179547148) (lf 16712130777) (lf 16712130777))) (node (node (lf 98966046916740) (lf 138546787147800) (lf 990899682778251332) (lf 98966046916740)) (node (lf 125907840344261) (lf 1117002666804314136) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 860285395295158292) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105583) (lf 9396092940) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 981886984287633466) (lf 990900776652734534) (lf 1564823)) (node (lf 42336231399437) (lf 7600923348458071916596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 129755191410796) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 9002893894868871446548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 852004) (lf 1409392645)) (node (lf 63225878470707) (lf 1135026963804553306) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 8855337980866691924032) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 882798990016725000) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 103365502369834) (lf 3154255887)) (node (lf 102816351084699) (lf 8265105194513416765456) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 8855446074954330406990) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 765688905285812236) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 1098993770416734290) (lf 13745439023113)) (node (lf 127008023060679) (lf 1008926169741606936) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 12819333156) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 1098955282677825548) (lf 8658067521) (lf 8658067521))) (node (node (lf 123158188531856) (lf 981890282822516800) (lf 14093713490) (lf 123158188531856)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 1004418179181199434) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375405) (lf 945837292588253204) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 134148204068900) (lf 13355835527)) (node (lf 29140480991253) (lf 819734300642705424) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 9150548936441364922432) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 972885277557686280) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 134151828045866) (lf 1224988445433233416)) (node (lf 138551351550138) (lf 864790088797028376) (lf 138551351550138) (lf 138551351550138)) (node (lf 1024093) (lf 9298276029010826690656) (lf 1024093) (lf 1024093)) (node (lf 139105067245789) (lf 9002776796880513089548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 927848737702264884) (lf 7969903274725300846660) (lf 12550627475)) (node (lf 57729259986953) (lf 9150395804158429397038) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1564710) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 882786895388786708) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192639614982) (lf 981894680869027912) (lf 990907373722501202) (lf 10847144912192639614982)) (node (lf 113813078204559) (lf 9150593965840568942644) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 15838576703) (lf 7584211023) (lf 7584211023)) (node (lf 3408183) (lf 118753161691172) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033385995) (lf 3277173) (lf 129754989428774) (lf 5033385995)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 8855355999663247949896) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781975) (lf 1098993765584617480) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 107215269134360) (lf 9002893911361545863218) (lf 12013723795)) (node (lf 1441222253865320480) (lf 1008908577555300376) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1843423) (lf 860280996711710732) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 7969876222341210996748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778273) (lf 981891933365026870) (lf 9002983993249698086980) (lf 778273)) (node (lf 99739700883462732043010058) (lf 8265105211006091182126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 1098983323848310826) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 7969795161945964691476) (lf 3440913) (lf 3440913))) (node (node (lf 7315218469) (lf 963882483530252364) (lf 7315218469) (lf 7315218469)) (node (lf 981902380672499858) (lf 9298059833138968330294) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 765688905285599240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 891810587452260388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 972886377069330468) (lf 1597575)) (node (lf 16174817455) (lf 1008923977362178134) (lf 16174817455) (lf 16174817455)) (node (lf 7852499013) (lf 8043699252721969889338) (lf 7852499013) (lf 7852499013)) (node (lf 16443662547) (lf 107756703219720) (lf 16443662547) (lf 16443662547))) (node (node (lf 630797) (lf 3539327) (lf 990910671452045350) (lf 630797)) (node (lf 136352328237236) (lf 7896107262643771342864) (lf 136352328237236) (lf 136352328237236)) (node (lf 138003542139091) (lf 9150548943038434689100) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018073) (lf 8707529812508821061644) (lf 17249018073) (lf 17249018073))) (node (node (lf 98966046916740) (lf 878300895061114926) (lf 13289095238) (lf 98966046916740)) (node (lf 8412634141899923931268) (lf 981896874993221656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 909832138022010900) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 270361) (lf 1080966176089964602) (lf 115462277578826) (lf 270361)) (node (lf 59929625468997) (lf 8855301945472603127860) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 13154115652) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 9002902902068126203924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 990907372917112868) (lf 4630683653)) (node (lf 102816619602099) (lf 1117015863829921888) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415255) (lf 7896125303430559924288) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582389300) (lf 1062942977795899400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 107763548586026) (lf 9731956871)) (node (lf 7010609527555859234970) (lf 9150593946049359642640) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 8855446079352376918102) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 9395552268) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054144109948558278664) (lf 1008913530592428078) (lf 1098997068951617624) (lf 84628054144109948558278664)) (node (lf 118211393151111) (lf 1135030259721961496) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 1564708) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 103364025417748) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 1080969474624847936) (lf 14496366680) (lf 352291)) (node (lf 130306960629901) (lf 8265069185507607035956) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 14094426194) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408175) (lf 8707836061681529323540) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 11408850982) (lf 13745036271621)) (node (lf 1387172460461703188) (lf 918813493921251344) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 9150566950839874437184) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 13288128520) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 9003001993354556440618) (lf 9731956877)) (node (lf 532543) (lf 963869282075574296) (lf 532543) (lf 532543)) (node (lf 139103053766861) (lf 105014769303560) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067049149) (lf 801717706465624076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 1008905283517022260) (lf 118760409858116) (lf 14698373275)) (node (lf 57730333745161) (lf 7379562416274619760686) (lf 57730333745161) (lf 57730333745161)) (node (lf 134156258156740) (lf 122610311200806) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227907) (lf 1098959680723795988) (lf 3227907) (lf 3227907))) (node (node (lf 32438747488267) (lf 1008916280780783688) (lf 990910672257384536) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 9298276004821570879540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 16376127604) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 801734195516096548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3449251) (lf 945863679390810150) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 8264952072126085890064) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 8265105225299742343240) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1098997064119549960) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 112163272884248) (lf 11946229810) (lf 14161436819)) (node (lf 2105537) (lf 963875879145439256) (lf 2105537) (lf 2105537)) (node (lf 1843297) (lf 882810539720867852) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 9002893890470824935436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 516111) (lf 1080971125167358006) (lf 1062957271447568452) (lf 516111)) (node (lf 120410416455883) (lf 9150666020136072118318) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 11946156082) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375385) (lf 972880883537870868) (lf 3375385) (lf 3375385))) (node (node (lf 1351139264657915916) (lf 1080976073842098252) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 6241853523) (lf 8265105215404137693238) (lf 6241853523) (lf 6241853523)) (node (lf 1657395039200723048) (lf 972854491231649800) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342661) (lf 1062947375842476068) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 12617318436) (lf 548869)) (node (lf 11142328850567594852390) (lf 1008919577168183374) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852499027) (lf 9298167919530025418806) (lf 7852499027) (lf 7852499027)) (node (lf 1990771) (lf 801722100888010760) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3375485) (lf 990900775847247910) (lf 13624369291)) (node (lf 1107989974220161174) (lf 8855256889685120040976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354476007638) (lf 9150566955237920948296) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872528070710259515496) (lf 134148204068872) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677893651) (lf 123156241842200) (lf 8707836078174203740210) (lf 1677893651)) (node (lf 1614019) (lf 1135012667535654936) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450662432) (lf 990896930777956364) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007735) (lf 111060070252556) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 900822190994817082) (lf 120959567364166) (lf 1319055)) (node (lf 8043708269824413548682) (lf 9297978767246163886132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 1564860) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 7305793440084505690132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3359063) (lf 13556596772) (lf 1597587)) (node (lf 16174817425) (lf 1135024764781297750) (lf 16174817425) (lf 16174817425)) (node (lf 65426915254343) (lf 9150566947541339553850) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 6979616776) (lf 16846315699) (lf 16846315699))) (node (node (lf 918813498284261508) (lf 107212047581200) (lf 129749620686886) (lf 918813498284261508)) (node (lf 11585104751532957843482) (lf 9298059812248247402512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675210) (lf 8855446073854818779212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 878307492130979886) (lf 14497054808) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 1008919572671741976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 972882532805312532) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 972854492306014220) (lf 1958111) (lf 1958111))) (node (node (lf 4362346521) (lf 900825489529700416) (lf 134153975529546) (lf 4362346521)) (node (lf 100344827939107644646129676) (lf 7896107282434980642868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 107764958167108) (lf 7584194661) (lf 7584194661)) (node (lf 3309861) (lf 118757188632596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 107762072780933) (lf 3490145) (lf 118754235842596) (lf 107762072780933)) (node (lf 133603213598867) (lf 1117024662070427760) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 9298077853035035983936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 118759872987144) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 8707755008982864412714) (lf 13892706439)) (node (lf 106115557187765) (lf 810743593928343576) (lf 106115557187765) (lf 106115557187765)) (node (lf 8389402717) (lf 9150593986731289870426) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 846770197829599244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1099008064067895404) (lf 1269787)) (node (lf 8486466157489704943750) (lf 6862999539014284247086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 12818645028) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 972858889278357524) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927598900822020) (lf 1135014321366990912) (lf 134155183489116) (lf 10773348927598900822020)) (node (lf 8707854107422429315212) (lf 9150548929844295155764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 14967046232) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3195187) (lf 1098959680724336660) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143287027277830) (lf 3375473) (lf 1062947375842476070) (lf 9740205143287027277830)) (node (lf 134702859460787) (lf 1080943082922508304) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288969) (lf 9150666030031676768320) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 14496235528) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 1134986279256612880) (lf 990895284060651570) (lf 3422724115)) (node (lf 1564859) (lf 1135006070465789976) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520908) (lf 778248) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224653501) (lf 990895281510514700) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1279072873855795220) (lf 864791194952532022) (lf 7969939303522319876164) (lf 1279072873855795220)) (node (lf 13490503876) (lf 8855337970971087274030) (lf 13490503876) (lf 13490503876)) (node (lf 7986798663) (lf 12819185706) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8117333085738890510356) (lf 3350935) (lf 3350935))) (node (node (lf 129205167022219) (lf 1117002666804314147) (lf 1098999263142936668) (lf 129205167022219)) (node (lf 7718264915) (lf 8265006136212335362102) (lf 7718264915) (lf 7718264915)) (node (lf 16040911055) (lf 1099000919121363032) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 945849385739436068) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 945863679390810148) (lf 1138821)) (node (lf 16040452267) (lf 1080977173353726030) (lf 16040452267) (lf 16040452267)) (node (lf 7852417045) (lf 8265006138411358617658) (lf 7852417045) (lf 7852417045)) (node (lf 7986896979) (lf 990873288056143880) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140957195) (lf 3473789) (lf 14093533222) (lf 1140957195)) (node (lf 1581239) (lf 7527136352371890192400) (lf 1581239) (lf 1581239)) (node (lf 1794139) (lf 9298167929425630068808) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199448) (lf 846758103201513484) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3556974613) (lf 136350381572120) (lf 13154877508) (lf 3556974613)) (node (lf 1613893) (lf 981894675969933336) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 105013292859412) (lf 141302345441441) (lf 141302345441441)) (node (lf 115457138689183988937637950) (lf 115458116829196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 927843788759089210) (lf 8117513257211776352326) (lf 1564827)) (node (lf 1679437) (lf 9150422829054728552500) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 122610311987292) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 8117450179329202356244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 14093533220) (lf 1409359877)) (node (lf 63225610018867) (lf 1080983768276009050) (lf 63225610018867) (lf 63225610018867)) (node (lf 103367511432038939215151126) (lf 7600959383852160712768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131123) (lf 311304) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 810737552788455440) (lf 12617859114) (lf 1171471)) (node (lf 103916399583387) (lf 9150503874056812068880) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 9298276018015710412876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 76972793561100) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 16376103028) (lf 14429642887)) (node (lf 118211393167559) (lf 1008923970718318616) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 1098983322371915796) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 8707854071681992327180) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 927847087293972544) (lf 1062960569982451786) (lf 6510092321)) (node (lf 112713566560397) (lf 9150485879449511854132) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 13288333382) (lf 8389501029) (lf 8389501029)) (node (lf 3309863) (lf 134150351650836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1062970465587003428) (lf 4764852231)) (node (lf 8929061900174174208146) (lf 1135043458626453624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 9298086860234290741312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 891820483057057800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 120957688315946) (lf 9346855575561)) (node (lf 105565801365684) (lf 1080959575597105176) (lf 105565801365684) (lf 105565801365684)) (node (lf 8389402717) (lf 9298276025712291807322) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 7969759128750899150860) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959644179) (lf 900818886352863267) (lf 8707755023276515573828) (lf 3959644179)) (node (lf 40136939708425) (lf 7600869301964008489006) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 14966816806) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 1098959680723779604) (lf 17248952545) (lf 17248952545))) (node (node (lf 10846928735012479320070) (lf 927851485340483656) (lf 8117540285406610391122) (lf 10846928735012479320070)) (node (lf 12322920488879339945998) (lf 9150566944242804670516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 1564776) (lf 1957999) (lf 1957999)) (node (lf 3424565) (lf 12616777764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 1540134) (lf 5033271307)) (node (lf 16443154581) (lf 9297942718657935556624) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 7896125307828606435400) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 16375513096) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 107214463729688) (lf 107764085456946) (lf 10403094675)) (node (lf 175926223028256) (lf 1080963973643681816) (lf 175926223028256) (lf 175926223028256)) (node (lf 778331) (lf 134153237331976) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 7453367388276404027404) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 927848737836482614) (lf 9002956971651933814852) (lf 270363)) (node (lf 50033081294923) (lf 8265060175009817395246) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 1004423674591936554) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 7231925398996240449556) (lf 3326217) (lf 3326217))) (node (node (lf 1053944578863022218) (lf 1135017070347386952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 7527172402059630149686) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 134153237332072) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 1098971775351734308) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1062957271447273508) (lf 1138823)) (node (lf 1433745) (lf 981902379597906006) (lf 1433745) (lf 1433745)) (node (lf 7852466245) (lf 8043681238323460374586) (lf 7852466245) (lf 7852466245)) (node (lf 7718199347) (lf 93461307228168) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167521805) (lf 3383707) (lf 15838576678) (lf 5167521805)) (node (lf 16711688373) (lf 9298023783451228373008) (lf 16711688373) (lf 16711688373)) (node (lf 104576584825608357357961242) (lf 8265069198701746569292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 7969660049559096819724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10000416900) (lf 138551552344088) (lf 107764756840516) (lf 10000416900)) (node (lf 112713432342661) (lf 1135017065582231576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564941984) (lf 1004400583371014164) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 129751768203276) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 981891933633462330) (lf 8707854103567829532742) (lf 1564815)) (node (lf 59929625469003) (lf 7896071253637961613364) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 134155385405556) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 108861583835156) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 15838576676) (lf 2483134469)) (node (lf 63225878437907) (lf 1135026965952036954) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748119) (lf 9150485886046581620800) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 11408850952) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 1062952877561839658) (lf 5301739535)) (node (lf 138001260109995) (lf 8855401004873196158992) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 9150593980134220103758) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 801717702841647116) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346057) (lf 981880387217866798) (lf 990910677894529112) (lf 48929945346057)) (node (lf 118210990497927) (lf 1080983764853276696) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 14966816804) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 9003074034455920082956) (lf 8658034801) (lf 8658034801))) (node (node (lf 1335331) (lf 981891934036115520) (lf 129756465823826) (lf 1335331)) (node (lf 130306960629957) (lf 8855355988668131672116) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 990902981514461258) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391789) (lf 9002956945263654748180) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1099008059235991588) (lf 13355901063)) (node (lf 64324987412517) (lf 837748699420622864) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 9298122889031309770816) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982748852) (lf 990899676335603720) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224996691971784716) (lf 1008885487811190800) (lf 8117540263416377835562) (lf 1224996691971784716)) (node (lf 138551150198964) (lf 900818886352863256) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369933) (lf 9298276037806919712880) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 846774595876175884) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 963869287243235380) (lf 8117477227315245695044) (lf 14698111123)) (node (lf 57730333745221) (lf 9297969756748374245422) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 1826854) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 9932423188) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 981894683016511560) (lf 8707854110164899299410) (lf 1400875)) (node (lf 131405532717199) (lf 9298167918430513791028) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 15839256684) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 6979633188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3252619) (lf 134153036005414) (lf 5033517067)) (node (lf 30239992635415) (lf 7527082309176361648144) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 9150503904843137646664) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 990910671452045320) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 109962102112280) (lf 9002902918560800620594) (lf 14161207443)) (node (lf 1441222253865320480) (lf 900825483422728216) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827035) (lf 765688908842614796) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 8117450174931155845132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221207) (lf 1008906383028650038) (lf 990899677141106756) (lf 221207)) (node (lf 99740291179273090748661770) (lf 9298140893534214635566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044900) (lf 122608164421682) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 801722104512135188) (lf 3457297) (lf 3457297))) (node (node (lf 7315218445) (lf 981896882039767116) (lf 7315218445) (lf 7315218445)) (node (lf 1089988771729391762) (lf 7896125297933001785398) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 103363488350216) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 11945787428) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 990900775847247908) (lf 1204363)) (node (lf 16174669969) (lf 1080981569252753494) (lf 16174669969) (lf 16174669969)) (node (lf 6241689621) (lf 8265060181606887161914) (lf 6241689621) (lf 6241689621)) (node (lf 16443662515) (lf 108856349065224) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787531) (lf 89619861889040) (lf 1062968266563715110) (lf 112709673787531)) (node (lf 1531963) (lf 8043681215233716191248) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 9298122895628379537484) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284696) (lf 9002677717688710758412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12080816260) (lf 819750800632234030) (lf 972886383780364358) (lf 12080816260)) (node (lf 1026930679425286276) (lf 1008918473160097816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 12819005460) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 945832894541742092) (lf 2056383) (lf 2056383))) (node (node (lf 270353) (lf 1116994973108994106) (lf 118760812511306) (lf 270353)) (node (lf 51132458639373) (lf 9150449850652492824628) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 1004418178778546244) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 111060607123476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 115455700910116) (lf 4630814725)) (node (lf 102816485367955) (lf 1117015860944044099) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 8043699256020504772672) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 11945787400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 900809545336029200) (lf 882798992432857130) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 9298167898639304491024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761947) (lf 9150593984532266614870) (lf 761947) (lf 761947)) (node (lf 16846119099) (lf 972854491231862796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573015638421454868) (lf 1080971124630487086) (lf 1062970470955843676) (lf 10330573015638421454868)) (node (lf 8486466157489772093634) (lf 1117024657037197336) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 778276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 882786895388770324) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 1080971125838446656) (lf 129756868477016) (lf 417827)) (node (lf 1062970472097464516) (lf 9150512901047276126260) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 14093639762) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 9002983966861419020308) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 972870983906312230) (lf 40133852274697)) (node (lf 12685058227) (lf 927820693310210064) (lf 12685058227) (lf 12685058227)) (node (lf 53332287348761) (lf 9298140903429819285568) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 972886377069330440) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 1116982327450206224) (lf 1062942977796407338) (lf 10805715085)) (node (lf 516155) (lf 981883680853491736) (lf 516155) (lf 516155)) (node (lf 139103322218701) (lf 14966816776) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719085) (lf 882808890453426188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 981886983751221386) (lf 1008913530995081268) (lf 120959433146436) (lf 981886983751221386)) (node (lf 12101532535098123534404) (lf 7527136368864564609070) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 134155384815654) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 6567806583544469602324) (lf 3285391) (lf 3285391))) (node (node (lf 90068884532267569981440010) (lf 1080973869248479267) (lf 9003002018643323879512) (lf 90068884532267569981440010)) (node (lf 1071978770998018190) (lf 8264979114614571089974) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 16375513183) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 103365501861924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3506553) (lf 972885277557686310) (lf 13624254603)) (node (lf 11437512784544503480342) (lf 8855247882485865283600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762043081) (lf 8855401035659521736776) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440393833) (lf 120953259130888) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 113262784528408) (lf 129754318340146) (lf 7748434236364146507923)) (node (lf 565315) (lf 981890277923356696) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 9395757068) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056891) (lf 108861046964236) (lf 1056891) (lf 1056891))) (node (node (lf 778255) (lf 1135007172595253302) (lf 1098986069003403332) (lf 778255)) (node (lf 129206509478091) (lf 7084369478396991160372) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860028488) (lf 990896933328093234) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408153) (lf 990895282047385620) (lf 3408153) (lf 3408153))) (node (node (lf 164933992267788) (lf 1117004870861127756) (lf 164933992267788) (lf 164933992267788)) (node (lf 5973368901) (lf 8855401025763917086774) (lf 5973368901) (lf 5973368901)) (node (lf 1657395039200706664) (lf 76972793364488) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162439) (lf 107764756545572) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfea1fac30d07e90d161848344889f13e4227444d89f21132225c4f9089509460e182508497070c125424f8386093a0f8c1c103e10d1e184834686870c241a1433f86120cfa1a0c30906810e26185838887170c2c1c543f9861a0fe2223c4f9088d112627c84488a2b13d428a52018bbe4802257c4f7095d12ae27b84aa895313dc25444ad89ee12b2289c4f50a25144627a85108a2f13d428b52af861a4aba94fc1c1253d48ae27c922aa487070c92152f5808a4852979c3b70b954bc609f92ef90861e0643e87808f2b1e540c0509b8fb220be424882e8faf21f43eb4f599eb2426a976c20d010207b290ec55924394bae2da85bb0a7d4ba60ad811ea5cf070c35a86af04a1031606280c100514b963a0846b09920434962926525bd4b8e9648604a0fb41f4200841b082e3e2a83ed07d081e102c7c6507d9f62108c8b343f7861a0fda7acd2e31eb2108c83e52e3881e102c7aa52e189924ae296fc1a10296059a96ec40f22d14b66211840f22d54a3e39c84f125a20f944198835112e222c41f882925b24a3a96dc14b09e24b441f28833106a225c44587871052059c96cc171085d4b5e39c846909924b1496ac1a325a7212c0b387918fe61e4295cc1af25714b460a986ad07ca125a967c6b5057d4b3604a925b02c9141e2768506a59711c42348457165d4b262ee85db0a7d4b1e421887b90fa21ea962c4ed0346132428152c398a60f9462d52c19f2a45d4201916ea57f3f0c8bd840d23b14af6389871b0de50fde31483f6a57713e433a83350899426e7ae909b081a420a89acf85226a103488d43f781fa0fda95cc4ed0e82140c92682f4a56f0104909432180860c82160c2e705811ece3f287b2a56b03cc1fc52b389f213d424352b184a200a40f0815905854abe27b84f907e508e60df8238a55b0c3407983f6a5571ad416052a9a5523d142028f48a553107c206903ca48f1d1492352a7861a0fda952c065244f216c3b6c83d0ed91eee91387baa54702d410546118ad2184413c852103aa1d9c42a42c385ce0b0a950c2e70d6a0b0a94fc599011207ba94ec5470af54a6e2f485e50a7d14663a78518a533025454c5191a32245cc1aa914ca3230d6c1a791909e5f11e463e4f0b88ca117c2318c8c9ddf3bbc7858ef707263cba785ceef1e160e4477d4f0b872e3bbe7868f0b073a3bba94bc2e70c36187c162529587320e548bc47fb907a1fea949c6ef0ca1395e7398e830816395a948c11302cd4a3e234850287bb13d405f83dca51b1d4428b528b8e921be2944c5d705c602d410452879112222c43452858e660bda941c5d70b5617ea179c73505e54a06276873d0a0949fe93087430e5549ee3a8927a8f8b220c3e2527d8b5616b4655527b89ea06cc28c5279817e038213ec2e104f949de3b587f685ef0b7417b527580660c4a939c30900aa03241a35271a2ba0e84788526f80fe0e1a936c7e724d7225c3dd52698312065c070526789da14140b2926590821e264458788a4c717f4913881ca4c31ac4357853e815b16442f640a98152003c056525f80fe0e2292bd25d22c6495c8a9525da4ba0e541c98f16a4bb46941d08f06a4b705e406b5259829a126292bc39b07263bc28fcc4fb019247e292ac07f0715494e9299163073e3c5a929c39d07463bc2928cf13238a0e848af524f8b1a171a926c7ef108f212442342f7835e0bda925c6ad02a60a92924c2e70d7a491e2ed872aa48b13dc17386bf0e55490e31480fd0499490630c853f0cd6194a91fc549038d48f62b58053065948ee03188858f421dae442876aa47303c48f952378d6a1caa91ac827112e1df2919c0cd00c548c63ab87f4a45f0abc0cc486390ee218a407c80f11061fd2916c53b0a4e0c861dc8320a45719e4098844aa447068c0c085030f26225c41f522180860c7290dc783109221fa08fc6b30955046608f80110231484e03e80a2902313d428c47ad86161eb23e4c75b02291eb62cc808907111eae08a801f0eb6037c051475b81de03b40cc40038006484c90d803124420c1c01583210062156481b40058ac6001437ec57b000f488c3d54003816a02dc06692130f92486c018800700061bf41c783af204e160c1bb88110eb61eb40028fd2a3f317ac1ee46fd805602b218dc30706351bee37d87110df909a60e1826923f11ec627d83dc8ecf1d9c3d852298f5e200e41e8802a44f225c43352259106203a3ffc30706411d5e3ab87fe800b0014000856303a5488e4418856a4430eec81b5215860e485290fc01f023948761db832090b31d6c42c47c9806240d23afc75f0f910c7e183831ea43700cc018900ca4331cc42fe5217910a1eb290ac55b0641484e018802d1d552056078811c8ec71d8c40a521185f20b3a907c7370d1148363dc886f0f19482e44187aaa413158c2bd520781e60472902c0db240721143bbc86f0eed1736095812f005117262e685250b9104b609681290051480627b837d07b905f60be81790d4e0a9c36691ff8fba225c44342f585ba0bd28fec081041a07c232bc26101e20932328c6570a4e19428fdc46b08d2114c59951f981e2187c1264e5f869a0d6c1ab8e5ea3ef3b5c75282571dd947d61f289f4a3db010c8f651f3808204728f8c3ff08223eca8f7c03523de00b40188e8aa3df00d470280371be100d60178035007637ca8f6c3af0641) (q (ReplayFast.packedGroup 6 0x4340b152fb83464bec5ec8223044a08645cf8a8116aa02543a09378a5f71cf40d19387264a2ee497d8a81042e08841678b55173e1ad42eb933f265e1fbc25884b910462f3c9b5815d177e12b405c93a386da0f3a97dc73d270e4c945dc81a3266a12c425c8bcf0d664e845cf809525f54e869c3821505922d545c7939f812a4e3a9cec04306354dce39f9372a7371d1c26f9346a7331e043ba539782f24dda97dc2cf26ee4dac97d53958f521ff29c9c05f08ea036c9c8d2030a0d4e3e05a81d901ae4a249c6d26b0ee14e2e356836f09314e2605c83d0a70f2f7416c8221042a088c5408b5517b2067c04a80b50bae1cc49c2c5ab251d4e0e2679334a7031afc257537f821a04fa0a4c14902cd4cd60d1809525024cd442281790eee035a9bec667024e10c2995c5d526554dee05b83d106aa17f29bcc0b526ef0bd499c80d6a6eb1ae40aa824705894dce99f93170bf54dc63c5936f8f0204fa9b6c8330f0d4dae1be936982ba12b23cac7890f294d9e3c88892a6cb07e4766536382a61ab41534ecf9d9e07e486c536182d24d7e3c680d6a5ff4bfc282535da4b605a29adc5e10c094d662ac8318a6af4ce417a5355896213645e7814d0d4a125c0b3840f0d954d4e0ce8ae4a6a317541e7534f881e456a9a6c18d01c14d2e0a684c30d4a12629a4c4c9265d4d1e0d88516a66b068c99a534586fa47e29a1c1ad016e17542fd8871108e208c28383d108a20c8c1b253118d4e222c2eb81d910ce49ac3ee9311041105f635386cd02fa221c9358208a683057435f84ac8bff04340b345f98bfe1c0c2fc533f83424ac2992c1a3099a14149978841173e1e2499252b18e7e0bd25e3c1b125622f1c572533d8d9a1c242fd533b83b2082299cc7790fdd4cde3a082f4a66b4a04999d26502d14cc60a68168a65f1d04996c2f5249a1412995c0b7079d4ca605f9200a64f21b42fe532585922e3c04e9323829605a2990c07f01554c7e1138bd8a63b1acc256531b8baa0c941e853198dfe0bd298bc7f110e52f1e0ce81b11022145c228847b09b62f1c5e7810d024a05341f281670f161e1c4158833085e1c1c24b5315a616141a989c7830fdd4c460bc82a6a61f053435283e5092d4c36282930b908e21c2984c81d0ee14c1e2ec820aa60b036c3c6c7770f194c0e3528496a6030e548065287a50e1b3297fc6cd25fb21d442052fb816e2efa96dc851107d4b463b2883ea59b0d1c1b352c1810202243d85205835a02649028504a56312c428b52a38ec21e6a94ad20525014a3e06b85fb251b1dec43952838bbe0f7a93ac5df0c09499e3528838a4b302dc06c525381fa18a41275251801a006408e52478d96152c366523f83864ac23d5c0410f55488e25f92da913b067c966489b89da488a44cc65f251d18460dd8610912f068c9334895a0fa4b02445c731250522269299250910713bc968487d87364a5243bc6b1248d21be17192a2909313d494642f385ba0bca41ec2ff24e920e627792588fe706e491f420985c608220efc1bd03bd0dee181837a8a0b13b4282432786020c9a196c301065909fe170827e83ab06ec0ea41d1837607420e9c1bb03a5073e0dd81ce84170b8c105437786060dda151c2df0545081e1718206838f06e40e3423b837e08ea178c2dd05e10bbe16e82ee86270bfc189432986020ca2195c301065512662778498879f13cc1e747978fe61e5a3f8c7f30fe11f6e3f987da8f871fcc3e147858fe61e123bdc7f30ef5060642481808f1f21243c7481b9092206a411c8491045202e42488388ef321243bc47e59092202a3c1c8490f05002e3f2800a8f531f943d4476f8fca1dba3e5c7e50f951d8641e876090db21bc436482190de2082404c86f10111efe43787be8f7321bc3dc47cf90fa1f3a415c87d1055201e43e880690eb222c4444835911620d240cc88b10311f7e44587de8f9b222c3e647b791161eda428c89710a11d9644b87649067225c4194827912e209a40ec89710391f7644b87dc8fa7225c3e9486590ca21d2409c87710252136441884c8eab220c3aa470f913a1c3a42ac8990e1d214e44d870e90a32254387452190a21482427c84f0a41213642685208f3b2154290479b90a614820c0c79b03011e663cc81808f2f1e740c047938f2e06023b2c7930301002e3b2800a8ec31d84005475d8eba002a3acc75900151d563aa800aa5f30f241c552f7808a1ffa152c2df05490a9e16f82a6892f13bc24b442b89e210aa217c4f1085d10b6278842c886313c421843cd89e60f321e8c4f307a10dd6181837486f30c0c1bc437386060dca281c4ed0a0513fe27684fe8a0313b428051f1883247c2976c1c125d94876183921ca5d313dc97452cf85ce4b3a08fc4f7023d146627a851886430c1c19052ab85ce4aaa95ac30d25694a060d6928085ef1d0417b526f861649ba92ac30b24a9492e16f924aa4bf0c2c92f523d860248f2916c04324594886183922084270bac10943e189f60f820f4c1c103d107b60e081ec83d707040f551ed861647b218ec3070639129e27b84a686330c1c18c438d86160e321c3c30b070d0e1618583848caf070c32b43db89f60f6a1ecc4fb07b10f7e27d83de850f0ba414343f3861a0fca162c2e705890afe17382be857b0b9c15e41ef838207ba8fec1c123f909260e18248849b070c12643fb861a) (ReplayFast.packedGroup 6 0xd542b0804d0659525e302949585d60b94114549388664ab284dd09b086152462eb85faa8d31194a34548f85be1a9c428548d8fa61f9aa45c73f26ef06ac9bb53d587e2113a313c62727a9522635386cca90f156c91054858e9e4d1aa41c1b10a314f5e05c93d6a5fb12dc352873303464bf49de5425835a02dca128506a9030194442c885038d51fe1918366a8fb057435f84aaa8f702ec05e8028971f1d1c5c7547982961a9c152484983662122a3bc677050d51d625a836f234151ce0d88810a8e306b4a01546f835a141aa36c1d9276d51ae2678168a8d3049432f842ea8cf08aca32c62d04e5518e07b8028a8c317542fd53338346053425c927da666140a13fc1230cc209fa797d27d19a616c46534f0b9e162cec5888461165d3c2e7858f2f197d515e234846716295156a2a9456a8bf04c40cc545588ea5152a2ec5ab0da1516e098844ea8b31a9497f5457a8ae320423b8b0ca8af117422f8b14a8ab11cc22d8b32a35b197c34451579dde21f48ab83a1235903de07d80f70331514e2d68b4097ef048c0928bf6a8a3069c179544f80be4fc2a26c4c708d64ae25aac1ed0bc62d52a25c5eb01920f7aa0bc127282d4d8e0ec9362a893011408d544796f630ac6638b3b0e7e07643568153034e5116153944505e94cde0d781d90d5a054c99b82a7288b1f7c3f4544380fa1ee25eecbdd06251ee62c781ec8f6b175c0ec81ff0f6a1ee493587ed041205cc95854418d5a054c3ee82a6a87f07640ff87b50f7249ac3f682090e060bd2a1ec14d097e4a42a1dc38302ba4c7c16153fb833e1cc404b93faa7cf21449f3535d833e1de43c7935ca87302dc0cf9437a77a50d690180d6a7fb1cf40d693fca7d74fac06b53e5833e042c02f93e502894c169828162a5a313b422f812525a2141aa13d42702ae0922a19c5570c9d50c602581d4a85f017c0a15427a486509c125542d8b2e07baa15c10b033a059aa14c6a50d994dc69b8816ca84f189c2555425879e508e4108844a84308b4925541b898e06a4a0d541f81e20922a0ec1310899506e235850325fb4bf436547db84fa1f6c387417d83b205f297fc73325fd5066186830b0951505e333827c87070e0c0ad84aca7df17543b88779103a21c49f753ff86fa4ffaa0ac63b02263f0aa09c731033e16aca00c095251d4ffe388871527ef12b40c687b0a7eb4d9c0b453c78f1e1f8a3c9c7810f254da6025856325454d5602080a2a6a7053424b534990b2213a97dc3d1079e15849e38378829f053c1524149821205225eec57b17b321643fb4bd5824a1e525e3c08903d92ee689e8f7d0846444a5d7d2fd0a052e7e3c087eb05e92d562cc87b095cb15bc1a24a8196aa2a0497d8bdd17722b945cf8bd50e8e2f1c5d78311273a443a5cfca8103464fdc5cf822726922f62572cbdd177202745728119021a3a4a9a4ca8103464fd2997c5250a6a194a5eeca8116aa4e6c5ea81a317ba4d245cf531f83da07a42cc936897bb08845404b5597ba2d545dc8bdd15024bec2d8912d179f08942e44b5596aa4bec9ff4b55a6a612c4540931f277a2f5426c8bcf0d4a4d545cf821b044e2d549978bd8a6ab0bcc39a87ef0fd2202c3c7887526a94cbe2d58731250f4a1c445531f95022114425886d0fe20bcc5cf821b16aa222c98f4bbf9056210a5c2cfad239a108c2079163236e010c916831b08f60fca540ca8125f6067c04a940117ba2e145ec8745177e2e7c77080a90b7e4cbc5ea84df0df24eee38e8604a65f4eec9974bbfa8262e165408095033e4bec2f78b85173e08a439f8ee126ee02a40bc80b728122efc8fc837d097e2f3a5c7c4df0a2d2e1610a940117ba2a0404a819f25f62d5417180b5271e035c5c7877124d64a240eb92a1028e05745e7828f09de2b945c281230ec950460868164a8032a0404a92fb28022e7c77080a92822504e1118bd8a8234bec54080951dc250045cf93830b562f54896940f8ea206cc1de8516a81b480c9df540b906a2102a04c2f5280f05a4a02c78f0fdd500e05b80d6a8032a040cf82f30fde1e3c3bc93bf01ae4d745aa80b709ae130c5df8bb9268a2f3a9ffc4d522514ff62ea80b7251d4fee2d493c2a7f3209c41f8506a7ef133499753f58e7a1334282884510da086c5aa85d727e716b42fd53f18246050a9f7c3d106a217f29f6c70b08614fae3bb8798a7d320d440f53e790ce17ea9f2d39901b14f462ad86528f87175c05a8825103a1dec3e1886727a14f8e2eb80b5107e2114935877710da4f4694493d101ad4f86389871b0df14f7e3a386b50df14f7640e83cea7b719c439553d986de4f5e2ec83cea7ab188c39553d38bb208229e8c1f70bf54f3e2bd93cd90b21e829e5c60d10994f263f788470a0d4f1e3b1879aa78b1acc26d86f8a78702d42eb928ea7834c2406b53bf816a035a9dec4cf0e6614129ddd2fb096212e437c86b3179d4ee60eb9288a76f052c35382a6a76b1d3c28b53b38b1e07aa9d8c31122a54ebe2ad831ea75b1cd49d5c2f50d9a4ea643a87e8a74f06ac04c9376a74b0764153538780be0362992c1af265d4c5698a85faa5f74bec5ec8225150208645aa80b504462e7c0d0809501ae1ddc3f682eea5f74e1c97d8bd5264a2a0410b822127362d545cf8bb9274316b49b5c5d726e54c960cf93a1173e4cfc3f7878f0e7e2b9404a937702f2))) (q (ReplayFast.packedGroup 6 0x3514ab38d3b006e36d269dc4f509ee34ec37584e49a9f158c2bc4d3b9b0a374cab38d3b2a7e13d427b8d8b1a9e54ec6cb4d4f9ba6353c6f1c6f11b770be413582d89a9f1fdc42c8dbb1a9e158ca758cde9b7719f434192b31b193616ab384f509ee54ec6c24d3b8a92151c69d4db5807234ea6d1c58f03dd362e6c58db5081636ea6c5cdd30e2e13d427c8723072a362c189869f069212126c5c3951bc60c4c6c58da29bc70e541ab83129b47368c6f3840b1bc535166a28d229bdb12e46544d45aa7e37046a28dcd1b3f101c6f04d9989ea13e42424d518ac635426c7c0f1049d362e27a84f90692122a6aec5631ab935160468d231b1636641e08d449adf36e42804d459a8a07e40f98ded1ade363c2ab95729b333664957956f1b3e10146e055738dda52e2ab8c4bf2ae1367e1cc92af09ea13dc6cf84912ae31324650556f811a0f02ab6c58f0b8936e698585fa9b334abc6da8db9080a36626c5cd8b1b9a4abc6e083fd1b8d362e04692f5078a362c13886ed2a2d55ae029856b065552d602185592969346e3ae88131a35013e02787549b4f148c6d35569976a12e45d95567876e55962ac92f6aac70be416a556189ee13ecaafc0890b320e32aaec61f049d556e37784e4aab3005c0515557801e14943ff555585520b42aa9c0170719554615482ceaa9f0a1c14e554d8df209b4379554b8c3e19529e9c0b927a555260d195450a09551e074860b25454c9e99382f4aa8b4c2c2fe5327a64e1fb2aa1d3a90d9555062328bc2aa7f13e427b953ea55f1874957553f81e60fd2a9ec69b090d54ee37884e4aa73096c0e3553785f20a72a9ac58d07094e5e26b8097033e1cc49cb9408aa671afc0ae82c2a7571cd435293aaaa630b2c95552378e8a48daa97cbd90af154b607b92a6a69b060c9a6552b8e9a4d1aa94c29f03dd386602981d29c0f381c12b82591c09381e703825b1c31549e29a81eeaa471d2c34f94bd8e421812a5dc6b3094d52e62c785caa963163c2e3545b8b1a0e227b9c5990715360602180450ab615646c08f73081e3c627f1c29909193dce6c0840f2072360420781f9239936ae8f5905503f23cd26d4c48d1b4a1d2c3954da5891a19b42424d819b023a4a6d0c5630096074a6c0cfad03f23d0a6bfc2571ee5346e03785831a3535e60fc8e6c9aeb15841aa804d065535960fb8fe29a5f1ad437a4d2b8ac650c2693cf19239a07e481c4d1b87360dda689d1e11a0b411c0fc8f2699fb0e841894cf18c961bd2670c67928b5336601b80311bf12d1e90b87a09237126c95a45658e82141228fd5150d110b6e17382e52a4508d669e94b11b0e33c46bc8d1b007609540738d05046a0b6c3cf8d39038d0b6e6aa920b0f8a08e428f81d500963382150c7c50f3d08d669e8da119fa52a46b294b11af2095401d8cd91aaa06ec17382db05d60b9413c8d131a4e36ac136869b12362d1c5a4865115020a8411a86ed0e7636a4344854f0b0a21e40e388510f3e15944264d27a95235942108da505ce0b9416a86f103ea36a2689d4b11af233f4a548d6501ce34f412a803b2a4e36ac2a9860d038e1e7c3e281d90475341668d82e705ca106c6d5841529723692678cd871a7a52c46898d0519e1349634d8d1d84da1942686c2f31a0f1d943f34d05883e10642118d071a0a343468ac26d0d364a4a689c2e705ca344c68a841f084635fca5c8d809a27344c68e8d25083e34aa692cd131a3a34ac6f48423297637ba68ecd550ac635d46938d291a3a52ec6974d1d8aaa00fc17f8d550376183412b840b038e34943cf884d0b02161ca5e8d1c9a4f10742088d2f1a4e549e17482e52a4935d62118d74aa4b09b4a514d7585ce0b94167826d1bb935b60d094089a2752a417382e51a26107c2118d6d297235d2a91c6ed05a95486a648852aa3f1baca8ec5570ca9546e09d8064aa3316342e555178d361942a8ac7f11101544e14e867d0af552f61d994bc8f9708ec3e5879caa231ceca87c68911021fc417a550d8e760bd2a85c0412a1303cc08b55078a4a541629a864caa071d9c3fe5501802e029aa7fc011003e0292a7ec011003e02aaa7cc2e705d253e2a71c52729c553ee6de840b1bb952c617382e9296253e6130941ea963347c6cd94b1081a36f2a7bc063244e15e29cad3950fe5525e3948719292d53d62b08578a9e7187495354f1838e4e5418954ef807e00cc66d41f18a6a07c2a76c8030f35369e29685ca9a8f1db4a6e4d399a8e15242a38d389a8f369c2aa8d46a9d70d6c94e482d904220b2a74c0eb0ea9539e291852d0b8d486e90d813e8f7752443dd886ea4bf163492f54e58aae1bac32694e38a6a172aa70c5570dd61932a6fc49b07e553760268064a9b714d432753cda79a15daa6cc599011207c2a6bd3490af553569e68578a9a7161442654d18b0e0ddaa67d2a7299b00443ff53cf8a924f3c3f954cb8aa6095c0e354c989e602e40c054c78aa637baa62c7610f4d530e2ac87fea98350140b354bf8cfa1232193c561064d52f624d925486f301dc2c38378a9770b9c17294b98dde0b52a5bc55b064152d61dd87fea967187432654b185ce0ba4a57c0fd0c520942a56c0430ffd52ae1dd831ca9530b9c175949ea94f0b9c17593b2a94b187c12554a38d360a72a50c2e705ca0b42a4fc07d03d1527633e829ca93715641db8318a933) (q (ReplayFast.packedGroup 6 0x4a9a996c4cd265959a62668cacaccf4c4cada56658cbe10c2b31c73d0a0d5986091813eacbf1cf427f4f719eee3d2a7a0cf711e81579e2ba95e6a323136c2564e5fa322397a442ce21201a0d6c81a4061910a0182af3c4732bcd59762b093ceacb7318c2fa8be6acb31ca43938721050e0ad40cc565788ea11dc61b55e78e7a579c2835655865e17b23c9c793027d594e07c8198aca302fc03d807f09f658841ed564f82ba05541fc47e58fca21c2b26ce6d23920d548c5564b80fa38dab24c34f2189591e742917d069e466a70cc56b1c3159160c28810ac8742f4861834f1c6d0d4e1a99188ac8346bc799839522f93d767a882571eb9587e07c961e9c8355f46d04e07906a1fa26dac0f707f133c60a693f5285105b67038e1504aa39020b5c16b02de05b20b8c4ed1b6a51aa0a2c71d0e2a33c20a0c14502e20502b1fc14b25ad58f60bb8166a04b334459f845f19853fd61dc831a9e8340947a082591fe958ee2d58c4698f316ac2d68c78ac730f949fc563789ba1bcab1ace79167e11ac6685633960a11ac631563182ba0b12b17c04b2bd558b62b18da12c57001c2bc56299c0e38aab13c4810539523639d81a7291958965ce92e117a5588e5ce92b917a52ffe092812317fd39e623884691671397e73c8e5f1ca9588602b843b0689587e155824ea8af11aca2b561d835211dc33081230e72141c421961b8f021f5c43d95c3027e096434456198b5a027474e558588ee5612b0ac71d0e2a5852b0bcf9122023f1ab0ac4df0de5584e34d855cac231ce40d484770a0d556600695589f9b09647e6560f872620f2afbc0412bed200e3d788032479583603d80aaa91b09fca4682f48beb1cdc2fa560b805e3872b00c1a72c0158269788506ac0f0c942185605821e04fab01c13f02ee058ab00c4772bf957fe1aa835b229d57f63a095fba7920bdaafcd22700c54b6e35692daabef0454afac01f014557ce0859371833a4dc2af8c0f707f557be34d848cabdb198434655eb8066018c93bd277107917d633085f50d1a57a643d886aabcf2114af2c86d0be9578e3fd8d8aabc303d412655df8586056405555dd80660d6caedc04b1b425766abe8062abaf1834073823aaa5f54bc18941d1a41609d40e855d581ce08e2ae3c08503d94a76182929caa5b4abca9652d183524b429c9c1a527254be62c892f8ab7319c4ae3510d83564432accc4b32b31516625b94588f77175c3dd545d8e625172a35c1a328d5506e399941aa89f0694a27543b8d7e50ea9bcc1ab26f1505626a94149133117444c55b7ab7256da481c1a3120532fe9658cbeab5306b4ad4559b8972566a9fcc45d27f148de1739236a9930b8ca6453d981724f629c5c1532715574e0d593bea61f12fc9874cd9807e33629eac67127a957460d082f2a77b068c9de55cf817e4a0aae6c5610ac642126c5c5471b15572e02183af2641572624d838aab8f14f429d85cd00520cdc226541d8cf25072ae2c61f04c6194aae1c66104f95706282942307a156fe2c8838cab7b15b41a155bb80aa0662886c2ef24da21ba880c41d08463f02727ce4f220256e41aa9160a20356dc7284e4fa20256dc7275101ab72452287bc34d203535fe6bf8f9d84aa096c8804d7f9afe3eba7b8cf7104ae09547ce4f719ee2096c87b4f77ab76443412d8f76ab77095c12a8fc6ab730d6c1a79188ab6f39ac1a68e5c89f713ec05f8198ab6b069c09f49038972140a480c901120614fa511ca2308be28f2ad9c113021a2b52ad8cafd15fe47ee1f284bf1f6532fe8fd8b3b23f6116465f55af845a09729bdc5d5016e1fbc3f68779104621b49bd80d8ab5b3ea4819825b238d56ae2f1853ea7ff13641be93ff0a2e060c0c384ad0e3a1ec2ad4c0b5286a4a02a04c1a30e825022ad3c5ab0e6217eaad2c0b70baa0f42ad1c1b30ea21452ad0c07d03dd567e38a871d0de556763a1869eab370534aca559988a6220ca058500ab2f068c0b35595834605a2ac9c1a1264556461fa8527299908e63068238a7f31ce40d493f928d1563e12d82591a65563613682f90dda0b62ac5c55b29595626131824c820b04143aa55878c3e193a6afc5570b1e357a43cd1ad104e21e2ac2c7392665560e6bb82551a6d56061b38484aa7310846f055299aea200c3d354d5a9aa071a6afc6ed0b89356e01d95389ab31f140df884d04761604a944d5384a6354608c8d2299e715842b1855f19e6356c6ac8d511aa613e427d8363067d35662b18d5908461034ac08d5e9ab3158c6798d5b1a4654fcabb8d590816357aac0d2af1ab11fe63fc886390c616ca6aec26f023133ce2b18d5d1abe4abc6798d5907fe35426aec5630802106cac08d5899e7158c9578d5908060ff469d8d5d296e33caac0d53f1a4555fe1308814aafb482c3b4557b809615ec00381d2aaf301f40f655778d364acaabac76f10095206018804b29015506aba954115c155d622e847715b955ce2ab8652a957156402194aaaadf010c18f5349a69215e2ab0c68319214a560d69294a9a706f42a194d2aa772e7c09f529d81d6185c3e54de7844a17126edc01f001e045a69dcd3b1a8136d63c8870e97b32f6494e4cd3999a12e46694d6b842608a269dcd3b2ac207cc6b54d9781d608ea6c5c35b1079351613581189a7734ec6a28dda9b0b13d427b955a9a8b07e46a04d3b9a46) (ReplayFast.packedGroup 6 0x4b84bc9d7930bee15d42698c72af27134c65357919852564ca2b972915e930a639d85032b262f7c60c96c918515e3638e87150dee0a2c27197252a665e141394bff844a085c2c4871d0e2a06c49cd85c70a4e5cfc14c864b017e51cc28b845109621bc426d9279011a55e4b92978d04e60a2c23d97850586051cbc58bff0e7e35b2bc6c217044a16242e3973f017e0a64291859d0e52173c046925507b6588427d81472f16068417787ef0fda1e3c436978d2f1f1cfc2fd578da8222cfabc5c73b1ad95e26184830706c95e1e352814d0986125ab29c71d02aa594c1625785aca60942b2ac25104e54f1e3c78c2702d1492eac98c2aa2b315b4b2a4eefa4964f1ca1e487d9dde455c43e83a3073e4562a8ac4df07911a2ea8a868aaf070dbc783578180a607522ffc4d50bfd47fe8ff93b6a5774aec29f5713ae26311abbfc4bb2df95df6a8a91acaef706bc2835779899a4992bbbc8750d8d5dd6b298028a65b1d04996577381fa0fe2bb8c4db0de5570639995c0aedf060c28b576d818e173419ec33d00b1580e0ce810b2c055ca62389728aed70ccc02c4d978c1a365ab52c71d0e425a92bb4c34d29e92ebe2678baeaca71ca439380f52ca55d9e29985390bd95bb618496ecaecb12e461f5025a002438c12b912e997b15641b34b31a04a32f45988b38997b11dc2328cbc96631174598576388660d9abb0c56d068d5d7e1978486aebb187c12656ed86165bb4badc0bf07b55c5e39c873b18c12ffe59f8cad17fe5c5abacc0bd00b15d5e733918506aa46f288bd11706ae0d747215117a22e0d647245755a272444c1ad8e46aea72c3422b8b14aea311bc236845516655d3e25f8c58ae9b399c8ae835b23795d2ea0e8f0aae9331840d48b02ae8f15b419f574583621452b9fc5232e7d2df665c80b916f95aa60af84faa8ab5aa458f4f0ba8aa3c2aba1c8f313722704ac289b4ae830674580565b98c230cc2ba965aae7f14942f64c27829a052c613573d89ae5cee2618ca0ae731534af554638e521c9c3908059089e0c34a3156ed8a625bb28cac591071139fe2ba8e7f232a0d3c8bb573780f601e40cc57358086028a917c7290e4e5becb56922eae6701541a157318b2607b2b97c0850331488e32f9222ae5b044c5705265a4ca59b2b95c00d002e02aab94c46b08de3232b93c1312d820a1ab92c0410156007c08b57238382070c4da963113055c86238873b2e355c7e39d9718ae035c043be51ffa3fe5222b8ec4712df15a8e2df9614a5b7005c1a1490389da4b6c481489b8972053444d546bad46140a7bbc4cf1eee51aaaf4d5e90d155bee2c981ea978f164c5e34bfb8e760434b8d96fb17f55c6e08684d32c7920be41787eeae33043425f963cae2f04342699370ae2b049432f96caae27130c61f569b813a5a6ab87c72f2e1d5b2e23896caae2316ac2d68bbaae1f0674238810d0c665bdab86c19d26fd5c2e38e87150dea0ef437b57098c8618aa96bc10d25ad586e09186612c355c1e0e182869f330f947cc5705903a4e22b81c01b06855b7e39786332dbd5c060a68764adff14bc29a85ecadfb13cc9c586ad2db158f60ce963d05e95bee0d3873b024654eab7cc10d034e1354179963d8fd61fbc3c0878f2c795bde091866124355bd60c2844aacdf1f5cb3755c7857e571c16056e782b207b2a28c71d0e42091431ad6e7050d147ea2886350a3d5bce09186612a415bc60919608addf04341888f88addb14dc2f6529d837e4a72b75c14b25215ba62409472adcf062c16256e58b121712b71c5932af15b860ce8503108621043c087892c7b58f409f56dfa91e1a9cb6ec8870d955b6e278930f0d4a5b6641a8854adaf16242e356d581724c6aad5c5e72b555b4e39786330d114bbe264810d0a024bbc09e56d1802a008c05556cf883a3e32b66d3a905e95b2e087863924355b262ba95ecad8f010408b56c58896111c0978342ad870c341848446ad83070c18686290a7d5afe12c8ff8ac1311ac0d4810d2c115af6235812527f246b42079608ad770aa47b8468f8c3a194a345c68f0e021a2a949c26d25255ac639996b0ad730274ac956b78d4e5ad631986caad671374256532d835e4cb2b58c4cb09fd5abe1549628ab2b565428052d388ce068c26492d2acf31134b3c8446ad5b02040f656ab992a18e45d84caf995e18e45dd56a998e611e465456a7a7164fa69f493d8ad4b12bc0c5844ea5e306a409192f0ad47210404e87892cd94d9e352814d0d964d9c0b356a18c762a025d7cbaf29115a2643d88750c6a5a22b4fc31107515a76086816aa437486c344569b8e5e18d4b4cc5b109ae05ac9b386d0ad2f1de43f1569588ee5a4e39c8506a5a74b4c2805265a4ca1402978d2f10a015a46868835b21795a3e0d98b8ead1b3dc47a0835502d95a2e093842ead0b11cc2fa52d5a5aa14127bbd2650a053dc67bb8f712d0a4152b14cd7f20723d0c12c8ff6ab2b4994aca5575809a5264aba806282db05b4b1456898d921c1c34445f58aea17d2b43cdfb1e2a0d6c778568584b2096c7fd568390063862b40c733098e140ab3fc3e5085d59f6238846f192143de87b9034acf7133c95c567982560fe2b3bc31109a63bda87bd0f7201959d611e9530ace7062c14355c38246570ab38c0630eb31dac3ac566f8456570ab36c1a3264559ae25684a702ae)))) (q (q (ReplayFast.packedGroup 6 0x3ecc2058f8ea8af0434581530b829a12e4acb4a3d85de1fac43d92e112ef25dc51e521b8e3a1c84b8451ada8ae5ca4588846d1675445e2348b0097d72fac243509b88d62c127b3d65f1adf4c2c2fc4bebad4a138a5f4d63f18211ed663087b518c52f9e16596e70482070cad5424185960904b734be5960a319c63181a92cae17d25f1d72928ae2c025bacc431ade51ac608478b8f162dd45828c4518c6304c0d48be496eb2ba40d18739262a2ffa574cc610f6b2d846198c0f0aea0764868478ba1361f6458081a30f1517d639e9314840f081c112821704420a6414585890bea4e6c57487b527362dd45828c6717d6318c39e96f096eb16742e78b7503461ce45f1931516052f8e5ba8739034616742e78be296eb4e6c5ba85892dda5e540f5871d0e2a31845808b6117ce303c39b8661024607645f486f704d62c042c4871d17be0eec1d6810d269a3d9c256974e97d30674316810d24352dd63788b7495d316742e78be915d2426e582965718c52ba63ec8ae897d316742e78be9160a319c6318c238e7a067498a4be98b3a173c57485cf17d206a439c8be3a62a2f8a5f4c5cf2cb52f8eb788be88beb16242ce871d0e2a173c2e3864b0ab217d45f186f705962f7c6114f6195f22c0457881a317c935be2668c429847308c5828c4518c6304c0ce84cd013a595c9324c2395d21f64b2d81a90e725a54422886d0bf62ffe6218c1117cb0274bbc4be38b1216742e78bdf09622f8c5828c6718c61cf40ce96571add2f8e2588ae90fb2596c0d485010e722114436848d0bf65d3461a4ae996062bdc574968516011f6623b847918651e2e58195e715ed17d62c485c72e7e02fc2ac864b0a4e167438a85cf036251cc28b927908a212c437884db011a55e492a972507b609cc191822b2f0a4a840a385f508f61e2c5828beb18aa048c33387d88f171e2c5748afd0cc2049c3ecd09b282d1e2e0ce87d917ca504432f8125086220ac3c547d98246570c3ec878326fd17d62fa8b05188a5bbc61b45f597c62c0c57b85f515d12f8e5ff87370bf621ac43887d71036570c5f1969f17c12ffe62196ef18692d6e3c78162840f3d845ad8bff0342308c10b82250b120a6410387b588a20da48ac8cbe840f173c129859d06925bb4bca82ef0fce49ac3f487b70fda21b497081fb96f63344615873f0bee07643da820703f6026c838c563279d3d867b08b5b17fe0684112859d0b9e0a6417787ed10da515c88b4f658e824f227b0cb5b17fe06846118217044a1674066829905de1fbc42390712f3e0b2c135848d2cd22dec6688c2b0f6a5b3c8dd4c018e761984a874bdf86ce0dac8ac848696eb1bac1db97a306d52d6e5ba8bff0342308c11282170b120a2c5ad845106d245649654b5b8b125bb4bca81eb0e760bd43f387dd0fde211c3f5887b0b821c7438a8b5b06d60da41db83bb075a15b48ac934d0bda12b460086f704d64b145ef810d1d2e3d940f98f46980318b43218689235a56ac330897096b75bb4bca873b05ea1f9c3ee87ef108e1fac43d878116b61bc4600873b2589300633e85890e3a121c8ac836707760eb49a684ad17be0434bcb95b5097e048c6004bdf959a2cd49b18af496b71624b76979503d61cec33e97a30c5a09bc3448661258a2bb65768b5b17be04340ec8f60af47162438e87150dee0edc24397a1a2b20d9abcac5c10b121c7438a82cb2dce070c12082630a7e1bdc2b683b706cd2dd639d81a105ea19f4112873b17fe16742e787ed10da5e541458b74af33027c050812c96eb5e643f78847044a1cec5ff81a11846085c2838b7488571c7439095ab07b618ac19183e308555b9e96796e725552dd63f5887b2dda5e84165826b297e25dc5ba8f112d9f05847d34b758fd21edc3f5887b0e7616242ce808d0776027c06e80df01425db45ba91ad08425b3abb6c7290e4e1c842e694630332112c2b680fb0bda5db4014497792ee2762bd0c67d2f3f123489357978e7658f4bcb5799844a2ffc3f5887b0fde211c3c7867d0342308c10b8589019a41c4bcc82cb03d630a4a5f90d72f3b07cc822579b830a064c07049778e7628e4b648976af33123489b5071871e1bc41db848d2006444c89c8e472eaa41c42a4962e9847089414c8bff0b3a173c0d08c230aca5e32b34c7410a0d15963f6886d0aca445c3a085fb2cd15e360d082ee8acb1fbc3f6884710da159488bd78f19a1308e5ff8217044a16242e3973f0ab20a64611978d17fe08942c485c70ab2167414581a10e760bd43f6886d053208942e791172f2b39e4a2b97290bee15d45885117842e08940d0911705961cec17a87ed10da173cbca9790af2f211c3c7850325be2bd288bc64b042e0894b9f80bf05161cec0d082f50e3a1c5437b84b1044a085cbcc9791222e5e5c76f84171dd95e463f7878f108e1fac43d873b1852140c04e9791183e07645b757998e76068417a87e90f6e1c7438a86f70962089407081832542075cbc8911703fe5e5e04e8c732f2711dc58457918fd21edc3f788470fd621ec39d850303fe02746398bf92d92329abc6c0df0b12085cabc8bff044a171cb9f80bf0ab2192c14c85270b3a5e34165828b03420894bc88c2386ce5d7c1b5442b8cbe10aa5bacb75184607640ff57918e760bd43f6886d0fde1e3c42387eb10f602342e797912f2a515cbc957958e76) (q (ReplayFast.packedGroup 6 0x684b674aed8e3a1c5437a81450c8656aa0fdc29903f51f660ec8f628857052c6b641fb844a085cb76871d0856063410b80bb2e622ba411280dd0442081c2e78aed03f61f646228c41222e2dd23ecd31518ce3184a2b8be883f72bb4215818d030e064c05d80bd017e03743ec871d042e5cc4574820703f62d6638e87152a9907eeb4a86ef03f52bb6215818d030e064c05d80bd017e03743ec871d042e5cc457482252dfe46540578221040e094c38a947308f6145c8c884512ec20fcc576948716b22be46068c3f187a04349114b59adfe0fccb9f92570ffe4bdc015950f013a16b47008ed31d623c847868f051e663a7402681bd0fe60c14074807729892bb622884b10b9e0a2c5768be70e7e0bc43f787e70fba06843c78bfb02964b7c5ac810d16392d6616e84ef26c60604565812316b12fee60e971915e52bb6576873f05e21fb4436970895db068417787ef0f1e2bb439d809d2d7235b40a68c2497cf2c845fd8cac95db02749e34ae985960b0a3ecc217044a5cfc11085cf2b7a2ba457687d917ce1234bab4aed891a46b418c8e5f17fd2ba6ade8217044a5cfcb7f91950442081c38e87150e4251cc28b91910632114424484b11c9e113cbb9953115d2495c6164ae9ab7a5cfc18c8e4f03420a2cacb92b10fce305c3ee809d182a2d949b18c70885710ac5748aed04da39e2654d6a5195139e61658225042e0884103871d0e2a173c37984b103f639e47b0911721353d86b678b752bcd1ed639e87b496eb3d84b678b750e721ed4b1f4e79ad9e303c6208b61160231840a5809d0b5a0764a08920d03fd07ee38a871d040e1bcc25882252f1a1fbc3f6878f10da07ec9928e79195202749254e799cf25c6cb5241fb842e08941a484b12f1a1fb443687ef034207ecb2d96f12e37173cb84c5ad2f1d5bc695c8b1f021a5e5ab54c7e10f7e4f4aa2fc1a725612bb638e8715040e1bd437c8ae9044a0884271945f15da5aa4b19d633222f11c488b56a9ad9e173cb548c632bcf319caf385f4ad532dd4b548c4115f258fe606810d2c7d5b3e0d19740ad5316b48964b7598c25d24b8b8b7495db2bb41039694ad4b11c458f569f9dd207e48035695a25a5a1677081f9200159a678890cd03e640c20fdc2530b9e5e343f387e90fda4ae493587b710da32a466885ad03f5517e0ae82632a612bb638e8715040e1bd437c8ae909c612c4316842b042e023406f96e3296e5c94a99836b034211442438aed2f1a1fbc95c878f24952bb6228873b0e521c9c95c8d6d1802051ca2f8aec8d171cec34582f4acb71cec95c8ca72e362ce2574c42b044a085c1038715036251cc23d80e10a2e5cac26d8c291eca2ba2a87cc431896316c961945706de3e82a43cc5d2bce31541f291b695d32ba437794872e7e5d841908366a90f178c92a83db06c61574ad5825f24353d96394872717cb03dc1fa4ae998525cac38e87150dea051432194b72b565d841b3442b95d232048d6842a8fb31f645f2442b95d2320411282210b9e10ac5f38bffa90e5e347b28bfea62b02742d68f1697ff596c6464be797ca30cc6168af7186a1ce40d487b58b5a4c52215c2070e3a1c54aa68ae91902089410b842b2e7e123418c974c8f1707649e9442b89622ba46408225042e0884103842b17fe173c3da82cb2df61e2a3dac5e3028a2f9c3da4bff990212323dad6fb0b9e1ed45f245658aca598a3dac0e10f6a066c39c8bff0a0615962ba95448857081c10b822515d2320424681a10962173c21583190636051400782cb2e624ae4bc6950f0ac9595e2ba85fcaa1f3c44145979103ee25de0fc8fe888572ba464084e3040e089424684b10e3a397c1e9934d095e10ac3779754885706842f385e30e3a1c542e786f50aba0b2c14596c125725e343f587ef105621ec4bb853f07da15941e9842b2f2e043459745658aca32a42d68cd0990306c40704c19aea611c422c8c80970b1c842b696c52e8d2ba611282170442081c5c28ae91831521e0d781a716213066a4391ad091a5cfc91096e3011a5cacade8e4f183230b461a85ad237d3066ade8e4f0e3a1c5460c826d0df1306625886ef09c654cc60c5487ae7e4884b71808d0e3a1c542e786f50de65cac16584b12b7a393c60c8be50f6a302c3ec81a324c93066bc687ef0f1e4c94ac98c1895d32e14574864b0c8656ac614c013004202aa574c2172dc6037c1128221040e1c7438a85cf0dea1bcc165848d290e46b4614878b97ca1e2c57481a317fe543c2d68c2c985346b424685e70e520684bc687eb0fde21ec423878f09625cac04692b91852492cb2b834507b6572c72f965b98e65c845885657a45604c424f84faa90f081ca4347d98fb2595c57b4be5abce2f92b2bc7d908e62c02af3cc450b5a319aa87cae917fe15d48de54878e2a1c746dac4e30de530a695c8c2924952e1610b96e301be02341128221040e1c5439094730a2e122422884b109b65cac5c286ef0c96190ca438db52a1e56f4727844f0242062c95095e715ee04349b8550f8bc62f9ca874b85ae561c5428b84db28e61c7437a82cb2a1e5cfc91095bd1c9e2e126dac7290e4e36d25c2d7252cae30b461a85ad1709595e258808d2bcf068460b559799222fec5894c1785de1fbc3c793c70e7635b4ac9814d182d543e39485e30bce4954b2883db0156588400896a8a8d7) (ReplayFast.packedGroup 6 0x1caab67c3c507825a962ac831ea3b7101420e91daad2347e494f8212acbf06ac7f455e98aea57a4af3565b80aa0d02b2bc5d72bcd58fe0d582f4a6f706ac39f937b05e9579e39b9656abb321ec3ba559783561a2aacad177081245aaa82c5572a0a1712aa6c30b060e14dc29485c5077d552630e83f29e533ca48bf550f8a665c0aa78d35701b553462ea9372a90f02dca4554638a4614b42e25457833e025467854458b1617122b2c7370ac94f2639d81af05ee11cc9e4416f83b21cfc2eb816f041205cc0bc944482df1ef493587df0fce0a9c0b792b0a80f4f4c9eb88230f814f563a68810a78f1cf4aa453958e7a1ccc63448998966226271cc5551c712ba635a8ae8a7131cdcb8b51918d6646429b2c5d927114c8601887f2a3571d34b744ded82564f523e5c1bf0f95286650c8cac944745c479283952355286665384771641243e6f68ca2920f241c511890e920f4c84483846514314c8623b845d12014c5605c809d287d431661e90c51e2e07cc81b4fe187664c82764cec903f207dc7f04ec99d9207d47534c1da0a630747994ec79c023a940fa8ec69c0307e4700530dae4e48aa1a5c34b22920d448b0434b86ae0d2c8c452e9a2ba0e7c7885113a2263f1c801524b9e22467c1ca915ca477225483e841907fe3eda911d0071dd207cc85a521ba53e0f02906c14323074c4c177511787223c1a86fc1f3215d3f1e2aa803f29e13d162078ef29e53476c2068fc693b33ca44ec8f4e9e53102c2118f4492ef25dc79450d986360c6400885271b024a9c869d1b523060d5473250c5987a434a861c1b124f1426e0868fa186de0f947d04db98e7a36e4b2f4bfd824604945fe505f8e7a4c342fd504788d24b8261ecc3d03ea4d9261ecc3d1d5540b62a48355009a2e1270bc10d2c7938060fb8fde978f385c5e3497792ee380270bc1f703f2385a794d0d91e5207cc8244fe99fd24ac27fed73f2dad3fb6323848c9fd34c5cbc74fd180ee53427b0c403082a4762790c41b082610047d94f0d9dca400c0f990b09e074ba4a2d4e75883a101473a4ed380965762767c5592dad3a7602992a29cf3154482a4e3d87721bca71dc71d0e2a0c843794e398a9a151c8294e158a92153c2aa917c9c1b40dc1c990269beb37d47048e0d081638526facdf50846103473a4df59cb6103c72949d9881a410a47bd00f1e7e103c80c4207840e276423588f698fb068caca4b5998fa116458847598c96190c9644727a73a393a2f1cc7118ee30b4b8f8b0884835e4c63b420793b24b844d341fbad2238da0a2ce4522560d6c88740ad840e2d640fd82070e4e178c10b8225028a02b418a80cd04821d625e3cdf503ea37ca120d7890692094c1b4856d04822f1c6ffc1f9187b07dc7f24bc79d5607d46fa8c3f03ea3ad23acc1fb040e1c9c2f18217044a051405683ab062a0334bc4834906d215b41208c250eb22f1c61e90530a8a415c3779008987b152460ec1f321bd2f1e75885491e651d661298bc7183a07cc3ac826b201130767f6836520c11d6601681bd00da07cc7ec902d1e9a4024025830304be018c3ac8ffc978f3ac4760836580962e12120c1c10b2607ac120853e815b0d9405683c292ef07d4767414583f60a649cd91ad044a085c2f1820703f61c9c12980cd2dda2f1c4bb8c1d187a5cc42c981eb001e0b2c0a2831e987b37fc61e8e019d5a07dc7f44c3d987e30f26ffcdfd03ee38e261fc04b17d130f682f81f31d7d30768f0909f209239ec576c04b0a922e124bbd7571e2215b48df81f712ee07042c981eb0bda0b2c5764bc787862f1cb344bdf8a9e150c82340ad8ada2f7c05645e383f6028404f82070e4e4e6c0668221042e089406e80df2dda178a5f4c54f170b00c491d81c6947b0f4c05647fd83865dd22f1d6e3071e094c14c828b16b213741dc8be906d646b43fe85e32dfe2e122f1cb5907720dac8d684dd011a178c51e8aec8bc746b412f8a3d0bc51ff68df9757183a1ff48ae4c1d9c7207d47114b85ab7a2e1400c83f8947b2dd451e97428bc7178cbb695ab1eca486a393c2990e4d18f6305863c981b18a4bb94bdf87a60f0a5b0c03b1c111dae2a781c68e4f07ec103939b091a1c9cbcd8217044a5bb424384250692094c066872117be0c5c1b1844f16c202ec05f97312ece51ec07991ef0ed52d8610b8225040e07ec066950904a62d648f784dd07560f6cb7f83f9003e5cc43b5cc0d16c21dac6fd8e2103e638da3b5d575183a30f47e8804b0ed530f60f990c2983b3b2c0fa8ea896c330745b08e3b1c4e07cc6ff4c1da04243140f98f0296c301345b04c0d981a3074aba8c259c5238f40f98e00983b431c81181f31e0930368538e852336014c5b04bdf97be16441e14727842e08940fd820727361234b7684870442027c06e80df0142303424397670b9a023439394628ed7018c3b587a10fe6406a5b0c0630ed21dac3ab87a1065a146c0e390348eb3039c3ac47278e521c9c24397670b9a06640a38b75091a1144191856d06c602b41df84b1183a173c0b495950f0e3124b828b60983b2dd4a03978c983342bc0fa9000982f392c8a19009223200cc9ca8d8a981b07ec9cd80dd042e08942f1832f07b60ebc5ef47fd8a9a00cc41e97390ffa013402587a9038e3f425ffc04d009642125fdcb0908e231da5f4c64b0ab92f9eba88c1896eb))) (q (ReplayFast.packedGroup 6 0x11e42398ae0b1072eac23b8ad6b1031b6c6d3587f8296133404e927ca5ff45748e084231f4d4b560d184b925a943d626781a325fd3dbe7b790f4b0fb06c49ea45898b12162c395587b866a4c3633c930cb0f3187432a58779f7e3d1c12b8f74b0eb04340898ae2b0e7443c1cf8ee0a9b71494a6d5871b06a61be07e922ab0db137408f503ba02240ec2068f469c7318741fc4e159c2a38e480b8543202961ae31f86450a7d2ee65dc8f85b0d63de420b8f84b0d7106420d911ab0d30bac0608087033134be3a48d2eb0cf3e542098f8e9f93619c7de84171f91619e20c842323c53c6ec0a8f1b08163caac32c1ed03d2165c16058638ade19b41a3581fb03e3c52c30c66d0895497e1da925eb0bf02fc05d838887e30c2419a812b07e16176306823a87e3112c1f8853eb0b700e4c2cc5470ac654bac2bc74709be1442c2ac5df2ec1360618d8d810631614e05f97e2a84702dc22d931b28465c82c28c1a309721412c27c5ad099a417ac26c12316fd5a4e3a6847d28e520b60d69692885f197c23281250baa02dc1e7882d085d2f661ad8bd91b1543d687a90188947128c0af584ba44e15eac24c0890b3207b2c23d79f07f161162ad86549a8f351c3d358438c3a610624d83f89edb095c12d8f6ca1db3e1412a90ecb07f025406b54f183560254a7840d5a6720352c1ec19f012e4f0a678c4c319e153660f480c329b108e629285350ca907363e281bb0c1a039c4268755039a08e29d1c7ef1046175405b93a3016e1fbc3f6877910da035ca30808d0b3a0f129edc4f927b560ee3138250b073134cb755837813a35b20b9c36f0d5a054c9c5982d106e05cc41083ceb06b04c433c8286b06711141a35651836201fc1ee87150e52179cb28947281b7018cabe943081ab03540b980daae0b1cdc3f587ed10f621b4b82868cb0630b840918796b05f1cd40a684c31ad960b6282940b093160ae240927a9adf35bc940572f83d20204b9758298e7a5514b9058278e7a4f8cb90539f833e4e7ac12c49d07e56086c108f18995f5a8465749ab935a26ac01448fd91fa23ec01458238cf21222980d301204d60868b283a12399607e8b083a1239160762c6838ab03714e429585cab0330f04b7883c8a1eb3dbc87a82551f2939e62a38e78b02f0e8481b581587fe105c791519fa37e467c1cd8f10a183430464e84591645430622b84711635170e29b85290b853bee0e082129d933b24860901703e63beac09c1a703562992036c1bd00da1d5274ec1bb1d3960461388118b01f1bac3768ee6ae831cd42d5974126e55a2639a82f30fd65a243f445f78d921c242fb524dae4249349585353897e4d4a9b6c4bf287a4db4441580d816a4faac05c2c925551c0638086ff07ca10bc24b8829906a20a2b80d701027d602617585e90e5549f60d1927cb00f16fc30258058e8e136c288415b89b6047a0abc15b02ad5ff6bfe8604b0071bb42e55801ad9a1b22bffc6b72f9e12b29fad3f50d955ff63a587450c995f9e2468487065e5f9abfdcc0d24555fe60d88512afef0d8cbf857e7afce0f7abfac15d0d7e0b02bf9c1890a2d5fc62ad83188677179c19d83deaf9f0c2c2ab97ce82af055c01457ef870213742dc83beadeb4f5433696f4afdb0cc42f383deafd7025c6b657e987b20f6c39097e78326113abf2c6b3095d4e060ae9380a3231ea43b546bb8e8e136cbb791908d6f1adc35d853eafc7177c3d857e1817e0f7abefc045063d5f763198c86afb711ec63857d98026009408b57d78866126cae4853507e55f5607984dd07e95f4e3a68510afa3162c2c684a6af9f163429f57cd80720dd44078312af97180439557c98e8e51cabe3c7470a215f163a58604af871d2cbe0c66d0d3d5efe00c8116af7b011440a57bb80fe029abdcc25b26415ede23d927a86eb13cc2778374af6b0064953407980f201fc3d8437389e613bc2c18372864f13cc278832686eb01bc1ba57b3877602a295dc307062a4aeabd8c74f0a215ebe3a79274af5b013419457ab805a018a9e3c5d509924f1abd4d663177e10c2960c5df25821ee2a6cd6fb29b21ec2bd3c63f0c8a56aabd2c2e90cde1caab24c4792bd93dce0448f729fe7004c01080a69edf3fcc12d82571edd42fe1ad9648a17742ec85f83551c6950b6158942c9fe73cfc12c8ff2af47189c12556abad565a8631996a0af3f1894310872aaf2f19c43958625089d403e203900eaf2b102c81e5793883a108c7a457918ac658aabc7c39f1b153bbe1168eeeaf0b06740cf8a5caefb186c30c872aaef306acbbac73b2efa0bd2bb9c19f012a05a2bb6c6b5058950060cf9400a60f02e498357558e161a32ba9c10d08b204fc91a842eaea31e243f482eeae931cfcafdc1af2bf55d0e33586690a7d513e17a817b0fd61e04a174b9f83562e7ca2757418e121b22b9cc58f2b414d5e0d5935701b151a6092865f0e760bd43f58781105621ecada9469081e1a22b32c12508ca5992b94c47b065e0da2b48c229019217acb48542f834a50ba989d31325615c9e35986af0e3611fcace86452cf20cd493057218e7a51bab8dc7430de55c5e197944aae131cdca378843108a21ec43686852e0b1c2c2fe40698c7e5672033c66d08990006034800100cd5c0e3a684810a215b1629185272d8a59e41fc801906855bc62c6838caddb0cfcba396e98ade) (q (ReplayFast.packedGroup 6 0x249c4d880b9135226ec27682e3135a1d927ccc787138e26fc0a689b6937f1374a5d483986120c2cbad4835935226ec2768787138e159449382e3136202e441a89b7297639942588147034620e4280883f0eca25a44d989ad824a23d241cc787138e39940c589a913760c24186845108a64a5241ac9a9136226ec2b28927096a0dbc9ec881f103a20d441f88390dfe61424d4c8bd0f0e271c013801506120c2c186939b0e8e632c4d689b7137e26a4a39847b2eb623d408b89b3213626c24dfc787138e632c4db88bd273626b4184830b06925d6c4d8836f276122f62b282290f0e271c013801d00460c1c00a830b117a26ac2df83c3002a008c05148218b7e208245ec8bd137d3996185830d2fc922f673288bd13752616228923a917b22f40d68565124e0c2c1868099277e625c3b881d9103a26149ec98a89ccb0e3c3c389c731a239944d849c3835a035a4dfd8d1136121560d694350a0920de2eb905e90430c1c18583be8f0f3e642b2892705c6499c3c389c3284a1cbc4df88371376208496988550fbe51b2969c4ef09e626dc9ff89b0904320840ce88f490433e64186830b130a4e044db814d0f0e270c39794250aca249c17189bf09de1c3c410879712d25b6c4d9496986120c346708969024623d27ccc30b061a1a9cc554837937e1e1c4e1872f284a159449382e306160c3427681a3099e20dc281883f108e214ca4798aa937f159449383090616173c2ec83d9136120de23b88f4904315944938309061602d405c98cf11791e1e3c389bb099e068c399830b061a20849c08985029620dc4d984530a0621043c498ac906f0c341859381130a052c33696c311ea11fc08692d3135120863c389bb099e068c3618027060e0054184830d136e139441089b319c219b44b496c311ea045c091845108fe04347cd8f8f13520d3c9774821899e068c3998453261e502c2814787a4ce1594493830906161e1c4df98b313664d7c4db8f99261e22f441b91ab104226a4bad96d513614d7e3a684d92edd3e660a6819f315e4c3a3c3d2670aca249c171830706120c2c18698d1136223d427980b9033a3e6445e9393096213649f989b707860534046810d02ca1e1c4198765261e048ca114f9991ea63444d88027002a0c241869485290646ac26c847d1352045c4db89b3021a0c947cc5267935a4fa49af88bd24ce5bbc4e152678d8663542e198d11362499c186830b270226142b289270bb213cc4d684d7284a5b7ab77c027060e00548d589a911ea045cb77535f861a0c2c36198d50b8663444d89267270226142b28927017226b426b819f012e4d7a9f4c6c331aa170c184830b313226ec0d18733135a135c2b2892706160c344d88505107e210440e878910ea4f649eb89b727022614991839b2911499e4db89ad09ae1594493836f27d2499ac6ac9ad060e0c2cc69d6d124ad6346184830b3131633ebad89b0b19b16742df89bf0baa417a9d8c9ad060e0c2c9d889a8b197136ca5d4565842e1592c64cf6d21d9631e2c18e9cb18b06b482f49058b8e495a478c905270223c24c4c30b061a26249c089d6b1871e34acd58c1833e282c4cd890b09e602dc16f814b317e50463ca9410b17f0c241868123024a62f64bc8ce1143962ee4fa9831317333844b648cd8b56522245bc8b719c22332c5bd611114d5516aa284feb16b62d4520873d148d62d639b87391475159610a856492ab25244aa88ef016e60c2a5dc30b061a52eac58c5d50be962be41d8791315b17fc47a535fa6be025c99157838cda5b0aa12c309061a198432f942392d233844d94565843215929f9c4df138e13644db86a5029a12c40138307002a16741de80952ee61e1c3c788331122125c3678117081e102c748539380460c1c00a830b01460f0294ac449136539964d688bd0046005418586bb014a26dc04b97828acb39944d6856513520c4494a45658aca39944d698a7136226fc2ea88bd272662bca11887127e5508e05b8779012e035a9c9c73713864d0e2409788a52b26b44df85290a6e0c1c2e385ad22c5159673289ad117a629c4d889bf060e26ec39e85650b5a4d0a2b2c8bd035a17544d49295138611cc2b25295917a26a4a1189b30e7a1754183866d2d8623d4228805f272650941ca8e509ccb22f4732830706120d9c4d4805f11e939964df92950e7a1cc44dd8e65138d624e2409856a52b629c4d889bf0baa22f405b92953162271a94ac8bd137e629c4d885d5016e0c1c1859295137662bc26f80d90ef221c4c4985faa52b4a544db80b73159399626f8e64b16719b423e96c2b16362bc06c877910e2569ac57c1a511e93996183830d1ca239942028e68b15b06b406c8777108a12cc940529586160c3435984a70962137426d89ad1376025c94a58a78bd6629ac55c9850d4a62a69c089b6b14f0c2418580c907c162962078f8eb14747542068fc0b1430c241838e4eb13f0c2418585df07c162768e791710816477ac4dc1d9312d382620484051c115dbebb79418b133177c1ec5897a8e24e349e95895842a07b2c49c59d077d624610c81ecb11f557492980f9023d5b76352930f0e5e18cc41996dcb11b18941f956f788e25bdac45c47f2f8510b60928781105656d4204842cb113155c2e358878ca658a27c1cf832012096c8a344a58e561294c2358858dca1b643955883b106) (ReplayFast.packedGroup 6 0x2684519814d1286170c520882113fe1314c5a8bd5112d2686185830d270226844a185c31482068c41089ff098a24049324943904202744ff48e191c2170c520882113fe131448081ad0a0221143bb8099277e250cc53947114212446185830d09d6129a410c5c314820c1c1858821148e62d44f58a330966293c422886d175e250c4d888e12b522444a4849b1975e250c527884510da20fc93589eb1466208452389b10b8662d45208901107228442fd93d303ee4cca5d7c821148e293c42587f1267e1592527c5c3148227ac51984b3104262d448084fe93d7170c52089bf149e0c34185938113422084c5a8901060e27aa410c5c314822404183830b061a20849c089bf1342293c39989eb8346052c5d78f77122316744f548218b8629044808307061628cc25989111042293c39986a5077e16749ec8891108e4b129ecc5c314821ccc36648219042244651989110b8629040d184b3120214040a685c31482068c25988410f122f542df8307061605944f5c08d0785244627285c38a7614a42e189eb13fe4e4c26f864d12214e4ea4293929223009c18380151222475e08b810d144a3e867c4840b1f5d2f560868910944b0c347d249eb8b86475ca4193d9062227ac23d8a25122263445088027002a0c2c1868117021a2f54c658fa114652f562e193d9062227ac488819d23ae52141c7830b061a293c27493811342052c5ea53d9a7b228ccc65940a97ab170cc688a11043e250c05c82e3290613cc23d8911144a2f542ff53d98b866344508830706160dbc8a951d7871e008c00a830b061a4f648eb919d072a029478753d991c20e3c0118307002a029404b8ef0a3af14ec0138529002a0c44205840d13d65e2423d8a2507ca28ccc65864d1ed7045c7d745c38a76008c183801506160c347b591d713fe170c47080a5012e495c7878ef129c247a62058f188b87170c52798cb14661d1c8eb89ff060e0c24185830d2eb651cc508836f22a6467418883e513d611ec51245c3a3ae27fc523853b0a520c1c18686c30b5219342e191cd22c6102c8db51d79ed6137c52784d91466504452385290a6e0c1c18585c50b560f0c0468cf1033a24427b5c30706163dac1e0954d22f3008c00a939b01453dae011801513fe3dac3a398cb268e28cc05288e10976025c7894f6b8a7614a432689ff148e0c1c1868a4f0b8613442d491d722f2102c8f44f5f86120c3432f93d89e773cec7af82571ed553060d69826a91f25ac2ba897ca86b0be4b4a5425920259eaa11c309061a197c33098bca8231cc43978a4681a71dc40694a1789e213bc50b49c785ba0b8c4e348f186160c34478540b871e14a429b83070616172cc69496f86120c344b78ce1140522de184830d116d4fce33095c330ba1a2245ec309061a049409188bca7d3088c2e253d98cc222f2490c309061a24846708934a7631764a90535f92022302987d77710814bbe2019168a5a70ff47c5523b8baa175c50598a71279240691d8900936702dc05a89b2a47748ec22c845511f148ee2289788920348ec4805295843e2362480c4510a7614a429b8531120211bcbc489d2a4ef1e243f482f6a4cf5304b1f523ba4761144bc18309061a1124b618911030a1c4c2358811148148ee234923b08e2242a91dc4512d861c4c184830d22e759142245155834205340b3514d8d4a1cd436551038b8a0f0a878c0951ad9426e0c8872aa07707e48014ef59e363bd27dfc2711f7d013e038804e9e13002c40b837a9447288c784915507323bd2784c391073e3c224e3c5651255230618383091cbe23024c4c7792ba52306460828b2f1225ac460898905320a544f5850311f219840d3873b02460bd43f5878110f656d4211868893130c1c72a8309229a2304129978905320a5480889eb0a0623e48b98031034e1fcc3cf875728d25262460d789060e254c460901113120c241868ce113a60a4c14789eb0a0623e439d81a72e29262618389530a76009c12690f104aa3efc7c648c1860e0c344608fbf20752306bc489890432088c112892b1182426c4e385d931a2274284dc2230a06089446081ab05dd271e05a85030fde1f9c3bc926b041207ccae94989af1227944c498a70aca085c4e888c1290e17540fc937293135e244f28309061a262467089d312a6271c46082210a0623e439f8fa3834e04947bac10f2a75271ebc4892b13ca033411488f9034a609c93d89dc931314ec0138015049a262408d830d220610347ba49898a76009c126896b12a614a4185830d04aa08b44c48fbf30ee3e8c7be8fb10922271c7dc4fbf804e005408e4f9987ca26224e3c6ef0ca926ee2a6960e936f175c2ea89b3925e629c4f949b18bae175450898a7128526b693b8064935315acbc04969860e0c3483e9175124f3efc20691d291eb1c6c37a48bd93023384514483586120c1c1b347b58446140a3c3c5d70f691c0625a96a68a0726a44dd84ed117a1e1c4e38565124e0b8c013801d00460c1c00a830b107226c441a80b913563e6438081a3319a140c1e189b3011a25a4a0888f48a071c044d6883f0a051c063c389c7003a00540138023117a20e441a89ab137e26dc4d484b31375140e4d489bb11ea117c092801d002a009c01188bd107220d44d58f990f0e271c4df89b70e02140a4d6c01d002a009c01188bd107220d44d58f990aca))))) (q (q (q (ReplayFast.packedGroup 6 0x23661ca9164917b0c1c1868920916f0e3cb6848ab8e8e145a449c30706160c348d49169072a3c7241dd115081644c21f0c71b0ded0b7e0a684c1306d089e2658393261e5ac210fc487118105ce16f87371155054e0a985c302960f840b98a4325ae245a0b9c5c305be054c11383e10296240410f81730e0a1cdc39d8a4b0aca63444a38a150172245c45e819d021a1e4a10fc30b061a1a843568a3709b2129a0b9c5c305be054c11383e110763d7c184830b061a087c50a98a731a24ffc4a38a4b2fd2285c51b85d702e628a210fc5c302a6089c1f0883b1ebe052c4498a4b2726136451b88b7128e159410f90f111d122de279814b05be0c2418685d901721c3c429880b110628a46708981122e0674c18489389e6170c16f815307c23d7c48085d50e1e1e1448b88bd2e1920ee185830d096212fc2648a371486506425381830e22145a3c8c4f327610f862e182270a7614a40a9864d053e009c1838015061a18cc08b913505aa14a40118537060e005418583e0896b028c88143e18446171411080a30785089e0a983e10d4e089c50043e182a60f8426984d514010f860a985c3044e280439786330d96221c44987dd0fe257442b2946d125d089ea058153844e054ca5d84b11cca051c4df98cb1202089411098b50a0635b495c809d13f1089e0118153137e0054732814731960b7c2e18901004e007411389f9118a1ce40d192c51366212c47e84ed06120c3496898ba844f054ca5d84b11cca0634c65829f0b86089c39c98b5313e12d2113c3e1044e0a5428143e1804e0c340a98015022e52ec2588e65031a051c4df98cb053e170c480853b0a520c24185865312d22fac24383e119c212d4276873903464b14420884b0f1260e44aa88b2896b236404b98c0844f054ca5d84b11cca051cc65890121e261fc46c4173adb2220a0a9c4b502e61d1c184830b1072054c42485170a06061c1ed82271092130449c45318e76385a113c5c30e762404013801d00460054b8c88fc82a705cc41c84b502a61ab42e184b1116e089c4fe98d113e614c449781d92d520a9a298c8390aca087c39d90f11189089e25884b5044e629c49a8564844f22dc2588023053e009c0b9815f096a14c449f98d112624e2c41d8791044e5ae4281422790720c1c185927b2da2089c92b4531916e12c4011829f004e05cc0af84b50b8614c448198d11273140c49ac1a10b861cec0a982f50fde1e3c40581672716043447f49038a061cec0a983090616240cbad96a7141d240e28197eb11b914c641c85290a6e0c1c185927b2da2495c2e3822783660b9427a853b003a008c29898d1044e1804065988503320a1421e867a916f17bc0b98839096a170c2948537060e0c2c45b85652da2241448149219de247a478749038e6e12c441c81530d5a13bc16f8027003a008c00a830906160c344db892f1206202c44189f519c25fa447e896d13e60674b7949038e6e0c2418689b710a6197c33098b913e922de25881731072009c00e8023002a22dc99f87ef0f1e4b7c08688fc916f068425885c3116e0234ac987890fd2543245bc4b1096a1ab429d830706160c3492b86f129c24cfc3f7878f10164b7c9a98101081e44d2455c5d52df912d60b98023060e0054185883913ee12d40559256896b12d40b988390a5214dc2e34839860e0c2c26f9179078112d60b985c3060e0c2c0a584b513ee5b44269809d24ae603c78c863912b620e416686f10a06521439d90f111a120e6183830d1dbe102c77144b5860e0c2c2df84df077d05ce2e184b502e628b439c8901060e0c2c41c89f70b7e0f0c1df808d0962052c93e48398e722404262883911a206b444c85071272212c2b287f12c7d20e611393250a0505ce0b984b510721ed244cc1ad105a0264a064839896622aa0b9c839096a27e444c85c30e7612ecc688a0b271605cc41d85d90fe224f4b1f9294913327e425d8565127a6344b538a0a907312d42e185bf02a60c1c18583bf078612c4046978b06160c1c2df83c3004600542818227014512d62e1830906160c34c5a84b5147628c444c84b3144220e44558565127e1764bf48a0e9157240495c483986120c3444c8a2119c225f433088b6896b62d448084b5145a22ac50298a7107224e4a6088d0915722ac93585d512062404afd49038aca24e405c933a9157240441f92c4896b62d416f85c306120c3427786ad096a508c91d8853101622ac4bc8ce1143a23861f29352915713bcc5a923b0b86508c428877d1202242c091970c90430f94b4544b5b16a240425a8821107222ac2ea85d7126212cc95c8564916f0b7c4808902915762d435684ef05be170c4808309061a226425984ff107e214433088ab0aea20d4a478ce113a522ae480954490431ab427782df0b86226445b86611042214441f98b6904317542eb88c9314e22aa25ac1530d5a0b7c0d695990b862404b90883f09de12d4410866110a217542eb8a03314e24d2410c901035a4934a608565124112d64809721109620fc0d68309061a12d447088510cb2113c0908797016a02dc41048e18baa175c410c96f314e248225ac9012e4220fc0d6866110a217542eb84b5249a159225ac30906160c34bf4893082e7208425a817290430b7c2e194232efd170e470882113fe170c5208309061626842718a331286573ca3a8a109287) (q (ReplayFast.packedGroup 6 0x1cd4c1789370612248c21588f1099e24ea485c90503ea44b2482c1c1215d240e35393ac91ff070c3ead141200a095c87347cd8d661bda367c4c32299064614d8903032223fc48c4191851e247c475829b12821b3c0c88923045a570c3ea87cd021656ba481c28f123e064449181c303820a5448c822d1fe242ac0f98ed7044224060108013014523fe4a0828f123e23ac166970f1289233639885ab0d911b3e367829512311b3e47580250026094c08581150d9e0be479e46cf83860be47b6463b8e6223320c8c1c30382064416382bd057e23ac0c5871b050e247c47c8945052e5c3c4a041918386070429e852b123218ec96782bd030606340c886cf11fe19540e190ed201523fe17280130f911b3e48c81c3004a004c475811502163db479e463b92320c2449b814d004a004c164894509861a9447581152856042c3c78891128a246429e81c30a56070432a863b1e763d3c0fa86ce8613057418448fd928a134c264892d273624ea47cc1c303820b2c96748ef924623e44a295d10fce1f7447748f9a7364c9449d48ef83421a9c47793b691e3068417a87e70fba052c9cd89450d4e4edc4768d6d11df07dc9d648eda73613544a245e58bca084a474c73b26ad23762339748904f06a423585068da31b4437f86ce864b0c9440e882707a21c2cb0348d98cc2048c3c087d710f604fcae186890202519a468c5eb2329232616082bd118b165cabc47f9802a1d2c971469788f25b22348c6910d2e1caa28ec51d0ff1230664784c3190522f62b185490af522de39087150d3d22ce3358570912b41f444a8985124d229e5d59325172120d639a954305e10d2e1a58e5e8ad715ac74e45c3882e10048b44565882610441fe916e8a7712fc26a84c9199114de770912902c23dea281c1a3061b06840cf8a908613070c0e086bf05890c1e0d0819f1175041e26786cc804f12bc25486b309d5008e39f9326803b069c98995b4802b4d7c0118015020e0074480829b05260a6428188b311de252439f81a5249a2e7c4af848112a5008e00a8107003a24040118537060e0c241108503042e07b41498299004e23bc48e89490fd6069c2eb81230f02050c186836712a50c360838307061243dc2e181f51fd1009e99f8106802b0054013890b12024b8428181070aca23b4a608221114d009e00a853b020e240439f92e1034e62fc7ba4015803a4d0c9af8015004e094c08d98a111f2043c00e8307061a3e9434d8fa08f6b0f947d247939c12383a29dc50305360072083d8a1106a23e441a89e5117a24ac08380af0172627c4e84107906a041c4ee84ed1182254c45b896b024606a429d89ef138e24040858793028e053473289d68a7720d408389dd13ca50943da4107917a008c29b81ed004e20d400a892b1182254c45b896b0a76093400e98b313a623e408d810f144a0f9408389d7053e08b40ec98cb05ae42aa45ec8351179230614c801c917b08644f248b785260072410c6671041224e26496ea90731bac2e54795978e30923bfc71d0ded170e1838309217e42ea294c2dd029a3432185c0b50f2a5dca00ec8350039089e31c977882a700cc4d640a5859208a200ec01d12021234460401d844e0294013801d004600540a9883911f9054e184830d0616089c3a381530a5211ec8b9415386120c341858ce1044e0294480939b02a625b4091819d021a12fc0a6813f0efe1e240b3452986120c341858ce1044e0294480852909be054c4b688c5033a13bc170812313660434b804529844e02942948839139914a600a8529014a009c18385c32726231402f81171c12043470745c3802a14a411398cb0b86009c08b810d112628c446e84bf00be383a449c307061215d473f84051f2114a611388390a510c2e1138839061614a60528027003a008c00a88fd022e0434512430b814a47d40a94227844e14ec294864d004e0c1c00a91d7122d089e2e1853b0a521934319822682a702940a9830b061a26349c089f6844f009c1838015061a089a083cf9913a50296052830706160c348a9919d020e10348d38f9f1f7e448a083c30706160c348a9840b233902960a985c30a76009c2948307002a0c2c1868107014a4e04c65864d134a18cc113d165237210347b540a5820e23a4c68838f0b8614ec29482270c9a224c31988b7004600542749485014922de18388d91179224e51b836f1429089e0a988e9020e63444498227116e14ec46494e1013a22f2464c3070616495a449c99706de2642113c8e9290a134c1c7802700460c1c00a830b014a224c8ab822705961bb408e88f108166292113c4d300460e3c00a88e9290a02944498901060e0c2c51198d1044e0dbc1f288c91406025c23d967713a1089e46880971dcd041e269815306160c3408393811336089c0d18e65028e170c39c890109fe21043c4809d02d1089e2e18153061a0c2c083938113361ce4480838f0a7614a4183864d122226943508633044e4592478d17b072a3cc210fc6610d11041e474815331a2041c47f836f11e1041e2e188e931a2240c083821f06de58e44b7421f92020c24186897519c2087a481ca2d06de282a083c5c30cc223a42f7815312020c1c184830d0e7213fcb0e92f11086041c3eb887b11824fccaf68689091a1f1c2a2840f08460d2442c94f5229523a645b838f0a5214dc183830b1209) (ReplayFast.packedGroup 6 0x4c05f985324023f84475420582e2041c0c8852b0a72070485993d3131e081485b81ff0b8a606c9948922840b041c08a80210382004c2d58ec7133a028c7f0985282e3041c08a892b032207040b889b5132a1cd40ec91ff085607e47ef4171820e045449581910d4a05340b8898303b251b43f187e10fba1e3c40587bf110e5dcc24c863b11760db44de985304074f4c4d74171829a04540e08735034235b470093aa820f041c0e181c1057e1c44184811502e212c49a381c9899e080a0b8c1c303820af40e4808d02e2045439a81471ad907260e4810782e2045439a81c303820af40c182bf0e221a8418480210026028cae88ec70fd221d436684b10a2e1b340838203898628aa0b8c1c303820af40a3892f06120454495819105c6008400989b512ce13bc26181711176028c183809506163ae413b8ed682e324ac0e181c1022a0c244da84c309de24bc4b382bf0d4207240b8892d022a24ac0e08203216e16ac11289bc840724ac0c8811505c6070c1028225137a1cc42d586cd21d624cc44341718386070415e8c29011a24ac08a8309136a130c49789670306051c15f87110d42064417183bd0a2e439c8599073137209e4102873302e1072629585391bce5a5208ac92b138a0454145829912fe244c52681a70e7654343f5847111b104560c8853d038614ac0e08963022a268c0ec90ab1fbe08b412b897f21720a4c327411592c60724472892b138a070c295853903820af40a381a105de1fbc3c7811521563f7c11282550b8a058c0469694822b24ac4e281c303820af40d082ef0fde0c2451a84ef125e25fc0a3892b138a06844b1819105c600940098913022a048c085818104063d4a119c7ef05dd07260e4897f051606440e08937134607640e4897f05263f7c0e190ab0a7a14ac327896304ae42e20e4c191125607044e28937134607646b18fdf038642ac82c81ab016a228c17181b7039209dc116823305de1fbc0c08e33216a244c0a8805d298a4c8249bc92b138a06ac0c880b5019a0b8c0e180210382004c18482bd125e28d40a3897f014613bc04a8eb91dae09dc68382ee926b0bdcb1f88d490df1f9c93587ef05c602d40d5886f04f60602499c27910a124c60e1816b0da20404a32492f8386070415f82bd0e3659ca496d0591f9e07d483a492b8442088c29580210a72004c2e280a32d29248e04a88b8920f136442448ebb0365a5225ac53d038614ac29c8533306a0a344834191896a06444918217042a22ec10c88db11d6231c2ea81af00420704009892c9247248c25a819111d6086410a89bd135e033401081c1002624ac05b85d50e7a5002491c4b50322248c0d680cd004207040098929015e3bec2e7892d9fd224ae0518c3c92530254a454923924602dc493c741124b02549bb492391d6086450644b5896a06444758a07043228e410a8217137223540d585d50382521c6ff8fe892434714819891f83ea433a48ed489275623b248cc4692d012436bb682ce92171cd4b1f49018e8a601a47ec39707463c1a478c4c9264923be26484bf145512d60c882170969232e4658a49305e28ba465c73f0b5628d40a68d6c8d9f5f6429e8025254e243450f86cf145d22fe0d592b0915360d424444b5920222a425a81910e8e086429585390b8a5a52454c1c3096a1c440e081910e2a084c0c682c50ea21d1c16a44b5832222a410c8021002612d410a80a3117e086429585390b8a23c245fc0130042028c475853d004a14e426f8b8f30ae624c0cd8183030e114423d8efb254e173c0ad838d078a167445f88bb114a232ca3488de917f22fc4d789bd138202dc47748bf9fd224345229469143d12d6475950f043212d40d988fd1c9e273c45f89e11232269a47ec0130a560c7a477c737280112d647582190a56008429c8013171e145c26c831f071a14ac0108539002612d2476c8cf061222e2454c191042e06447f98219115123ae06485eb1df520a641488828d9f04348fd41918d9e064461446cf83221b3c454c5390a56171c47846cf832224b411288a901321b3c47688eb11de1bc42698f1291df1b3c47848eb8d9e06440e0981b21891b3e0c882251fe5064636781910b7e23f20c8c19111de23ac49486cf121622a49cd84671275242e066822891df1b3c0c8890b12764e6c11486cf121624ec47588ef0a56004c2df831f2a29242e48581912bfa2492475c191124a247447592e1127523ae48e86cf12160644492874709be624c288894111d611eca348932923b1b3c228891d30ae24ea48ec46b11d5246604a948691fb23bc478c1c121891b3e4a288ed03220b541848191124a1cd449b814d098643c4454890b0a7a00940e083f92ba223c49d587ef0fd207dc0fc878f10ea3f9c0b3840f0d9d23be476819111de23f448bc30905a923be009802101460644492939b127649dc009802101464e6c49d808d11dd242e0c88925034e23aa47ec945126e0644492808d305d23beacd89370612248c264966c91db00840098917011a028c61488ed11e223f2476c1c30a7223b449d8919128a5b9c4918191124a1d04477842a91db064449281a112161674295853911da4e6c4a285c52756521426c89369233064449282f70fd221d43a0890b0b3a070c0e088f1099e041c47786a1057d245e0e08911a002437c770490b92164002478c191124a))) (q (ReplayFast.packedGroup 6 0x233c35284c30b564a1a028c109011e01440ee8231035a06440888095277e1ddc42287ed277a0bdc4e289830d6a5c8a118c19113320254184819f277e28ac3b9814d0f1223bc0b441498f125dca088c1ad03220254c6193be8213023c028810703220b8c463889f11aa22e40d184f30172176418488cf029a12e40a482c9058e239445793bd0e66516435295c125fa20fc4f792d50b5e168c428863112e60dc408881090ace3a720a4d3251175023e04780510322231c46a81a3029607649e987c10f7a211c3ef93a50dfe1324282408f80a206440478a0703b2067c04a93d3271a4efa047c191016a023c1118149124e26ba0a4c14903210776111808f91b6014451c8a0d011e29240ee88f1137907760838191059226740a4c0953135023e04a943880a300840c882010036032c1469767141a0c1c52488db033e06442ec84f300a2023c5178309133a1a9c0a58095274a5a5c9df408f91b60644171814d0d4a130c04789bd0e6a57443f3885110de0a2c4bd408f820e0644163899d012a4e949ae87e280a3292446d819f09e6064405a88a109ea0b8c29e8025004214e44b0808f05ca06cc3a88149133a1a9c0a58051012e27ec0ee8a2f02be1b040cc872b024219640c087910fc61cbca108a452f4a25ea0eec1b305ca258452484f50a7a14ac00984d90caa1f24a0a40518296067c2798191016a0b8c0db80d727d61dc43b9926b0fba20743c493d3260e51e49eb932302c6077402882310986135c088875d10260de20a4c19f03220c24517814d09860254bb9878d277d023e4b08a4911b6067c0c885d909e6228408382e305a626f418487352ba228bc9bc87ef0fce1fa435284c3011e024c3c7880b104649ac43a88510d961b340a4924726964d9498385690c12631a183c28d11b6067c50681070322080404a93bf0ee249ac9e981d9014a2672146c28d0042070400980a3218a008400980a30e9e041c0c881c3004a006c29c81c10b3a1b6c2df86f10712145c42486bb0336060c162830713e2230c4d5898b01720254a1f430783220c1c46388b9262a22ea183c1910382026476681d9131e260c3818994851b088c14683071176239408380210382004c05182d50612233c35284c3187a4eb2146c94b020e0084009822301460b5418489b5141e070461e828d14261cd450149b5832202d44e289b5033e02540a684c326c10a36507814d0519283e0c880b5146a259639a8924851b13cc0d58191016a0b8c0e181c1012a2494c178ecd27d63b6475e873b04ee293414689649297088c4a54a0b974e114c5d54a0580ae56ea501c4c328ad280604b935c93ff1c449dd4703816e06ac04c93a706de035c38193dd0ee10c2e2ea830a93fb402c12c8ff093f3031c01449f782f6050a4fad64f255527ce0a693031c0e57424f7c14d034660b2223c447283a19c4126432ba9da0caa4f6c059005127ae35986f4864b068cc2740d3816e049402f832501a5279608789dd88b20494b3382ee9007027c070457f808a481a2bec8031351146e2bf851b0af9275e017951a93ab15b4b7448299052208200ac01530d5274e00a97fe8d6f005435b4157802a055a4e8c0152e4d273e00a9742939b0054bd347fd802a1ff23acc0150eb1271e00a979893830054ad549bf802a51ea4dbc015253526ce00a92ea9363005496449ad802a48fa4d3c01524fd269600a924093430054930412d802a04b22e6c0150b9900a600a80288a7f005429f499baba24ea4368499788d658124c8d541150125f60e189731fb6095483449738386096c7e6496d83863d7479c4965820e06440ec896512fa0c24163897312da259a4c6c1f503f23ad24c2cea103ee3f2a4c0c4b9281125f60838965059625fa4bcc0e70c1a1f2a4bad06103e63b024b7c9d5134e60bc4f6496d8342130cc1781f7275525ae0d3920c92d3158494e495f831e426a4adc48706d1224e0d188928b87104c2e14955872a5f324a9c1af249924be107892e92970b6408349498e825dea4a3c56f30652516312982492871accb5949418aaa39e249fc1af302524f623e96f48cd30ef405440698cd201a249dc741272924e603e942c818b00541008191018924de0d496bc9267130c9b34931813a5a622ffc19d0bfd24be2c9922e92571cecb64451f8e6a147a491c3552ae9241639a96b691ff1874a9648eb88363d82451c0c72ed5221e0d0943c8fc31cecaf6463b8a7a00949538894893306440ec894a861716b47f442bf87f23f9a15ec0bf0f6109e604c85ad251d08b623b961111b2210a08ec02500260472102c7472789080e28b8185050d04560a58982820f24140c880210026076480081f303ea041c0518ee0820f08940c881c30382041c967899d0bae08849b98982820f041c26a811482e308944fd410782e2041c08a892b03220704102898303b2052ca3690b30fc61f843ee878f0f7e221cbb9863b117626f41168202840b05c4083811503220704ae887ef0fce1fa43c7926b0fba1edca36820504f207dc76381f502d630a480284d9077226647ff8419257109e60c881152ba21f9c93587e90f6e1f74a36820510ea1fbc3c781070386008400986d10c5a0af413c80a3124624c48fb894a857b0454368862d020e401447f81f31262252a13cc1c30a5614e411285c52d2a40248758c2904ae0e3c1dc8c16845b) (q (ReplayFast.packedGroup 6 0x94c69d91f319f513de00f81ee892b08ac6a995831aa6040411585691b9a13d427b955b092918c608c8d188c231604ad0460989ea13e465f45698ad218241fe95771b8d18262b492af1b8115a66cf8dc12a7e15a22fdc0b70baa4e122d7c03b279d15a6a9c8d228acf003c90f4533908a1ddc4e144cb80fa08640f444b788a611ac58d44b589325cec65544998972133c6524495892a34c468882571a2d1256ac78d8304aa3532249c5350a4e171a247c04b1aad1126315853e888f0034a80442985ce13d43a386b513a9109e18d8319001a148c1a140d3834a034a1b8c4db268d0c1e82c8eb903e63f3a169c6672d1509de233846f163d072e30197ca839316dc2de853e82d316e42e089ce822b1924320853e821311c42358cb6811f111c095844880a3057435f95330582612492193808037023c08381910392006c47288af059a23e445d88b90342052c02887e30fde4c649d240518f1e0644047801b115e041c0e488e5059a23e445c814b03b222ec0d080210026028c0e0826d00a205a40b184211da9014600d808f115e072447288f91172041c0c882cd1176068417787e70fba4d8c4678109015e0144100809d118648041144109811e006c45781070392239416688f91172052c0c881d91176068417182d305160bbc45288b50fce048c93581810e1a082200dc1c9011e0144083811512c6006c17c894c8037041c00d80210a7214cc17681cb0e7e1cec3a08961150225742ef8901059e0424184838a83970bb408381c3038258fc3f7878f059e0254184976d12b2051c0c1959b21e2257425888aa822b041c0e582cd11f2008400980a3022a067c17787ef012a26240c84115833e064405a82e30386070408a8983012a07641698cf71d8a3ad40c082770516259a0e5c19f0392041c0e589a306120b1c51a814d012a271417787ef0f1e12fc0b441cb8392052c0c881d9016a07041698d6903220b8c0c081cb051625fa169c19103b21f043f182090e124e920e5c123122507261b881cb0322080411481cb05a6230c46d85ab0e6206442eb808f115e041c16388b9039205f2169c8db0b561cc40c885d7011e22bc083820104520b1c45c84d702f9072e361805103960b4c0e588c3044622ec39a88d5126a132c0d787e910ea16c448e41cb844622ec3618107084e0c1c0e58917119d072e39a89350fd221d43f7878f11aa06bc04788af113e06440e181c10d4a4cdc25b891d2572491c36585a303f207dc25a8fcb1fba22d498581cb12f10c1e11188bb0e6a01449ff874f2ba2233c3f486a5098621d41834427844622ec028842711aa4ffcc1788ce884f088c45d805103221ccc94281af0fde1fa442387b710ea109c46f874b24ea16740ff891d03b212dc4764427835e24621b8c3710446023c14a86c3020e258416b87310b560c2450189588393008400980a30d8601442958539096221240e4837d27d20f121b8c1070d860b5418489b5032202d44b243078d9a167493a42d3b0365eba15fc095286d06de1a28e4e811f094c08381b704460b6416787450a72008402883090382070cbb6818d24ea177c2df808e854f1accb1b428d83ee415a13dd20b10b234ac13a951284631a942618834841760d414e41dd9f7247c47c741b783220804083811d85f208a2088c4c313e504263a687b107b2061c408848108fa0d12047c38b0f61014e08f838c80a3064402885d7011e042405a811100a6597ca4582f70fce49ac0fb9288822306b439e87c280a70144088810903ba4cacad28053091e023c08481ad00a21cf427681910a7a00940e094c127c614142498495092204740db81f903ee0afa0dbc451064606442eb82e303861eec2fd93e710e2196421394c9024209ec143844d12e104760d68191016a1cf427685d705c651c49f5877127de10a49358851041609ec2be40538212014408881dd011e04740c880b50bae1f0410595a500a64a2499580770e7a21c4a4883030322175c39e88710bfa150c2c287c1041613b417181c3004206dc009832503ee07d405192fb1d461854308885283bb041c0c88a13135e0b249cf898e823b06b40c880b50ef260fa084c111011e041c0c888c711ca042445d82c9059a22e445781d927a61f043c7889282130444463808f0322014417b87e724d64f4c08481d911710446028808f03224ef4422886d1115023e0c8820100a217bcbb380210036032c0478111118e235445c814b09ea06442eb931103b22394a0393d30e8e0db43de926b0fbe1f9c43382a7267e1bfc35086ad117617ec46782e50366167426d84a70e56568c379843511fd0446088808f2ac6041a088c051011e077408e80210026028c0888749003614cc1a4834305ca067c0c880b5040217bcbb385d70a7a02549cf93bf1332263c3b8877909ea2074438931b2bce264c4cf866d08fa1cac3599678823b06449cf89828223067c0c880b5012a035c3b8926b251204440ec8982822317bc295853902220e3c2e394348223041c1668499032207644cc898b130e047408841dd832202d449441118a7a070c2959893310d029609181250af9023e028808f0212067c0c880b5061217bc0838095277e522c3b98789014a271451a82c7287a258a052c1070322080405241098bde041c0c88201014a2392047c051061206442eb808f016a504a047c7310322) (ReplayFast.packedGroup 6 0x2ed2757ceaf03ee3faa44fc1e91482227a15dcecd05ce27c415d8a2c93e3123c4f881989b33138c4f584ea9b1b36341748d83055e3662780c2850331363617481eb113e165c6c64efb9cf64784824902d232538ee0f581e90a4a38ea77bcc73264a30b2324cd831d9a0b9c45a8ecd055e1922771c525063108f60988679047a0a1a76bc52d03d93b360f581e90a5a4b6a765c7c90c4e09ca65bc5b50b7626846a94c2b8db6162c2e54b7b998e32dc61596a716f53b162668baa854707641514ec1962e2bdcc178b0e9d6330b49708c729d530114b524ea3a2ca4d3c7c44e9f84d657da74ec2a9049614d4ad04e9583c60aa4748cb59050d39fe21f872a9bcf0b646f382d49bdb56e41f88dec8d1b1cdc3464e79821a044c5634e658f92194a35ec2c50d721af272fcbd51f8538ee007831c9c2f01f40554e0984be09ac07f4d23899e334a3aec2e70e561d746914d97a1e646048b694cb0542365a700c6b90589374e38d8dd2946728cc44f4dff939e1a7a6f3c25f058937862c485c49b07165c6c14dd38b362d626e6c6bf2c61371e09881989b8328d42c796ad033136a62ab94db0b89367e3f180aa8a7317042dc8b588a5714e429585c49483005c5204d9983323636142872a9b0b123c1a34d83856207aa6bbc7df254d35a65e398810685247621c848687ab24741ea81989acb123c1a24d638f92194c6adc5230cf525a62a1896898f31b7463c4d59acd60fca6abd3f914f9354e5ac872a9aa3148c3244d4d891e0d026a4c36706d611fcbb04d4388a25d2a047d243011d350669d90130842406269dc41f0846414269bc41f11b534ce46d8423257d34c62c58d238d7214fa68cd3db0cea14fa4b2d87712ca5afc8254c51866a15c2229c45308d611646284d17aafa0192688c4211e2534361aa8f009a0f4dd416286bd8d7a14fa67dd375058a1afc1f94a4f8a5a293a67bcfc51f260d6c7094cf3886a0fca674c40d08463c8a670c7df19bf03dc9534ca59d223a7c2058e9498f31ba43954c258b62514a5f5d44b2abd2f9615782d497ab106420d841522f52f1e45a8342975f0b3c16c86e712f65db25acc6770ce614fa586c6b715fb055c2564ae58b2a1caa527c5350cf5292e00a8e3a94931a4c34c872a948f3964816914e948b19ec3954a438b1e14fa520c01f026528ee12b8ed894731bc416c4a379dfa3a442108ef6946b0abc0428da294670abc0cc4a318db61b9c3954a2f853a28b634a869d0e55247602b891c9457591caff8e59069a3982514c5cb0d5e14fa512ce4522560d5488e4a238b1222842e54a2186ce10ec1b54a1f886a19ea50ec67b1141285e3d69256941f1ad45074a1580d63562464c07d119207a2509ca050b89284621b802709c50e461c8910e941f191c506c7430de913863de924509c120e62ab8838930f261c8974391a2520e448914a07a22a446c2039110940b273c3c649fd8dbe1f224fdc0430776029a4f8c43b068127be2a3952e93ab096c77649bd8096158ca7b49b581be03740cc49af829a1a949fa49ab8ab661e24d3c10d0226294a4d1c9a31d62150c75749a38a92153c799499f831a064c07f499d93421bca4cad88315010fee00c83fa93271adc253498f81ea04ca4c5c71f095926262a98d5a930f096c7bd498384b644f24bfcf11237e07e4818497b8c4e09324a5c94b12f63c140f990c692f707d40fc8eca92e716541c64971857607ba4b3c6b709592596c3b825b04aa44224b1d03302c23aaa4b0d0331d5605847a149599f4e40c412a90f892973aa46b29022926b05640aa8028924f116c5cb491d888a2b92043c087071503864df80e0923354cc6064917b19227f479e48f98552494a28ac74709be1452478c4d50e451b4631984d50da10316062821291db151490448e584b2575246fc44b0256046a46dc8db11be3edc20e8f8a91bf10142038f9491b751ac7e148d58bbe1ec48fc96ac919f11c49bf48c7810a0662461cc7918ea16c464948bb87120e1c2ca84aa8473155ca8e82390c32186c0e585c49173057416182c10f5a5b049c0448f891e281245ac48f13a9072e24781ca8d23123c34848af891e5e8a455c48f30d116262478588894b123c25248a5891e611a450c48f3109227e247972e9127123cc1d4877891e6022437c48f17c9214e24797968fc7123cb9b47df891e5e7a3e4c48f2ef91f0e24796ec8f83123cbd247bd891e48da3d5c48f1b51189e247862681ef123c07b4791891e21da3c6c48f134d1d7624792488eb7123c3ad4751891e1eaa395c48f0e55066624781988e471cbcb5a4717821a5bda381c1a12ea2221a365c48f2f3e57c2229cb0108a62bf2333d1f916a919262478a05068519063a6847d2f811826c24934089eb11ac5e1448f9a8233a401884f5091e374c67992b31b320d2433e93ce89eb371c27a8ce88477185c11d44f58c120a6433e84f5091e1c5c3918dd30d3e33cc95786311a86100c6a8463180624f3a2b4cb5909f3114c2358b0c89eb0d746e944958a5e194a247c2530232348c2478de104b63502247c48f0ad236146e6448f99be123c32084f509f254f46c6448f9ba6190424a82530ad237343188d331aa2187c080951f091e150c6a446319ba6094c2a4848f020218c2247cdd306ba123c67984f509f2348c4eb92cb309519066f084951aee34dc12d8d1901e2)))) (q (q (ReplayFast.packedGroup 6 0xd5480e4d0d9a1a37f29b3c0c904254d8e0f5955703d109061208c72a6c31cac45a867a9fdf0034bdf428d9d660a347f7535f830e17929a7cb210b562c929a1c5ab16854ceeb638ddb01de03b44da9354a66758ec621532981ea0942501c5ab0e62280a993c7ed10da4c3a3a8c0dd0ea14c8ead280b727814c6e91b951ca63301f498ac20f2e614c4e4e082bca623116c23a8adca61f16ac2fc530b8bae17d2981c0f5049d4c068d68ee4a5df27041ec52d3a5620bd49c48cd0800b001483851f184aa43820eed1f103ba105496941dda3e24bbc0ee4f8d812e2c625eacf8d1f6210147dc441188222f5297ed69f228512861e483c3094225ca91bc535246d4bee63992b9185940ee87e8255206904465d48bb117222e9c1f281109dcb44ec81d8ee4a1c7438c12a8f7a930f261c8005139a2722c7a8cec633233923de4ec88f6a5d7152488bc56329a9307e60f8399a22e0e62974c66d015a1d0c4e8872aa5c710542098fae989b40d478a81f92391304e6268b6318ba5a9c6094ac985de4c9456487e6a5bf106c8dc52dd88fe019a96dd027073640da79dcf3b1fed4b5e2a991ea9d8f3b1c89652d585620b42968d16504ae43ba964d8550c094b1614082ab03313bce2008ef2a57f03d44d652b3896e326c22c8b1ea00f3e0480352af8dbe1b4c6a9529d8bd65d8294dcf7323f1445e1cf911699e31cbc67852958e9a3fd428b415782ae12ba683c1551a0d46a639287190d3d374e3908dd281eb03d48d4528fa41a1722699cc5113412bee0e485dd0ae1236e69988db08422bea944c74d0e8e1942337c66f0d3d4a1e2ab85890da617125e2cbd315c6117c5e2528597564b845c8521fab9214d4c205101aeba187c7eec0f901ea3f7412545918b220e2a572d6172202487a2c8c59115c949fe4b995bf0f8105060858140a2a7126c1fa43999de20e648a95265a2c249948d1527d80d226dc8a5478d8f1a28c408344f588b213d293bc5970b262922938c6eb1b51491e92398489f9b1c8438a8fcca203585c880841f23cd499e3a186f69aa70ba46a95265872a3c52930d07b1d7a0e54846524d8e6e60f20f8c2b503e20942924c37f068d491ea2587aca4831c740568de6a47f1c6c388869e949f293c395523b880a474a8a5c7432295308e2eb8c22822b1a6408a52378a4e1712917c9c107bd487e8bf842122ed48362ab86df0b12171a874c0ad14613e0687482551f01348e27e8d228e2f067438b422788ae089a4cbc1a9132d013e180804e89df06842775209834e47fa8fac1a723e947a60ce91e88933133424c421f8e76087a401c0bb10053fd60218ff492fb187cac443718e8e0dc20e4d209039125b64be896c928f015c4a35209844a006a903c49b075614941c5801f0a4e0fe2900c5bb0b6a089400d853e9e130c0c7844529833e499a277c4ef0a5110b622c842ca3ff175c7f451fb834e54ea8fac45728d147a60929752926f1ce449b46978e7e1a5a298c4710a61475e25f96dca34361eca0e45af8ac616ba8b8c9b10ae145beae68578942f0e3c50b4e5fa4e246fa208c4111cbd2f568b78bd530cd45be8b8917508423e3272fc4171cbd34de897910f08463dea27cc46709f1328663284d11881307e8d08f13072a457a57fc10b15ed2bee2048d3722dd2bc6314964f24a52b266509441183d1c0657f8af116022b243808afaa35303e40cc51a797362b845eb81a72759240e59e8b0112062bd289cd6f9195505aea02816aa23f3df4801825521c9391e89c90031c8e40b488f519d8e6a60028c9d2e92375460637d89eb09c545e62338469186d264e3ef8992a2e717342254c47898e311a8b6c1a915f10fc601283f09a674afc69992dd11b526ce2dd8745136626849ed516993621caa68ccd190e55455e0d39688a29f0104055514b939e37fc369872aa26b187413951318e8a24042df91158e3a1be2467c19d119d44468968ee10742443a884c73b05e1440e02183b92c19243648682d8a1f35a947e150f3a8fa0fdc6e650edaa4619143fc4d65916a3592873c60524ea56fa86bd34d21ae0f1286fc0431b3d435ec2482c4a18f0eb4a8c49e5834e279285fc71b1bcd42ee2a289bca1730d547104b0d866a0cdc58644a982ae12a24c5c18f13153b7e76f8fff03e642b26b0d4a71ac142ce1fb8894822b1a4c08a4ee7a1663b9c0f99004a16b155c32650af85d204b4014819901f20a1a855c5571fe5358669a8cf903e6358284dc01f28b541f69e687f2822b162408a4d85a69a49a493c8d84a0e71d6c08b50699de207cc85e50618e7610aa82cc4c1097231ca824cc39192a2c5cb8f8c88a0474b043dc8017068d3fce3e4864c9fe3121c1b54dc9873e372233ac6750ae13fae29f8c518cea31427f3d0d72f3a3c927f0d3011d553f7e27298189fbb0b9c0cc4fcd84da1a7a7e5d00703ea42d2030c03100c1230626488c09f871c6439486049f7f22147dbc1f503f53e862b1962b1a553e7e7e781f520b125d64ba8fd89f331c4ca5e4f958a5a0d1a7c9c03f30b13b460fa81f91da138ce70d81f51c653e2e86881f5206924d649a82d49eef149418f4f7593123eb27b6c0a100513dae2728f6185b20b5412f8dcc9ebf40c409d8f429ebb38dc0fa8e209ea72ed495c8b928ad70c042b54f3da07210048174f3b8c1a40e2791c5970e553c165408ad908ee) (q (ReplayFast.packedGroup 6 0x519466f820d1e1908460da85c909260a0c14082e909c61b94450900304224a94a99824f2606007c07c802707ae0e22108c2e904225964981421184225ab2a57c04129fe046a414cb8d17962f0c4148b80a953516c44a548f8a5a19ea61dcc3b188148d6b8b8486a3ff47fc5a49235173544d63899134a91706b4539548995c64c2c5634e5795d209425c1c55906d52d165a2930b1705394e7298e56a43b003490e548181ea092231bc0971d263af478c8eab1bf6043431b948099575cf4655520988123dea8efcad917262d349048bb6a283103c78750438e124dca80cd129225e101c89250058ffe3dfe00880452ca93df6a84891904e5332e7ab8f431f56332c83845e79ef6449c722813b0bcd332e7d38faf0d063eaa62ecccb07ca330a62acc5d07ca31524c9cf7f200a096c8a045e7930e3df21ecc3310bce0f624c5c52f1316264a801c2e9050616227bed0011c8a44bc80c906e93073df44c1900287b71ec41ed85e7068921e68218421080e3e92061c0c313821ec2218c4650cbe049443c8430a39f3d0c817840f207146ce82191b3081e3ea28dccb8917322dfc4148b96a0873ebc8dc8409238d3ee67dc91df081e473a80cc5532901237e14e922b1e1519c633888de915322a414e5015a086250480c854520290ab614182ad0e553de67bc825b2235115e22b8a80a5a34b44806548585ce0922a2ad45508e611d459148b39bb654248b9478d91661e32a36d63528da58ca6a6c2e528e913ee27d8d4ca9071d1c9a3547b9f123eac1ad8e0aa8f32a04b509422a2a33e2412d9164a107454491e90829993061c28b4cab995613046645453950229f423b8a529a6334c4a298245058901560408055019551b649f8fe89e9f5e4c7a74d57a486236a603cc0726fa330266aca7b1aae294a663ccc719a908b60d4822c8a6751b492644ff8a6613faa3acd331a3151b65db930b169949365408b5117a62ed49268a7ca8d71ce43444e7f8fbe39fa700c1831c0151a613097f4977304645dc501f8e9a37fa702c033007a3812712d01f1c4948d69858b9c9d8b2e8c5c88bab1d8a4c9280fd01f124641324cbcbb1172259ec5d54127824e4df491a8996a8cb0a4ca2dc20b090d5166a6d94579d220a725b6c5d516d9514e0c582ab050d304eba68c1306ae0d747284c13a2c20d64735446188f2118453042b985020a0c15c895f03312d7e1e9836693f32d7c9708fe9194d1c069928c1308ee1c02061c0c313f151068e5916506b639ba621c9871b1e40923bfc7150efd2d7e6218b5f261631028ffd2e117a647fc5a8543f84c218aaa1ccc75185a4dac5b243e18e260f82781cf032a69426e1f992a7213659aaa1bd135089550d69398212a85737d44498d2b1eb15096c1a92a52455508e5d08bc923ea2b9a8b5ca5314e647d453d4e7fa56a127473f916aa843022c2e65419b06a48ac26c8c0c95bb37d4449835b1d45115e22b847115b950564d086f6a1c33ffc8708257223550465cd8b5115c248245e942b983320ae4981412d825a0a1a91dc433276d476e359988ca2ff5c14a2f50439282154c2a4917ea01f2bdc61b970f17c134ce38e8d329ceb39d4821900ea2eb120423e8340a2d71f7c9565013905e59927a2d1db1e89170e2b285c2a01f403c80c4f45a2d6101c8bf4e75a0a25e548094e5ba3ce45dc20591d4907720ec8a04e539cea394c2038e5a8acb15948ba841d1e8945d62b2923b22e9476625984c717a112ee25d95688bf317e4958517b89a655c22e1d89d0b8645ec1ff91d89877310cc588c3aa81b46cc8e3840b22bd311e2628c4697f32c7cb308bf8a8174d3408f48af8d6a22ba98bc0f512f54b66130891911b512ee26284bb17954a96606953324a5410e20e8405208548a6171980c8bf34c5c2fc516787e65bfc9db513da45226a2872d13d21ca095c80151358e361c843928d18810f16340434fdd9fba09327a2c40722cd246648c94ae9e5322d429f4971981a44d41fc48939e524b647da840b1f2113de0428970856f165c15b84f7112533a635b84ae994b32946748f451df939260258563254938b67248e2d30b6390a556c09515590afe0d682bea81352bc35f8c0c918f020446354079b363f1c69e486383ea3d8a3d1c8630f45500600895f4a7f35ab451953f59b9a61249c053f39dc24a6604e9298a7d312041b553e788724d82898c4df226111b6237846d164543de5918acb15f21cec05a8924945728acb2181f521ed36466aa8d9120e234d29eec09515192efe9be8bbf2d0110b621687eaa7b361241e046c1856e1b02719ce331c95031e09780c6a24710ccba3433da21e448c1c9912c818f031c19e4f23a9523c8cad0408381060e2a9e7d75f28b54f364fe86d3116a48029e2c6b5059d4f06970976493df15c43ae451d862614744f75041833e29927a6cfc7208210347a64cc78986331a954cfc7255132a6654846b08d22c8a9ddcc45188211dc57c52a5a54a15e29dbc7df07e54ec60068344a7532a049d3c46908e22b823adc0cb0eb54e562268be6a7271d1c37885108d83165c360538d81ea09326b1cd630e5509c61388650a7174a9ca3e538584ca55420f2c1e504254dfe7339031237e30fc84853799b4257743d780992bc54d9e9908b47968e368289dc5eb26cd433681891bf03ea4332858d003227607d485853759c46) (ReplayFast.packedGroup 6 0xc8c41d836b1c5a11ec911962729c650cc30186011e03046428582e904ea11ec80a85ef069250ac91d83f71e02245aa15cf5911265e44a15522395022b545d08b9728f253da716d4e3107650cc1b583670446311c243843309d65032183c30730e6488c2b1857910ae482ca188e2d1bed32867558f1904b63a4a41dd4e306d611441b38219044642d4a8d949304d6547423d8439194244e441d4ca18c0618040549520988f311c650552189c24ecc488551d9b4e408cb928910aa37538c85a828b04a60dac1b3821904460d24a8d843329c642d42f780a923de445aa8dcda72046538ca8d951d1ec2547e1f988daaa3b4b64139551b9b4e408c054951aa22f405488b551b922254667b084e8a90b0cd4219862b039125eea42897a9a9b121c6a6829c9e531624794515194e64ae453e4f9391ee0e3c1de91ef1f2645448384e5ba02a39d472980311cb6071a95fd2bf1efb3df420e84211f11545617c8570aa2745ec77355019d962d12a7bc72f08613c0623d874f05aa0ba47b0815d0b1e123cc2a924525da3c02a76d4012d8d445e47b8893222e3d62a6ac58b27ce1622a64c7df26c121de7b084e68cef19dc43b445f9792117c5eb51a7a34e2f5c3538b8ca98b00544e788768d8f1cbc36354bba5c2311aa45d48b173544e62648ca109a644e2a36cb93264a2ed25ddcbbb17ae13445da4bbb898a131c5dd4f45a38e106c7d44e5b8f42216428d8f451cb551961d88ce909c9267e109899f0189476698e917a8407080ca32475b9bb61d6c08b44bda3b22f5c25e8bca996f0ba465b45fb8e6217ea655c73b28d9126624c8caa81df03bc08b41dd88a207720f8c08503e1341e0128d0699f70fdc67d40d388c6034a0f2c0c103c934be1648d2e94870704521417182e2006a4f0c01b044a2782525c52f1495104620892fe839b09640e64ded8a4e37b2508c18b14210cae180832a996f1d1465b4e9583823a524d7c4c3135d22e635f88b892f309644bc546d88e25c624e9c55713a50f5639283d499f703ec67d53cfa46e51143a98a44a6bf17442e9884ca59b4c5494d4571a59a112410885710ab20eb49e7829504524d7c11491f90b3a449cb1a946d0baa04245958469164d4d7ec2b85130b8a55b49af5421997e449a1c1d3410d660e0c6d152cd84220edc2b8c36b08934b3400d82110b8211243a384df0dee26841f08b8f0d6a1dfc3e68187109250841b18570a84308a41b383310426557cb9c83c0a59b4f3c1088253071e0d24966956d062a52a2966c211279e112423d82950452518c48883bb076a55649665409877a2442985cf5911ee0d946fa4449a98a112295fd1651f8e40e27bed15f1f8e40ca798c18b03265082224cf31042211242438433077a4062798c21108920eec1b348ab8efe5b92224c449090e06d49e7821104520a2c455855906c60c5c7be930a9e3b3a64798840f1e393df61759509086e3df4139858f25da18a4a048059257d4c2e00d853704c2532498548ab890e5c5c0da83c106ce288421988ab303251f494f8910a49b24642c796c0889308441db8487279e006c92682731bb60d9c19a8433087252ec2dc85c10db21122a5dc4e512225fd46d1524d8422121c9e7822905d60edc1458367087252ec92688a0a97708a41758753297553262dc85c10efe0f842b889a10891531614a93cea97b424cb419186a9772444107929aa953443c7e390009d4723dc7e38ea2a59b47e496653cf82324f3a199c3330781522689d8228999f4c543954333a53e0224c24947d2de200a4199944a998f331c26784b9199d4f3e1088d37076e0eec29b530baada2442802c43311b53dfe10a97a09877014412549ad890e5d8c46d4211935a55941b58211052a30ec23d94e70b921f344d68ddb303a3fbcab292cd23f208a261dc211052a2dd405489ad2aca114410882530b92124c1a4859d06ce524c802877f07c23dfc60f97e7187639d49708fc7155a3bc27bfd5651efe0d9a802c493292602a42718ddb1efe4e046d189109eff376c9e74dc78b1e5b9c9d949ad9b8e0dac108828b29ce124c2e489ad0e8e11ec33d90050ab21ffc2e38f7f05ce162294dc2b70e55401624982110516539c4d6847b0cf617243e68747052a08a4175827306ce02a4802834700324b9c395924d841e2442802d29b227526b610889ad0ab252c4b6b8295051617242498229042606345749004935b2264a53821104e60a5414584930b9208a41068367015206d402380f504a24b9c4d682b5091d2d1637286d927ce2282299d4350451084608c85c904220b94249853303660a3c10a8899158f163c9d996ad271a5b9a44cc0a9122114cea5482110b3a0a3c5408215249a2b1c0d194890a662d14262889925e24c2c73c5453849a092c07c92a0958f2a0492687391e0a514c23b8ae3307a2b1a44cca7f11322d4aa54c2110926172448b828f049a092c00f80f92542163cc4a42118422371e2ac80a907af52c44884211892617244c38211053a1f346e383d68f9b1d1c26d87cc87af2a041eb983507e50f5e05483d69b8f1d1c6e388db0dee1acc6064dc789b62a040548c0d07af329444a847b071302548b54211853a06d424985c905d208441f088db04520e24c1a82870326337a1c4c2e9254a0fdc578820d1b8d084617493a916ea06d405484930b3a08448ff98352952))) (q (ReplayFast.packedGroup 6 0xe260fa90ac85a7069491442038bba3142047d41d011d049e1a4812705a6080c149829b06d60d9cb13845108fe1a5434d8389292a08a42238a310de2173c94e801924a218641c788db07ee58a495f46198b3a124c12696290e65111e101836b0d2a1a7409383890d3611fc1b384470dee476c80c4447853608a4a4a88a1041e4a74a04844712210e26101829b05a60b6409382d304060d9c1b5847f28c6172491b869b05260a6cb13834904520e2430c86571aad18661c7861924a20d1c9a286250faa438420e912e8c4b189425e915e8c330e3c48b92be87130e3c1d891f9068e00647f7824d122e52a2101c36b0712049c1698da90dbe49c42ab86371092194cae296270c32080a31bc38905a6155c24395c50416049c1c4855705a6121c32985351b520b947bf89fc898b4e4c93d82d887130dac41d82d3024e0d2400d847b0ae20be4b1382e910721d1c36d86f1059e046428b818506ce22d4114893f11b60fdcb1480a902322a048b583890c6e131249fc6db0b7217046a9853f1d2a5142481d09b1e05224e17c82d890770dac41c81270ae21bc41b382d3090e10cc08c88da90730b4c41c82d9024e15c241cc1272a2920be84c8fd304b63d5a399c733173a2e6ca4585f48e674b849b98bd28d8f3aec0f9905a8c4b3f1c69d8e75255a3d3a2bcd0e50cae260a216d4e709265b5c33d8a3085a7049c00d829505160a64169842d0aae1b7c369864304520dac1b382eb136e4f9c79444ff865e4bba216c2d3024e0a6414a8253069215c437386db05961bc4135842d0a2e14440c4847b06ce5a4445a83470032236c9538493071e4afa270cd411e7d131651b8fc72f263aca216c127053215c413582d30de20c1e4d6836a85a7049c14c9237216a0dac09382990ae209ac169829504a60d2423d822906ce0c1c2e49463246e558c21693ff2a3d10b61a38017003255649c59818860f518c93982eb0b920e3c91b850b19be3a8a169c36b024e0a642b8826b090e0d9c21988db0b920ec4ab184e52ec64e02093c01b044618041b58367024e0b4c183847f066a32dc14e430785a6049c2dd85b50c0618042f7834900360c1c13a92af1aa640548ed811928550c1e16981270b7e0dac30082230bde0d24183867d0d361a5480a87bd085a1314a57941f204a1bc45188d9b29de138418987f710b2146c6f4841d1bdd13866e48d00898b0b3c4c3442d8232180434a87bd0d3619f42f784c523b628b46cd94ef059e36421c5cd0903e635c2183c36b04460b4cb1381270b7616d4301860100363532169c1270b760d9c1b586010bde0d2400d825305a60cd44d98433087234cc9008d9b29de190ca1f911685a70a641458253024e16d42df836706d6180c30085ef0692121c054830705a609ac6ed87cd071652a480a92651fc233640e387a110b215e42b19260860f16d42df88392fe64f32169c253098a476c1fb82730de2145c0c494c8824f0d9c191836b08a2180c30082230bde0d24183842d05260a649f4847f024e24fc16984e125c22cf44f28cc089c32f5c270882f05ed0b4e34a869b0cfa114439a82f50fd61fbc41588472d02046431286c707c62e041698bc2824f0dac216847f27d20a6414983670646114411184ff1742315c5f68c65024e2c1a27fc36b085a1a5434d847f27d20a64149867d060e0d9c19184510c06180411185ef069213fc08c86c78c4a490c48b94a105a249149db462591b63d647c9889289ff2e6c5bf8b9729162efa216c3070b7a16dc1b586030c02088c2f78349003610b423d84ff0ca2589c08c901504ea2d646a9942b07ee251410144ff843213fc1358ddb26aa1ee448844ff860e10b41b5847b071e0d9c10c8223069213fc12986030c0217bc29790230c4a501c855462584a6131431487df0c4a09cc0c78de689ff094c2de83670c0618042f78349039219342b784c507ee0fcc13992452ac510b6183836706d6180c3008223085a3fc419a945b053a0724174862689c32e1c9be8bc8898b23dc6fa8031222d10b610c801b0c02180c18385bd06d60d9c2438439066a1d749d981c90866088c1a4842d04de09ac13094850e3e4cec488442d8036094c1c782d51d96063c6cd946525510c1e1b3832306d6114430186010432088c2ce83491b4e538c183829305324fa423f869b204613842588bbb188e24fc216922302020bbc3f5878110562fe42688c06885b131c26282f7193e10b459244e18d361a5433e845109fe24fc95c84e10e664ae4168824b122e0bbc48181010fd62ff49b744e18bde469c27090f307e6396a27fc6950d36114427f86c70e67138487983f328191b1e1688c4289ff2e845cd8b9314e62d243998099016a13fa183d4e31b4e0d9c1b58219044617bc1a4883b286640546c7962708f609d481186c705b202a418346c79b4e08641b3836b1b1e11ec811883b04461b1c16c80a91dcd1b1e2ce82230c02180c1b5845106ce20ec7168d8f08f61b1cb1394e328663c02363ca8122d61cec0d582f50fd221d4a3c94232a221c1c363522391b6490c1f9891721e60b426c7d4e3107650cc80a836b08a20d9c301860104460d2414e945b090e09d433c84331b1e44e4a064d8f8bde13846c7942a9c5b538c41d9433202a369c1b3836b0432088c2f783491c5a589c23d82752046488c16c80a9060e3b9a911c22306ce) (q (ReplayFast.packedGroup 6 0x130410b8273052a1f54487804712d64d34bcd81b12ff213ec78d84331c11243e13982950faa130410b890f12d70b5411285c9218a61249a08499238a3c4c0fc9032921f430c21347d584e613049ce82250b92085c14a82990faa3f8c60988c3235a46fa3eac0df01ba4d1cbfc8715273a1f541ee9849121e58340068f6124aa14b48028344921f26d421d84888fab5fe49ce89f12c1a003480283408983085c13982950532094c48784c106ce1f54112896b248e43142ac924e92d70334743934d290647623ead483019a010cae5960d263a3b22260c0ad2fc20b2c12987d51c76130441dd35921891f56a41848d08211306a4f80cd290608947438b752956010cae58e2d2c1a4c747c587d516de16b426047d590761f545ae8c60921f085c139829505320a2c129890f06ce2dcc16a829f269a5e6c1b48451069208942e480cd1d0e38b4a5d8f2f0362430c640934708f61c4475d8de7095a23f45b893f92e26160c29a8c2507e62fdc4b5896917fe2fa25b9c25301ba037c0218e1706d2114411285c9019a3a1c7168b731e5e389c97086c5266616b46344b73819a08942e4804306d211ec3ff852719be396a5b8d08d204e30fc731490f84e6094c4878b7305aa094c0668e87180a2dc43048498980b4d3464093470e22379c77192ec96f70d5477f4b7384a64e744874b71844a172412980cd1d0e38b44618f2f184a389c7c5847525c206a43628b5d18d1243e11285c9019a393c4618e2c907338c48538fd9205a4222380c225106e319211fc01f047e368a260c225121e34242ba8a1882e72dd411284c116de20e45b8870116f62dcc6248c0f02e631625b8c22518ae4c949dd48399072089462b93bb26e64dac25c85d516e113067f38c0510721302602d3c118ad2dcea688fe90bae2dca5b1cffd145920ee970883b0e7e30142ba8c471d612d765b185751d6230cc3c38b5c96c731145b1878718c51f962ba95e70fca0d7a653c281194d3416c1a8131194f02140cc46f58e8e4b9c37a4bfd844a2e445d18ad7175a2e940d3830a906f0894a08932515aa2d240d488369297329c4a589ad17fa1e52669cf4102da3dc4b468bfd8ac201340318c9f3095291e7e48a468ad73bec2b58d0517fa07e46864b6f844a286441d84c10e012b265ba93bb267e2b243f3890f24d62dbcb008af3163a4cdc5654b6f992e4f4c5b74bdf8c1237322b5d1ef1df625dc5ef984919a607e47ea8ff920963d1c80e90290c1a039c03785830ad5334e75f8dfd06ca3ab2602d2e1288d30061128d2319a6318460286c5180124d649a8198999b252c4d689230f290b7e2d885ad18d20b7c6664c25844a3094112934e949f360c5198a41262a293c0f650598b9a01f46f34a47a2fa291c80b505791863e0a826c66d2b3941062d68f5289831334260503d9286518c4b350198a1248ea7f8c5cd2eb13f8601790ba9f67121cbb1848c9f37139424383ef27013e5621b8cde9623089458895f3033a2eb45a5878717552c461128b13064a2c427c9c6dd18f228b448e4f7f81ce3dfa41cc4cd10711b0631386c10e553dfe180804d2ce10fee1fd834683ab158c0ea4f6d916e1a7c4bd801930c53d6615389730de5188621f856f0c4219ea799d759089e0fbc0144f2dabf215ea794c1f9212d3c6e93c950f01c13c0e38a871d0de939ce8c78e7323aa40f47d9910504aa40b250ec49329ce28724a6d62912993c0638386869d2b089406688c31d2a402277cc7470de93bce78d8ef29dab22d41a24ed1b06a51dc1a34e0d9c1a4032764d17b1d0d3aee05d985f1176149429a94ce8d1b4b1c3464eb38e8e1bd42cb86b523f93a8e0468ea29d5f261c70f4ea3a73a08d44da4e959c96450c816912092d340d480d902f12d23fda743d1c31cd2461c81690329cb738b47138921080e40bc0fa90ca9c1f103c2038f491f82383c8168f9a9b1f5d646c74e57a09a07d486d4e419d02413c8cb902d23c938b68c58e6d206e40b48e44e27a1aa07d481c4935aeb224d260ccc192259387e800912b1c8a40b488e4e118ab65f7a6f7c8ef1eda45ea6f4c7951d920d6c4d644958a46125215ac58312f1021604282b52a4e4c0a6e4c55b2b8936a643c89b29b2344d42274d3b81ea34ea6c7d707215d35c6913800092bb47c47ff49579cde388412b8e3e929b25344ae895725c1355e5d58b9113022ea26a6cdc72ad934ee9c696ff12f534ce11082d89a133bdc82c8c70998b07a40f580171f293306109913b2e8d13ee9a6926909f50e7e1cf8ef91e660e74796439f998245f41cf91e499830e8c1d0917699631c6c3889286994f26b43ca83551295255e540895708ba25722a5cc9f20a6152c82a4c9f8a9215142a1905698cb2e749928bd298af310465394d1192d249e99289271721311e61982df190520ee41d8ca6983b172424994b11cad26b660e89ad1d5d301e2ac94b097fb4dd41ae83511c3d26b67688c1c885b10b44d64bf99c8200025f6c1c70ed64b5a5dfd035239207d48684b879cde388412d8e0a96b33a1c708825b1c4d2c1e0cc80f503e128de8719000936740cc78981f3219d26b6b729463279d24fe2e48f2f227d13062608cc4907733446308cc527120b7a41cc4c118b232c40d0830a8fab1334bb24733905651fcb324637833a4102312d2b915aa56145cc461983ea3b52223c56f068d) (ReplayFast.packedGroup 6 0x11ec727872280d74d34bcd91ef04e6094c11280cd05aa0a7c22283091b9a4fd435f9849095a0edc26c8753091a121c7cd8349062e0c541b1842507da10d406192451e66164c03585ed0abe192415a8c9f107221e67108923203520e63f981f90f3e20e43ab8365247a398215ac8790a9640848298f4b20aa40ac7fd8301056921e60dc81f92336442c7e28f7f1d0919264d184479d5637ec1b28ebc888b09cc16a979b044a11143a984e5091a121c18a8363088e1c6c38e82b1089e314468388a4888b09cc16a979b23de089406681b121861ba41db8509118621e413982d50dd214241db84b10362114432484450e47412480781a105de1fac3f4887b10ea23cc39187072da523ceb7c8b148c93430c0d8827305aa0a7cbcd8253069243149fc86490b0259340fc896890f309cc16a86e90a120edc86181b12f3647bc11280cd10f2230e8b38425086610d4666889f9b0624bc395487984e60b5437483b70a1206c443c8445862e111243cc27308a2089444f887907aa0f7482485ab0c663cda43cd0c3036243143248878913f3c7c74d840f1e6921e65bd8dfa8e5b450474946e983624d34bcd93470e22379c6e090d6888f4d341128de72ada435a21bc079042e09cc14a8299013e0b5421b84471b9a4fd435f931f09b23eca223c299052a085c03c8437088e13945ff444785320a5410b8079086e405413980df01ba094c0668447069211ec437930a888f028404f80df01ba02342288489088e1ba42199015011a0e3c11280cd11b60ef456e83d5209216ac7a68b5c8adb15b451e46e99c9e25bc49a44478b9a10ec727896e886f09cc16a80a1013e037c06e808d04a603341dd83af07724d04223848d090e0d8c21b89b52eb205546f78e86886f0894066818b0b9a10dc0e088ef058a390473986a11196383c4dc88f328362712367c1c109471734519444785aa0ee41d793410142114406693470e5a1c543d884a303ae55e451985250a6a0c7c7ca8363088e39cc707919920a2479c8168e82888f111c26a86cf097e317a367c2f10fce49ac9e98b772e322b42251c3af07724d1c38882d526820eec0508225019a379c0c584a306c611ec49a86cf0dd216ac26a8e408dd32934513891323ea2712251c0a107720b5418f85272c9e05ca223c4d519662cb4b8c8c4e87bb30dc643982f19290f5661a8c85305e324a183ce5723c905ce43c91b280f3085c13982950532094c0b984b1060e0f74609836b085a1bc416580ad2f9201e41ea94d921890f568628a171ded01e6609836b085a1b7463c86e90de212c406f972b29fa527c22397e100f20af425183d4888f304c1b5842d2f9208940668bc7148e4dfc77b8f8b1c4e16b4ab0442da02a089406685c911863f245ae43dd860e05cc10b8273085a1bc4056855d07ba011c22180ad18f21ba43788451052a0a6414581b106e2430c640843d01760e1c92b8de90bc60d9c23d856f1b090f7636e80ad18f20b2c37486f118525caca4f83dd088731e46d28f9306cd0f76056829905160dc422197e107ba10e49b0853524a9110e14c926f0b363464244844706cd10b61838173042e09cc14a8299051610b422184ea888b10f48624443808e06c42849519087b4d34bcd81c11b064fe449780e10a5a14d43958a1f1c1110b6275850905aa037c21684e908f64fd40ae84371d450c1e0b9821704e60a5414c828b04a60c1c21e86f1059602b463c86dd2f92110c37893632189110e06680dd00865834ae5972b29fa20ec3d88133088611142578e2d10ee3cf45b781f50b5a2b2243bd75726fd10f6139843d09d65e6c129947321861c4c260834923de08942e480cd19964dfc20d8d268fab2dc41cd8eab1bf630fc75e44c1884e11345f382250b920334bab88c31df510f6021960d18525caca7e883b1c2e04cc82c88770e2251ca183c173042e09cc14a829905160334183836309821bc416580ad18f21b743ea848709c6109421e8435107647bc9a684af248e333241dc0432c1a26d23eac1b108f6227c862922d1ab60c82260c4eb04e606c423d8509085a5e6c16a84e91b9a4fd435f93f9125e1f7ca47872a885b03745279518860f0a640668ff506363f8c9ac8319091247bc00790c30a4a109421381ed199905ce10b829505320a2c26083070faa05cc1b5948317fd05ce13982cb10764d341b1834929060b2c1298225121e167487493b30ab210b432c8621065e047c0b9490fa69a520c066890f22f64c745b9d8492189243e8e18e6920662dcc849483ba906527c02195cb2c1a4c748bd94b512411f56183948304e60b2c14a82990faa20ec7f18c13235a464c60a8b09185a4b94639483b8faa0c1c13982cb042e38ec41d47d5860e520c14c939d1fc618268d692fe860f130410b8273052a0a6414582530faa0c1c487836b17ee3ecc304940c97ef4d34bcd81b1268e11ec3888d851bce14b49fc490f86920d8c487460985aa2fdc304917a921f5fe411285c9019a243c7978e6d2392425c81b8b73993e0d92487c4c91e8a46ea183c90f16e60c1a5ffcfb311b5015e02b813296e7243c13980431c2e2dca5fbcf6122f52fa6740904f06ca428a5b9c2250b923d845b984991e5e47125b9c4c91241243ebfc847b06c6243a5aed081202e0d9472c496b9b2e405a487c27305aa5caca7e8133136a05741fa88da8fab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x577c16195330086021c0a282bd03ce0d9c5a283912951079e06683431c3d04be013806b04be0a641458253019a1bec097848d090e0d2410b80dd01be079c80a8a21160e24b471983652001079eae58a11107504be0d886f501ba03d2013c02700d6097c14a82990516094c09781e7224e10f48d642df8142027c0e19127235a32fc1b485cd01f30cdc01480f91369079e0e181b12ff251cc26c8713181a079cbcd844b056b10f4bcd80cd09f62f9c72341e78962027c05083b922e60dac6098be70e4504be0978299090e0fbc16f81e70692089414a8753042e009c1c7806b04be0a2c12980cd088240541b38fb308720cbc6f0973f25363b7c15a89d88883033421bc3631c3d0fbe16f806b0613097cb4a42df83ce04bc013806b03860a6406e80df013e02840f8c0f50052121c19b8ff083cf04bc7f14157a0d60d94721412f842e009c035825f052a0a641458253044a06c4097847b02ae5a54a318d8507dd055e035828b05320a540138217025e097c12980dd014206c440181c301ea00a4024847b07ee0d2406683ef06c6405447b8b851be904be12f8225025e320486180bb02ae5ccc2969463086d055e64080bb2f3606c422896950f72122448c844f0e26145c25883b702ad04be0d8825f0386037404f80a101ea00a4097848f03e2079c1de83bb25b1079e0f88c1882af13640a28722825f5d640978488804f055c1458299052a01ac12f81e708860d241b4836b07da13ac11285c904a6033406f94fd0086572c6cf87ff0316015c2208541004e126449f8be912760c2416f8ca88613094c184444380d6097c0f38253085a4e741f6c2250b925a520abc1e728e61c4cbfc825305160a64035825f09d2055cbcd90c307da10f61a485e687db13042164157a8e61c440e1972b07da0da41b580432b9620ec0ab8441131d0fb6a3987152ff206c41f68427085b304c2164427ab96488488182bd1aa1079e14c806b042e079c213848d090e13ac1b19004884f114414a8253019a44e42758e8683cf08942e4825f03ce320486180bb017a109c061852d086f07b4763442784a60fbe0668e1e87db08942e487271d29079e11285c904be094c03c40c3868611ec1a34079819a387c800906f1c8a44b461f8349028a109c0219651015501ae14c825304e6085c03c806b0596030c0f383ed06d60fbc21b9849075a431221bd39b197e0dac18a8349269a02b41298943086e1bc419988ef1e8910de8f783f19a4e106c66543ef86920b2c12983ef06110fb69cd91ad07da6124b3443eda73609cc8d680ad0596094c06682bd07da0fbe9d9966887db25dc766856a86671b9c36d85b91a31079ea4f81e706d60eec1dc833325c62482199c34906110c1e264974e83cf4e6c1c780cd235a0c1c80a8c1303cd0c1e9cd91ad293e0eec86640c380f201ac9cd80ad042e09cc14c80c3091a121c183844306ce0f2421c90e8860f4e6c2438425091a0d248f7827304a603341b183070de231346938e2d0a8a21e40fc8446860f4e6c2468363062a121c21280ad269a47bc13982cb04a6033418386e70db643a42dc93b3075a12b421a947511de39cc7128f1d1c1e07cc86e4307878a612466641cd96e60f12061c27300d601e49cd80ad0532030c7d9844311b5030e139806b0596085ca4f807927360a6412983bb075e0ee4246848706c64af4050809f273603344908e2d1c4e030c4a1818b1e6613240c8899908421f62061c8ef0b9a26d422780fb02bd01ae03c8217052a0a64145806b01860732159c36b040f304c8d681e6839b0e3c1398253019a0b540e6901506d6304c0f391ad269a5e6ca3990c319021c4c38880bb05663b5c16241e783ce3f1c83f83651ca9079e8088fd52c5e388a0e6c27305aa5e6c1298225039a1d4c1838cbf040e46b47b584e5062e0da419b81c127ea0fbc1f6802903ce4aea103ccbf044a4d34103979b078a435c2ca871b0e3a113422591ad094a0c541f84307844a4d3416a897f040f518c2ac852b2ada1af20e6c2d5053e4d34bcd91ef019a06c4bfc9473218632041db83ab0e261c4416281c127f21604296820705660d2418b80e101c619240e68c9f060e3f4c7fb90271e76158c18187ca860f1fcc0fc879f0f8a0c1c85483651d110c1e341985d20e2419a0e6c1cd1e96106c82a41cd83f22fb48d7910b23d6429c7e2879f060601bc2a981cc85675ccc9ca4207819a081c1a4937e840f5ccc2b540c384e6089404680dd01be027c05082d501860dac60982b30ea60c1c1038f6b0946293a183cbdf235a230439142b3aff212c426c8ec107ba11c439140c384e60b54050809f01be037412983bb075e0ee49a08513018646b465f963306920da418a8335066e1b3c0468225019a341c6f78029060e232c64f8be88187094c13983b9075e0eec16a9341061e05cc11280df0a261d4c16a80dd06125d5c1918621066611044da82b30186257a199d7570646089428987530d96030e2e780c2861303349bf40c3a37e46ec5ba8cc70fca3002035c079042e09cc14a8299051610dcbcd934d00d6011c0618fb3091a121c7048367065e0b549fa84e51fbe0f2401083331b510ad615a8fc70d8e07cc1b28e34856b3f1c36383651bf1030e64080bd0176430c0d8934d2f36114411282d50dd212c426c8509087a0b1492084a10a5600a47048cfb2032) (q (ReplayFast.packedGroup 6 0x4054161407b81be03743a1822529fa044403d8fdd12f6124c781407b81be02aca7e8917026601ec0af86b5259e510c506415fa02a03340af86b3028a499c24f930a8267245ca7e972b136a04cc51081451d890446a7e972b01be03743a182252f920dc432091ab0d2a04cc4da87e302be164435a83db16c62832055c743008602ac6cf8a410c8252d48c0407980b2041c02880270442037406f829d00f2329c07a8281050626d43f182ab022202840148d8f05760c2416f8983284a32fa184d01500920e3c066815685bf121c19b848c82af05140ab95eb1f8e386a15dc3bb07721bea088c079053a0a043f182ab011a02ac021898705760dac08842bb828e114416f815d09760aea16fd015019a494c161c14526150ace5ce878716910aaea41910315e2261c80a8145056504867bc8ffe80f30a7448b983500f25f244c8912680f301e49cd945a80f30a74c1a891729fa01e480a812128b5055e0ab8ffe82430dc424483f506920aca03cc451122e2a0404680cd008602ac6cf807d02424b3c03c848b06c63aba03cd483096201e48308ad52b664dc203ccad30a622e2202cc051004e01e411082930e860b3c35a821701ba037c02c81c3055603d47ee89b512f601a4161939b013e028414387fd0b9a123cac042c380d211442e781210a4e14d40e18743011a0894b958493131e1bcc525847d08fe10ec2588e4f16224bea02cc0df01ba0b3c35a874305be5f24ace866d00b20a1c609836b0ad20b0a02cd7c9059e0234b9594fd00b204cc02189b518260dac0a3815d1aae15a44b242df859e1ad414f8743145a5b8cb29976d1b9a01ec16f939b01420a1c184859d16ea0894b14845123fd0c2680a939b071e19f40668309069211fc7b2930b02da3dc47b78bd92bd6158c024896d00510c26242962908a24a147279441110a3efc67b84330076108c4b542df859e1ad451696e32eda01ec6e686950e860894b9580590b2200ac02182df06121bc47fe975b063a11fc43788da863b5cac8028ed486131d0c6da42df859e1ad43a1867d019a520c32091ab14723b541ed8cd31c9e2ff2143c3bb1c7901e602880270442085c06e80df059e0a7435a92c5306a01e43789443290618d4a2d82df129a14e203cc29d306a0b3c35a807905be0a1c3898721257a36341dc83b30aba18ec6e94287850e18d40e089c685bf5f2416780590086304c1b58f0b058725949424079853a60d4167807928b50aee1128a81271218946b68b9a80b3583402c4079a736520c1b894fd07ea12241a48079202a58a4159c0cd2615021e03e8b5480f3010c8818059815601f4bb64051844201ac04381c3004e01e410b80dd01be03d4028809f014200a41598293247e22dc9218fdd290214bc29a86232af245cc161818b00b22ee4ae582bd087a0cfa159c027010e01ac03c805105660b7a088c995224d0146013808700d601e415980df01ba085c08882932902014427384992251044614e81110502437a159d87d2ff20a7414089b522062ee2088c36b182608942e49057085901e6013806b010e070c1128079013e028415982930d3a1a5410b80dd01be4b347ee80f5290234ec35c80292a66031c161818b1146121494a8145130e0442159c079004e01ac043829d050226d406e80df010a261c1c781e70776306203cc451004e01ac03c8987044a17245dd96232e2244b203cc987044a172403c408780d6021c89382078bce04be722835d2255021e0138225010e34cc48b85c9071e0eec0f34087804e01ac0838917010e0a3c14980dd01be60d409789c7050e1c4c3398489040e40541a480cd19be4c2a103c3b9268e516a097c07928b5021e0358917004e021c09781f1871e079e0a294a8825f40542288225019a088414e869d028a01e45dd96232e2236645f4408780d6245c01380cd2b96021c04f83b90442085c06e80df053a54ac21b8451132e289460c8667262a0aea043c0432e5653f4055807b04420a744da813308fe4e72035cd33004f009c035825f05320a2c043979b269a085c184812f2f92079c1b582b3075a0edc4a183e1181a112ca1041e7af92094c06681e7071e07c480a820683e35f24b5291ad001e1ee478641e7af924d341298225019a079c80a8c13235a109a097c06b004e021c184979b015a097c14c828b025e4e6c0f8831d06ce14dc3729500863b17041b183b712b619d492683e1089d07c69cd8fe2825f01ac0138087061202b414c828b04a60894249812f03e20acc1b38b451f66502c8bd940c856708949a68559299a30720f8c25305160a640358027015a021c184812f1fc5079e2ac831d00223072097c22509260334a418371143a2d14606847b29364054727930a81f332047598ec6810f009c035825f0532094c0668087071e4e6c04f80a101f20eec80a82b300d6070c14c8fe301ba037c0f840f98142027c9cd86fb09ba0ee46068895038612342438367144203e2043c027015a01ac12f828b04a6089409783ef2e5653f424994e725ce094410b94430586577ca99808700860af41b581e6884f424481883651ccd0fbe097806b04be10f4013806b04be04bc37d97c9015a0a6406f91ad04a603341f78c1326fd0fbe066842710ed0d0e7a18f971f5640b4705412f804e02b4035825f05320a2c1298225025e5caca7e849329ce4b9c12882172886) (ReplayFast.packedGroup 6 0x22fa213c7450c090fc695a844a861b035c4e1830c87df1c4c47a43ed86320c6c29193b087b714b4292932f13390f6653b8aa914ba27945474387936e08a21c0cf9503310df614c848881f31c84394877f241a03e21b7c69b2b8901260248ef486cb41dc7e7825720c50d0e0cf809526090ae615c8fdc866f490ca3e9426863b11d44a443158bc25b92184c36f0ee2207499542df834e1194bba42c389625c0a15dc1a500be11e439d944f26ad0ad667484e880cf019c0c293d485670b647bd42ab86fa0f049fb83d9062a1ada12ccc8b257230d2122c58d3111090e0f6890c845b49a401242078492092c00f9526835f50b4667415782ae31040d38b1e82af06bc8b641118e6a1b3207cc715222903de04a8aa481c30964aeb40578876015a06dc26b28d102f6219867481572a2454b8ac5291a29aa04fc73904590126c0a8ef31df9009604f8025042e02ac0248ddb0f7202ee13589108093009408c804901574cec012409f8232009203dc5d72bd101ae2cb81ec8093085c9a6802504c209ac7638ddb30c900a671f90fd06b643ba013ce8f13aa3a92012c02700d60094024939b0052114403d8987275101ee083959d247e05a4506402980520094110806b0092085c013898727362dd4112968523fd01e63a18f03115e2832024c029004a01ac10b8221004e0124228807906d6261c22897c9044a01ec25884e327521accace8a0d0cda167441b8bc480f7089437d855907ad01e611084512f9201e44c38451132a56741f0866d0962249a03cc217044208944c38bb517a62d449d08b9a809300a4012806b042e08849a68027044a012403c807b0b3a124c06d8917130602ac04f84e28157245c055917b132502ae35984ad09566124952409f813e0a4c61d409f8dca089414e84870506400c45085c722b232f203dcb750df612c403d898702222ed203dc225130e4ae41598f5280f3089406681b12f92520c861962708f603e4a738ffd1b0a228414189171c3d01260148025042e088401380492d2a16744c380aa809300940358029042e088401382252f92520c86180f90db23ff44508a2d30460a72012c0bd08a2009c0148221059e027c10b806b00924d34bcd80bb06d60da418a802500f201ec25884dd01ee5674336932508a5009622882cf0d6a1b9c2dc88b501c20a4c03488b7140a290c0128bae81c3114414e930d197d01ee0138029044202ec1a4806b042e012405e807b01c103de228829d01ee32fa03cc31508a21ad41e2971b00f20a7465f8245048648ac8d0838107f103862288ae12752567433684f4817702f4035802700520884167809f042e01249a6815701c202ec22889952b3a19b4988856882af114435a86e70b7217040ab81c31bfe0a746a18f0b116a4c320abc451058a07046ff829d306a3c2a070c22101762b842378baa817b03840138029044201ac05e86f102ad057e3818b3482af58a465095ad2aa205847b181f31e85038603580270052088404f8217009203841a482cf053e2dd411280cd23fe16749bf90c51a4e3134b129551309215142d083c316e2111c1b1830303f20d0cae689791fed038601380290442027c10b806b00920b3c35a8b75044a47fc2ce8c3d1a4e0734aa8984912fe1374a2d83c3145a5cc4007801f063e149c1fc91cf03f21cb204fc0270052088410b806b0092027c1a480e100f747bc066882f170e04cc650804b0ac65eac03d876f04ea217414e867d11da22f481c40e1a69a0894070859d0dce2dd48ff845106d60da42ac94b10b8e5b5c486858d20060af47b6829c81c30d248f782cf0d6a0384088845107e104465ba8349044a03348ff8b730fa903865da8b9328da4b84258971b1e09027e014806b01c21b6c373859d013e009c110821700920894b148b872aa23284088809d2871044665081332c520b3c5ba859d06ba027408841339f56472c12d9034822308944fc96690b9e28b4156829c81c3027c0138029017b088405dd6292aa2431204fc0270052088410b806b0092027c2ce80ab844a1c04a0884cd23bd027e01380290442085c03580492f36088416786b5042e089404f89952e3612c4a368c650b5a1c0204fc2cf0d6a2dd411291ff218a554403c84b12082588a03cd2bd2e36553a024d34d2f3647bc06681b12f924e6ca4183711902430c2288a39059e02ec05e8387015602fc04f83492c4e09d403c8048813f430c64080bb070e0c6404f92571c9e178a05fc4290185012606683430092043456c40ab8dba0894292973f27f231e451680bf121901ae014802700d602ac4c38221042e5a540708451040d03862ce80db96ea08948ff40ab815600a4110802700d6261c64080bd218606c4083979b01b646ac14e811106d60da418b8ed1056a61bc0704111871e03341a48eaf06c652a206dc0db30fa5fe4893829d28322f9a07bd7fb3069036e64080bd21860894228969528c6030c5128bb117225be456b40bf85060a72055c02900d60fb2050c2a92189027e33e80bf017a061cbcd80cd30fa1d3434a9175113e252a03dc82f170e012c06d4079905e2e1c02580630ed2482c4d48d2b231101665f3897680a3425c7368365206d01263ea8e2c8053009c066805100b201e411082930e86085c06e80df00f60e3cb85809f01420aec98b9015020e245c05580290092055a055c0f7122e))) (q (ReplayFast.packedGroup 6 0xb3c37c48638db252d40ca46d99a0249a4a4b94a71ace07cc69e40ef875603ba11ac66128d506564318879046a06540c482eb19b6228c67686d903e63372451c87919b607e4431489f8a8e2f7243cc8631a7235540258d9b046a0ba41728dcf06b6227c06688790cfa0a74129826b04da2e1468784231a95227e6cd8d39046a373c44f82eb0239227e6aa835b006617bc3f28099137921e602580330a8e158c1ad8f2c846b08d4046883b03f234d211ac235099a33e243bc1eb1acd218e68084cd046920ee6b08d94907310cca7948378e964d6a1c4c3892231200e025882f0d06200a417c35d13ad200e91388ec8fef10cc3fb4077860601dc9b447fd89363dca3fbd153003e5f5a3f2c35b30b1188e31188eb084210248e947e3a53e6124bfa8bea8fb33dccbfa929e8fab012c019835b137a16b4af5438987123ffa3e5cfad10c63d0a339c6731e8600bc7104787828e4a823b8c221059d1bfe37f8f008e5b4af4ace47278a7e26842c486f88a730ee405440efa40e1ffc0078011243d038e29c91a307264584396903523460e3ca5b80431b9e472c3b891bd1fea48b41a4836301c63eacb6380ef01da1c9a071ce6b2312013401881b9060626243cf87571c2e434403b875501c6109491e90948ee31cb4a5b91cb0ee2106c7d547719b9e4cea396d1a3072e470a393c9b529fd14e629c8f148a7b14d429e46cb8dda1b2a0f2c02103c906fe18281be8947063425147258a8e5da215bc711056d01ae035931e848f1d1c12344998e42126231bc1a30c6d1c8e2c792ec8d8f0894363443d899a10f2380d58728b11bf62938d308deb114446f451d8a861472367c2f725a51b36175927c8cdf094c62146258ab6399229ec53d1bd90ade38e82b68b87133499d451583ba2f52286d13d2ad50f7600a971a87070db49a542478d665dc211fc7370e62325207fc19d033e068452c40bf817e137c02494a701fe08fc1238a2c847f012405f85c10b1e070411f913509110b0681a90b92035091e107858f28861b3a11fc6c709be21243a380bf01fe08a4a53820f0e5503fe26f823e817f2e3c0c184df009211ec2e0858f038202fc31280ff1abe368c00f83f51bb644a4904912481ff368c00f83f501b7376c0b940bf817e0eb43638126817f137c42486c70452012426f86c7017e0f041b18317171e061c0c281c103c227b426f804907062e3c0c281830e8e11ec24085c1294e036c08c824701fe083c9db42478d8e0aa41238653089102fea21807d2e6a55648fc80bf06cd08fe35a80f7ae724a7c3668da28093615c02440db803e08fca988da28093012493d956d0ab2155c37480f701b60b645dc40db81b6104207bc0492ada15642ab92370b864ad420840498092060c0cd927b09620edc26f84d90a1a55b45c18c130d8e55b42ab9237294e167407b88b70cde48fc32093b7112a35146ed86570582368a07bc3dd27ba03dc04a853114b50f761ee8ec10a621212024d4a70d8e163c28a956d170615642ab8c1327aa144c408866907621364389871525da1ec4b62886f009203dc04a8a9d154e475c54f46e9ae72486a1fdc43307f51b9689a89cf09151b1ea5386c700491b662c794a727f11b3e0f698490d9b003cb6746cba94e27f430f820f1b8d1b1e10b8d5f0aae55b436395c51a991b1e32381c10aae1d0c2c786d3298a35340f6801f05265d7235fd17b13651af63a3847b148905f6398817c8d53156486346759c4e4732071c0e301d24a9c8da4673806200ec705430d835a4e4418640a38056028c8f746678cce40d42a3900c8ccf15242aa91608c931d2c964463b83ea3da2312d5a1253e40f41e2462391d63ee22e6c34f1c321656a81883c8b2337ec5bd8f148ad74634738835523a114e61cd91a28a5703dc1ee44fba276596c66044f58b7a45c40e444e7975a29d45d293fd175506fe0df94e884f71fd413d87f686b30d642a6815288531c4c38d8721085113362668d9b1aba0104a8494fa899b1c640c484cd0a2e138e1dc9724899b133427181950e4a0104246848706c6542422744e383121c644088dc3099a1c9402097d9116632fa266c29902311306a5a8126897719f445e42378dfa34aa0a7c6a9046e053a255c08f07ed129650592848947062c0c78a328943355469e8dcf15da339215cc6270571127e83a81f91d7104260848b2688871634221417d8bae16ac0be41e58a7e26dc0f2449d9482231a24cc713050625ea247d729218111d63a19180856b1d3c112801b08ea0ad42dd86eb0b6a37fa15ac475056a538c3a78811031249ec274949b0932155c349848e89335f0c9568f8505320b6215ac2250e9e19a44088183056a526c609929900910ad66d394e3044a006c2ab97cf0569123e112801b0c3a12748b4447597ce1d3c4088189044a006c23a85bb0b6a1b643008d1888eb4d6423a84e8890b30e46788c3088eb49ec23a874f29c6089494c86691022066c25890b5090a325458a8c3705e604340b54485844a4a6425880490936121458485311859121693286831e3111d6a4d8c1288a70eb49ac444d8b1628a2225c01f001e078406244478ab655ba222c5630a9200c4025857b10b608a43b69232888715641d685c68883094c48b843d8ea257da1dec669077a1bc45e744378de20edc2e4442da4a660d2214c72b0d224cbc4d240d581aa) (q (ReplayFast.packedGroup 6 0x1ac435791db0fa60044095831f08f64aea4ccc6fb278a1bca311c9990c463c847d746f7938a046426f968f0e8e26a435a86f70de60eb405f85170d76060c4da890c92f7354c4bd49a9ad1e0b3c4d449e58fe62fb24eccfc51e9607e474d49d79f7a3a5c0fc8f4693ab025454f49c7999248ba2f4c5e904512716b518900937329d45c88bad290e2e924cec747133913ee27d82288bd317a410949a9a736137cb4787470df644c43bf82290a2e061c05f8212854b052c15249a3ad1e170426f855b0e8e1bcc35a959f0a4a4e6c28b89ff030e26a44d149b5981a05ca4d4d5a11ad5268e1e2929f2189267637986b50df65a3c167444f8fa6113a4ccc6231f723ebc2038fb0932f4c840188d46932725cc1e2498f8dda253235ecebd0742425a015c02b0d791c9e0158726930300ac9944429805610a24bcc02b20e51276015849c888300ac22041af805606ba199c02b06651d46015875080f300ac03c496f80563b524b6c02b194d0ae601582b892d700ac9624969805634124afc02b1ac5021601580848d8300ac36042ad80560ab24adc02b29a9253601590aa8eb700ac3ad494b80564b324a1c02b253524fe0158ac68f1b00ac3c6493b805648ea49ac02b1cfd24be0159474925b00ac9db42b780560ada312c02b0c49249e0159360924700ac6bb491980564c0a07ac02b01e9244e0158de0921f00ac97448ff805632c247bc02b24ed23d6015928e91e700ac51848ef80563462475c02b2295237e0158a32919700ac7f9411580560452463c02b1d95230e0158d64916b00ac4f848b3805631e2457c02b1ad122960158a2e914700ac5e348a18056292243cc02b145921de01589fc90df00ac50248658056284a429c02b144520ee01589b4847300ac11c47df805622d20e5c02b03951a4601586908b1300ac2c447d3805622923e4c02b11411f0e01593da8f7b00ac43747b18056214a3d5c02b0fbd1e4601587c88efb00ac3e1472b80561eaa313c02b0c4d1ca601587908e3f00ac39541998056066222ac56908de115459747198056338237fc14d13010d4e1ae8352870300ac1c046d9816e0c3211bc41f046d1b2653a8bad17164e7c5a5463d82263dea318c1a5270d182ea2992ce8b0f069c9f84577852a12ce08c82e90965133610a8b4c89670be47bd44a1845660d2222d5c328ce087a1fdc2e9071704647bd41a183422be21bec6430c9614fa175c11905d232bc3288fae85d304340898ad88483515412042e7805610cc47f42e5882e10647d741b7869206da16dc3af2f750a8e3de8f22846f10747d74025805600920ecceed201607e48a3411189861a943f488750b5604420cbc6ff0d9106562b18236831f0d6c8e44189a7a20d9a015cd3d032a00ac2ad84a105ce0bac18f956f001e22bc0f481891a160b6c6b0418983e620ec16d8d72805737746e78ce5031234f4463802b0062063c1518355032e076417282571a3e53e46bd42e59aaa158c0e3879f0f4a1e8443288590aee0b940ca8d1f1b5a36f42bf843306f90b9625081951aaa06ec182860b0c7a21342cf96a51bad07666aa8563118e5ee43d088590aee49a41fd419785460d5469e8d550096231c01585750d020764174825b2f7201843cf920b1b42065c25090f90329065e25081950e52065c1728b03279258fc2598b3885d3076434082a30aea19f41aa8d3d1aaa012c463802b09420654394819705d20bac172838b088a4f2414e8acf1672094c030963f09671fbc411936516520c6c45187b0888b15d41728b02871712840ca8d1f1d523f0a0ecc681054615d433e8d3d031e11440188d55118e00ac250819505d20b9402f829d04a6071c3cf920b1a563684091810d23f60e2c0ec8f7705ce0bac43b438b85ce0b94608822515150a8e69e818f08a200c46aa804b118e0a8c36c81c685470ba4172825304b6095ca4e82e51aaa012c2b1803109420b9c17582370af6111442d85ef0eda26f4b168065034a048c09f877d0f021f4c3ee87eb04fa0bbc38382a31815063e6aa856305d20b946e191a906ba1a0c3188253053906261c58ce509420654a5584cd00561c7c38c8189031e3fd42c386f3095a21e46968d290d8a322428b84b3191d21e66aa804b1a7a231c12d97b90db32e143d080cd10b2353c1fdc5ef29290e2e69e88c700560e2c6e1835d19c90e2e2508195295613346aa856303763fd42c383fb1a5237ac6758db72f720d5418185830f3e0e2c426860b1bc90fee250819529560b9c17583fb293e1b621fdc58706aa0fea2c3c4a1032a0ebc18d43fb8716101c6de438b8e3e063c0ca84a11fea12b43948197063e36b43d885230a4e0fea015cd3d116621e40ca84a10e521c643028453032a011468f87190e521814a5388c7005635540dd88c31af6095407381c70f520e2c2b188cb19de338c66e860d0606161c3ce48cb9aaa06ec6ee8d671b62183403b438b832a010c1c548c78a92531a461c1950086004417382e90492097c41d48b390f216747e148af832a010c00782e705d607e40fa81e919e9228e0ca871903120eac28b437d89420df243cc195008649a4a4a40778b0e01da431c30300de346a36ccced03ea3372250c34910c61b641299497019a128236cc86305ca1b6416c8d868db30ba4172829d0e3e0b9c36c82cf14191b6636c81950e3e0b9c38c82e5296e) (ReplayFast.packedGroup 6 0x1812041c08302c21d2c34985890d36155c112801b0c7e26c4475416181060a6411c4083a96a18043a582250106189c14c829328020932041c299044a088c054838f0b7e0b644b984412951010615c8916802705846d7804102fe36740098083064f010c13cc363275d010667380410106371469f8dd10d360d6c2058d21081a36fc30e843307ee35f412a8fc7071e107c6e587f729c236cc13c8dd882ff3714020c041083236740208013010652dc20a8dca808334840bf80130082020ca848d9d296e372c1fe8dbe82ff05fc690950b002509e64dd880f134505fe1ff8dbe82eb0b34945416199ce37440b08d9d06521d5c42b87f5100a1dbc026834f00661c340ba817f0e0a362c03182790e4905860b080830ab655bc00941618692004c02180830ab6339c1ca94b5242a47b44008dd9071e0dcc6d940fb8aae1b7c2dc87df0a7d004e009840b1a41004e6818327002603ec20c8dc481f70e146ec8dd1069a36bc04181611b7e340c00983a10a9a187418784f109da20e421980fb29be25146d983c312aa326c1a485090a16230a1a6cd03002600e41a68374870b37440b08dbf1a060c9c00985470106340c1c28db312aa0d6c673438587621634ae4801f3085058620680139a06020c00983491b3a384469081611b96526c1c244538dd61a4485a439b8dd61722009c40b1a0636746908013064f05846e5401380260edc1c240138106156c69084f3242a0c9cbf8801100263714673813b080636fc30e80ef1c7253cc6d984ff07366014a5996931f1a297a1cdc08309e613b42758c970dd60e6c6ec43278106339c2ad97f71a7e37446d78327100a1ea49908d150d36571451b440b823209bc041437390260dca1cac4f309e25eb2041c0831bbe340c1ca840b1b7e114c6ce84231389114e6ef80831a060e5402183b9063634fc6e8849b08a6348224dc4f3083637141b18ce71b5e54a4bdc440b8816103c6ce84e31a410e561ca8dca88a7020c2e18d02872b377c0418d030842170c690408381060e166ec81f91a7d0dd64ea89a88107377c4e3839506ea36742a883491a0625546d98083076210746e5408393fa0d242058dbf0aa225546d9858d0846348420e8dcb0936246c3fb838501064a0c2494375872a0d244e38ddf08a60d8c6818dd119ce36bc193880510021ea440983752aca3484bdc8d3e86eb0e3c1d683751b65114e6ef8dc508a60edc2098dca88a737146ef841b2aca34821cac9ed1b3a377c20e8dcb13e234844fc8a0b1bbe15442058955140a36fc1ca89351422524c21997d5246d0e566ef855113f2282c2058dbf12aa0e54502845309e613b449a85c909261bc495a94930f9a325cbad8aac926b180c3008935142337441a68dae9417271c6814a0593da377c6ce89fd882e37124fcc4531b6527c64f68ddf084636724f6c9c70ab2340c4f6949b1b9527b6bef81611a41114e4e38ddf1a0627b42298d9c93db27b420e8dcb0de236224f6c9ed1b960ec4a7184230816348448d8dbe93db36240b08dbb1a4127569188326938f52d46ce8ddf0816108c6df89c5aa1634824dac225076a02a24d4c54d19f90ca627984f1009a0d3c19449a387260dca4c9d34d011525ce16c8144827b017c318939902791f6e11786a30fb51af635e907a8b635c445db85b117b50fceac883f29203393c6c090d28fc73ebca3d96aa8eb34c9c4854727816e249237bc06921d91aee2cb869087eb16ac82f43dd88f651ca08bc7e31d8d03ce07989a32736006c26f87470d7616fc28b818307ba0c5cc49913124ea24043ac868f022e047caaf83f487bb1aec079874709be4ebc00785bf088e0f1428b818313464e6c00d890113fe439c2ee85db0eb2056c1ee868e8d77615c079869b0d76111c9d78489001e004437b864304da03cc4d1939b0036137c3a38517030606140c38727138e25cc2dc83ad1b2240f471c497389be1d1c10289930df11c9e21c84330e4e047c3ef833b12e623fc1e246f781e61aec34d848913460dbcb47820a8d7703cc4d1836f0d364e6c00d968f171e061435d932f1d22589a35dc36301e6268c1b784df273609b435d80bf0fc60fd235dd39b134603cc3218b8f030e5a3c224c01b045226dc6b5411781e65a3c08b9297059d0fd618b9213078904ae94f83c4822f03cc4d193af3126194a079c4df0dee4e6cb4787470a2e061c07983ad0df6567c165929f138a35aa079c4df01e61d1c28b8183030a268c28886f7273604ac02294ed2fbe045c1e289c531263824224412b89be05cc079c9a90e8e04ac2df83ad0d7603cc26f851107ea268c23d97df077602fc4ea89b51d2527563a384df025614441d686bb01e60fd423d89a32fbe0eec4f68e8a93531d1c09583ad0d7603cc26f851107ea10cc23d89a32fbe1bdc21283bb04a64e6c4d489f1058212fc4ea49f189be16fc05f89b50e8e137c28b8183030e16fc05f808b2736028c7d78553038e1e7c3ab8e0b1f5652647cb49a98e8e04ac2df83ad0d7603cc26f851107ea268c23d97df077602fc4d489b51f5126a63a384df025614441d686bb01e60fd423d89a32fbe27b47a440f3825603cc4d48f4313db137c81c8421206526a626f83bb0b7e02fc4d489b5936a344478c49b583e626cc21090d493530eec2df80bf0d5f3a4c0f98f628257268c9cd801b09be1d1c15386f32b3e)))) (q (q (ReplayFast.packedGroup 6 0x144e4b589188083094c02044a985fa1d4a1f6c0a90086485401243ad86aa3eaa03bc1bd00ed0ce61b19359062b0ce418a91b706c6360219cc36308660fb218ac363273a360418c8523063600341a284331e1e07e481742c5916613aa155c15714324eec9b58b6d1fd1022e1558b8300360da41b5927b01165ec43a78601076e559c429856f058a16d49008cb70de221bc463829c858b0da493d8b8306d6022cbd883b70a32061c300874f10a61aa4bf194b90e36060cab383491bce0b14c3194e50bcd0b1690e836a811749ec155822901160c540798ece81170aac221927b0452006c1d68339086e144428994b50e261c443a38183030e1724ab6946305aa259c0458317286a0b146069172875b0aac1cd85c92ada48dc28a439b8e8e1bac28843398556006c2b8874d203e190491f87df0b1e50d2155d7c906d65fe41db8bce84231d1c2e442038b920e6c37882108197180430181270b6e0eec1d683b7062e156400d85510556262c29f8515040659ac38d84f5067212a4491801f019606d438c45518c02180c09385b707760edc2ac801b0aa20b6416a825f053217842f693b51c0214522f6c53b197e121c7f345e198a244d43ae458d925a1eac7f54551824e15061dd89108a2b049c1db84ff276a060c1dd97b106c6006c28a871b09e914564248de7122113fe09383b710925c0c2ac92372ada5114a82857109e711240c68de689e30a5408c42db80860b6a255c0311cd9090ea0092130189062e3a586050bb620dca91836b06d23f3490a855b1356003400787f90c92187cc30818b048512964c6897487433a4c7c483a11f59093e36f871e82530aa4ad08e9d0a6a093cb0f8011025220ec909446d8596283a0b5c4d702d65742231c69306e618fc32289b6807300e4019803f1be5118648886c72d2910368d891c1081e3e9a1edcb1d10422c6a19bc1252cfd0a9636a86e10e3d0a062d581a115f21354134d043275908ae11582a4849b1a6c01241978e62093443d81970d0e223c38595e4849b1cc4435888d0bed086e086811315ad0796228836a83bb0dcc96a88a083871c6c336896e82c311b45fd411f8a9e262436287a281fb11845348463157103d612f88f8814300c45b040858fa6248c21a86b70e3d0166110826300320164050829d050203f406f80dd010a03d48f995c5254a15042ab80cd071238cc08f8f9f0faa3f2a08fcf7b081a44ca07ec2630142187cab980192d29028613180190c3e1a4c3a182930141016613180190c3e37243a1869300b202861269453003e252a042c0df01ba021441d40598526372200cc0a100b20dac02c80a10c3e099cb0f86ef0dda070c2ad81e50ca603f4af0824d24860cdcc308011003e006490a883b078a13c41b989cf0cd649241b440fd84ce187c149865280b3016414986ed0142187c133961f2bc2529415480fd023e05844bb411f907625da07ec6ef00b2099c921861f0c8a0934008831f04d2077202cc26700b25294164829c80b30164141837280b31bb410d81e502c203f4050861f04ce587c377824b0a4a0fdc08f8059049e007c27883c710fa0b3c0f795a3048225da02cc2a900b1086e37180fd01421bbc37682212e8a3c2c30f82672c3e0a0441d955112ed03f605082670dde1b8c37686d70c3e070c33c922b283a0dcc07e92530fbe0f6c1fc934107a6086c11282170bd9086e33c837301425074133922b24a61bbc30f80fd07f24d041e986d70dc6228c00b91950dda194c2ad81610791028637786e301424d1caf780a1094a187c133961f04360a0441d421b81421b8c3779347044a129430f8267038612ac127988f0022007c00c84f30312086c37786e30dda121c1ed867922b20dca10dc21b059d13ce37786e30dda1b5c3e089cd09e635241e2921489570aa437690c48143099c90886ed02c20282252c267294a0b24a5143878872249a125c61f04ce194a0f2c16104ce1bbc30f81c30ab60794127824b311e004400f8653242a13cc1e241e58ab6187c13381c303ca26c42ad97c50ca5079630f82670ab607941b986930ca5079630f82c90ab6070c1c3416184ce1b8c36b861f09fe0b24a00824d02c208a433b84a50ab60794b9a44a584ce13fca0091f305920584154822922765564054808d0dde1b8c36b822b077e01fc2a888a30a2a14441a584ab011e129228ac62d08a2393c28a89b88aa30dac30f8267049a587c37786e306ce0ab441c811f2b7d058630f826709fe5004aac80a905920234b0f86ef0dc61b5c0e1862d0bde05847cc83730b9e17844d885df0ab647cc1df807f21ce028c08f855106ce20e41b54551871e08ac4518e4f0956114428a8a8115ae2d2c53a8b912b2e1cec08691fb221a61640528f868a2b1454089825c8a2b1f443e7878f0f061facb01978d15ed129625281130a2913fe30f82672802093a279c6e30dae1f044e6927e89e3187c0e192f92b7e156c4e041e9841a07a2276d2032e41138e5a58bab14ea53045d6449b844a006c4d84191840206444db4441841e5bea009c0130fb50b4e00982d28817004c9f543ff80261e620c0c01303010ff60098764872b004c3cb438580261c3a1bac01310a10dce37186d70e3d09ee2b1827a869f03c424c434d8ae21232194c55730050ae6492817921e105fe26484d5191d0586041874b044a006c31f86451362) (q (ReplayFast.packedGroup 6 0x4cfc3f387dd0fd621ec3a3814b161202240b194832d262c8c4958aeb0cf21c7c45986a10d6a09cc1158af282c702b458d857715f2062c590933f0fde202c3f5882b0e8e052ca39837109122c741ed88e115d61a843e0414b83162c842bb8af90e7e052c3a3933f0fd61fbc415878f1016058c0d897c907ba0dc428b845116362c742588887029a20844418ad91ada2bac579808d269a59d20b1c57715f2062c590933f0fde0684044873f14ba02a404a878f124a4d7478c81790842058a0a5c14b046102262bb8af90112191c0fd80890c8e0a4421f8b2303162c842bb8af90c5a0eb221fc57715f2062c59087470e7e1144247947316321c9c52e43ada67e1fac43d821f05162baa148c57715f2062c590933f0fda21b43f5887b0112191c591862d0e7e2c240b085750d0a1c2caf34277a93e3f2a044c57715f2062c5908ad904ee4cfc3f7878f034218b447d811905d250f47bd8b1d0dde006416793411b9a612404487ad0b3223442fb837316461964a88848f02c109de2bb8af9163e0bdc3f788470462052c5848277129108c62bb8af903f72c7c65492e08297052c8d58b1f099208849928af88297052c57986b50e86062c5908a5d046207ec1d682470de634bc58e84b115f2053421f42318c8e04641748f7b0c8e0ba408c86ef0521052e0a582308523297405480951d321324b818b1e83f7062c52e823115e62c8458f874305220b2c1649335096207ec27f429183f611d2118cb1f09920a7c0c58b2111f64cd452e823107f6243c14b92b325722be2118c771163e23ec166890f15f24acc970414b875a08c41238b1d23565e1452e814b03162c8425f829115b20a5c57c843f8e7e43c2148ceef15d60a443818af88463191c08c82e91ef61bbcb8141fb810a049a0c5c22315f2062c58f8741044a297417b87ef108e51bc0c58ca908a2062c58f8af905ee1fbc42384b703f62be40c58b1f0e82089452e81ab11f610fc1188504887f19b4c45874b13a201a432289b10e3d08c62678b2483f7062c58f8af9161209dc970418b8316089452e821921ed062e0c58b0903f627fc1188c13087e393a118c74f0c0a27fcbf888b70c8210fc86c418b8e9e2be447d83ad09025c0c93a86f72a4618142588b250c5a17742ed8231106a1a9c1b5818b15e6156c45c443f8e9611f4bd7877c83f7020c0428b090e960864b438e4f110a07cc0fd814525821ee400b88ae875b120404541ff812a07fa0e1c1c30d3d0ca69758eb882e30be47b040ed98561bc437688ef0183248c0b9408581824d6410c85590ffe003c3dc8011295a55942f781710c06180404285b5125e248c0768173065214da076c6f1122102160609359043215643ff800f0f7252b430186010b96538c6d3858b0b120214076887909d611ec33d828b0557224c48840ed811613aa042c0c10c064d642ac85cb0b12162ca7186a904321ffc00787b9010a022c1b480ed094e10fcb3540eda95a12d44d940858182180c2ac8da729c61ffc00895650bde05c430080ed010a05ca101c3ad1f2d03062ac83190ab24bdc229808b04060aac00d855929ce11342218493180e14cc2bb8449023a063406084ad13f61afa299c20305565ecc29b42038ab25b5ca7385c908a60aac60387c90632080c33685770a660da2229c5c90556006c2ac94e7089a110c24996d707da301c2bb844910f206340c3870d08a612b435f470d8e8e145c229c20326b10aae2ac8bcf09265b5c2e3858b05560fb4ab280250dda114c29b42ab979e5f2422185592dae0af410b82210b3a009447a86ed0d260aac89340218042007c00789bf13251c1603e97348d6f37dc70d81f91c951a1e9d987b91b8e1ad400f897a8cef154c2a791cc8cd7156c1b74649aace02ea313c2f5256215ba2fbc7430dae1914a62454d805a00dc71040398072336470e802d1d4d05a63a181690e3d14f630e8d5889ff266416c44f5847237fa254cc8f257230e219ac1ab06690076092801c87ff31c49b68c6e87e30d6c019854d0f5e482c3fd8857062616b46a743358e6a5b348a642b18b7e1ffa127c37f25dd08b6133861f0032195210ec35d1005064e1ae88ec82370ffc3df820881db1a6c85a40cb8da6093a05dc0bb045a189c07680cb024e1564b72944509fe0da443c84868197049c0228ddb0d52626408d82190f72032a08dcfef043a0bec3ad40ed845a049c31380bb0bee01142ac801b01da16dc3008603226a046c3d884f4823706140c9897881db049c07680450ab21aa400d956d09fe3cc496e84a90562244a05dc22d024e189c2fb80450ab21aa400d836301da02ec58683350236622c336956d246e3cc41f8411b8116046c30184a88237049c07680450ab2006c08d85b70b120ac633c857104d654da08dd1350a7e376c29e40ed84de08e205dc0bb0c4e19242db822d024e1aa446a860306c6022c02285590036088c10c8cc520461f7c15880ed0532508205dc649045a049c31386030ab201142fb83630b6e088c00d80bb01db08e440a811b1bfe03b4a2b4649845a049c2ac956d28c65b9427885328c4f08b4ab281268bef1304116c5c3044a08b4137931a8bdb1944b508fae8bbf00fc702403b807a00ecb05423195f22c941188b1c8adf1cec39a8cd68aa32cfc648805f1581148e07882612891146612f92428a2b27fc2ef97af0e55) (ReplayFast.packedGroup 6 0x12438a871d041e03fc0648dbb04be558c6f3829f0306056428b80a30762079a024c229024e04c414c82530042041c2ce80ff009203246dd825f2ac60a7c22580a30762079c288851711b612240c38435035e35aa0f3c4b109b2079c807899b27565f720f3cc89162e32546558c38819304c412981f1020d012611480c928c6049c098829904a648dc083838f0e261c440f384d90a12304c0248213031a5ccc6f3967917ce444a0f3c711045204c41299237020e0e3c1a581e71b76104446d850f2c9e0e041068de687634054150d441110a51ec150802886970b540f340c982620a64093834b0912518c1d88e4f0872588411494892d2203242f5844b028a28d40d7850f03310ec60988299024e0d2c244810704a60e3c11491f928960ec42198e7511b63f1c6a28a068697041c02494888263049c08c82d91ef6051410d4021824e041c1c7828b0526008409881452d56446c8a289411c9a41dc108c27b107904c6010821102620a2c08387470b82137c1a087cd023251dc60688da8043084433c828b0036041c1a585c103460b3c00d811d041e00821a5c28b05b10846149828b024e122426281070526049c2448049042213ec1a542118526049c5f38489051608448728a8117222b5c8fa8ba684230a4c0938489051604648594107820e08442a08559089908462c381070b921bc436d85410ab2155c293811d0bd608443208d451206356446d4211820e17243a386f10ab2049c2a08587023a145c0cd82010b9e08442ab85330b3a3514244842511b610cc727858b09a652f22c5cc751fd230b22c3c1070b921bc410885570ab2049c47986951a8a122421a88da8a83041c2ab8024820f041c2a085c90e8e1bac9a34541804a041a249c08b090215c2083c587020e11360938540820f161c08394e7089a5b5c24985c926b2022c240857106c600ac14581888b0f172424994b10e8e1bc4a4188490a2e061c2244541815205149f9453384420a3c14a85410a6606cc11182f9042a124c49f88988adf23bc2444533853614cc2a08295051e088411182fb05f20854249893f0c1619bc4ca814509c515062998295053608842df968f05f2085424691ad0a82304c27145418232260a299c2f90e924d641db82950efe16e4a5585590442006c48882150d0d14be34d88ca8a0b049cab285bf017513fe17d81b489ef156497944eb91fe2282267c54102890846bd882110a2112de36185ec896b11647d3405780ae0662256d473268e345401244a788fa5f4a251ce4522560d74893448fa986049a1bec4bf17950af64cf8228851b16ec2da89cf11e508ae17c91f68293133c0a44157821a055a080c14d020107ee0d390132a1904b60968aa7044207ea096c1fb191e11dc1118c932e42212c3f8812c83f7323c58b9601187104b6a2f8c39042a53045b54127802a049a08ac59709ed03e626c8510815b473414681f90c31005600a8024804308ac0c84015822a1bb408386eb2906155c11280cd002a1a6c01094e70b8e124c056836307da4cbc9a6825313a63b22056c1150dda089401082450dd603e415e88f50aae171c00a869b0d8e016436f836703f6251c768972b1221008600a869b022a1bb408386eb2906016436986df0aae16e405684870442082a00ac1150dda041c02c86d30dbe155c363822506d20dac3ef8443091e16e41dd8317002a0df44d28221004204b414e448f86d608942218369022a1baca4186ed01f20af43768221044a23d44a386eb01f21b4c45085570b8e1b1c02c848f051652d431097d12a25123e97a8291053a48ac768972b1e1a28dc4c840ad815a23bc24341158aae089424781070946518c91b81150c99128e112931a891f0894136931a8683041ca0a433f867e0d0429797b488eb135c500445382461f8410f858704fe3f84ada418b813a062a21fc38f0152307a1fad343167d05f65338a6b14ae05f452843dd840a09b412343dbaba2381c9a543ad80fa06ba095c2250106130424440f781ee04aa1b8d50704e50a8e3a282a28543071c15080e0866f0ee41f6433388b20cda15fc0330fc907a639f856e810302040f440a1807e028215ac1a72a190a462ad868e8503060c251416182c2178a015c481005508c604582b4845714bc37e41fb8a6a256a0d8c2ed0d9d068e2e08332834306847e08f91080a3ed20d0d595083e628a0cbc98104e5062e04a8a7682cf16a4268826882cb04647d44149857e4ef40bc81491081058e984947082af210c42087810f1204fc0bb816482035744a0285fe8113040458f8089164a133c0b18167020215dc0ab8b1f03162c8482f85d7042e2b2a0b3c089164a062c2d58b2082c7062c0448101163e2c94590938314b9052e0d184cf0b560fd438490f482030224592810102962c24c15808905d60a540448b25164618cc26a818b16422be42d5899a8297052c14d818b16422c8c2ba8089164a18cc2d5819682970224592810183160a04590408982962c242bb8af903162c8404488dd163d02260448101096212fc58e82470b3a520c0c58b210aee2be499f87e90f6e1cfc52e965f03fe24942e781d7015e35aa080c57715f2062c590933f0fde040452e809526b90406080814d06e22c72080c57715f2062c590933f0fde1e3c0d087472522059c56c810102c61144a394163815a15dc57c818b1642))) (q (ReplayFast.packedGroup 6 0x2fa024c069002a02ec114820101e204c402481331e86074c211900c83a752ac21b8962826701240108015017608a410080f102623f4c81a8e211b42482c42b819300d209ac9428ea91109012600a80bb04520804078813100d201240998e0b1bc639a420e8ea91ca104ce00a80bb009208a410080f1026201a409984211cd104ce21b84231ca1012600a80bb0452080407881310aa601a401881c70f3e482c02481331f5610848e1843708460562099c015017608a410080f10262154c01881c70f3e482c02490950096074c2af81cf04ea01a400d826b087a378c78a91c303e6107486891610b1e083c2ac8865053901260788015017608a410081310aa600c40e387a70ff61e7c3e2920b00d2368415b90650266083c11b80491eae378c8498ea9087a0564bc78ebc8093106c472909104ea012436d88a4846f008400a80bb0452080407881310aa600c40e3879f24163684034826b1eae106c7f19090826703c400a80bb0452080409885530062071c3cf920b1b4201a482e813304d607cc75e94ab046d04ce0108015017608a41008da102650ade0788021002a02ec11482010262154c01881c70f3e482c6d0806904be0b94099d48920ba07cc6d0859d1d7a139ca55835b02b104c684c903923964d9c73740f1802a02ec034822904a604c41728201056e04cc12d80f11c1638dc21e81f31bf504ce84c91cb1cde43546d081f30f5e3c643fd813285cb0aa419d8da3003e1262099d4ab015245941c78d8a81e30adc0988253002a02ec114806904b604cc7ab843d01e23af424c833b03e64172099c2b70262005405d8229040201a40998da105ca482c42b81928267094c099843d01e23c5424c81f306764342172c2b704b6005405d82290402158c6d0920b10ae18e4a7582e522ba3aa47d342e58262094c172833f194252ac7c4433f887a148c77842e5802a02ec1148069011a07cc17280f10a461264834833b841e23ccaaa42e5802a006c0108f891ec615642c7820f2ada1b9447942b7802a02ec114820100d240e47e990351c4236849058857056e18e447642b7910a1564a5584372fbe2582122c433067d064e34181928263094c00a80bb045208040349629087a378c754811512ae094c33392d102620adc12b802904890ade84c93792395091687e906521f609ecbc74131a072107481941159e3228ec75541078a46261a034c0bb002a01a42218021045247e4a5585591222301c10787232ada0edc1f08107224e04c443c878d036a045445a4131802a00841a6410780d2156405d80152ada163c0108229020e006c22886cd132a5f7c4c3410780420a648d681f1224d01a60a28131020e0a640108069048a0e3c8d689110f5a1234925424584a652a2098c10704a60054034925f026219a421f94a8846f02ec00a82530452080480a867303e208440e3879f043a482c0ac421d85ca4bfa108d0311c423d0c81c9035043a3f4a0f8c0211fc505668b0907b1b423942098c0211fc6304a083c021002a01a42ce8107011a10f44c3814509cd041e0108015017601a480a8229020e17244888145041e1eb405f8c1f07321f244539025069e261a083c38f017640540a280bf9c8a44ac8378211221d01a600a802100d20a4c1a68069052600848d6912680d3005405d8229291247e40108069017e1f641c78107182652a2083c4511fc6051494240bf802a02eca448069004202fc15b8015017608a410780211fc6229205fcc13017e0a641308608817f490c2b288a680d3005405d8229041e0084129902524860adc4528987224e195c37a8069246d02ee010829b091a0a6c01091ad017e0be405d8559026214cc2e4956d099d02fe10a82f9052a0a3c14d8015004202fc08381310a6648dc2bc413185f6085417c80bb29560a54147931b1e1a1b2c49f410780420a6c8d640bb852a0a3c14d801500420be410a8c13017614cc91b80bf235a15e205fc99509c502ee14d80bb1826085417c8295051e005498d92710b7202fc1da80c9b092244205fc3c1280210f44be96e7146e1b2205dc0150b9215dc29986eb048a10fa024d2d51149005601280bb002a0124136829904a652ac0108145017e0e3ca5440bf84a600545e782451fda1bac1c891ad222502ee0128557263602ec27588770ca502ee012804926361bb411087511ef600845ba859d0b9e61d47f495b2814705a414e4049804a1b1c02486ed1221008608380212736012602480248043041c05180f3024e137cb4780210dda155c1cd8b8f0d36060c0c3836f09124aac37480bb0c86082a05dc5570891028e01080498aae4c6c91b82990c9900860248493020e008407983b7109248dc2ac956d288a13ca024c10700420edc42480f307761564ab6923700920c7c008817307f23d8429b40498ab202ecbef4021824e008414d82950a660124b55811904363eba024c1070042503c010927b024e14cc278829b09120a540248e4f288210ccb508ca5012a29aa024c295053604343f14021824e041c1c780210b82137cc2b8b8f0306061c05f8049171e061cc2b84df0e8e04646ed8d450b860a641a087cd09120cecc0c4049824e236ca448d6b0892405445591230c52393c486825305321224212804909c202840e3879f0eae3df48414049846e3f1cbc990508043049c098829904a60084083859d0452) (q (ReplayFast.packedGroup 6 0x29a045c4f908a90216086972c8107280411940478baa498c9a8403b80763cfa01cc33d24de4442014c5d70e6e17f2013c289032d008622d92e0803f1acc0ba4015804e00a437880a31bc6011c00f801501064bfa00ac015003e011c609802700521bc40938223044a167407f82d905320a2c0f3802700521bc400a8223008e0b64129801f18260ef401c8127044a17bc11892990041011e0138029002a088c02382991471011e00f81270912007c00a8029004e345480a83bd0072378c37882190c02180c11185ef0116094c12f80471b06021414f8dcd0d7213a40e480bd0542445a042c02700521bc4ab140478052007c00a82230c06180401386f101160a2c1298d15077a00e46f185ef03961f0c1c384351c9e445a014c027002a007c09386010c06089400d8047010a00a42da85bb0db615ba045c29d05a20ab4c1a4029810a011c0138015003e049c3008603044617bc244898f05b23514ab1825304be0a7c80a808b0142071c3cf87c50176510401480e128f502ee0e387a110b22b9446d92eb29ea10cc83c9087083a422a045cd411e9e1382042c027002a1804111822500360a6414682d8808f0054bd880470107005400f8c13004e049c3008225003646b42b4828d01465f0a023c015044a011c04185bf0151020e0238015004e089474f801f01461042023c0150446086400f812718265ec48c98eb127b259a2013c015003e049c11285ef010616fc0548039010a4a640138253008d009e00a80830b7e089400f8127010a4a6405480390b7616d4300801b0bde02ec08c80268107007c0a280150106089408c825329da007c01c80150bde011c04e94a8810b007c0a240838106021400a8219019102164da801481070054112801f010a049c30086030bde05147bd803b0116020c4a68015044a17bc00f8127010a05147bd803b011602a4301912902fe5ec428b812b030a401400a85bd0b6e089400d91350c02180c3d88afa811710fc1e092990112042c0234085803e005411285ef0cd200e40a28ee1225641bc887809d30b1009e0138046803f03042c78559010a0054112801b0c02180c04594b9003e13dc10c81eb28761634051864902e5030600a82252f66007c48840a3802a1804301823905322532045c01f002a0894bd985b50196003cc488910803f005411280a32b1a02142ac82190c02180c00d808b0b1e1ee40f585e1001e007c06584f70181032e2ac82b10029022e00a82250146156430086030036022c2df85b50ffe0044076408b810a005411297b30ab2180430182230036558c0b880cb136614ec045851706c6060c85f89ee81970edc27440a3810a00546f18504810b005411297b30ab21804301822326b2526c18f97df0b7e16dc007801131220214bd885170a5e060c0518910817f096c97540a3aac605c46f386b907f205ca042c01526b216dc2ac831f001e62442df949b044a5ecc04280bf014646b478681710a763f9a05fc0150b7e088c7f182d9099d021600a93590b6e156418f800f312216fca4d82252f66088c0bf80851fc60b647734085802a4d642df817f044616dc2ac831f001e6244a4d82252f6617bc2ce80a3010a46b47b0913681470054301822500360a6427a408581fe2304295808523ba42747928e77208a12a42a4802d27ba39248ab92ea810b2f8c0428477025a4eac6414085962e4eac587404987b65e1c24893aa808f3a941948ee880433c9c75692eb1d7d005600a8047024e156404294b10b8e028c08e85e5031a012476788f305f2008448684990022123a051c047002a130402381270ab20f5c042c047024e0edc1dd8085014614da05dc9a50195028e0108118810b011c09383170092008400a85590dda1b6c08e82f9010a15fc0518721032255fc31540a380921b6c37385b9008e049c0108559002a006c6a980a2810b00540238127088600841db804905f202fc08e86e70dda16e42ac801b010a083c05d40bfa6820b3a042c047024e005408e80490dda0eec1db8084817716340b94085840226cc042817308423034b148130810b1abc7a140498042011c09385590b9255b41dd82aa8043011c09380150ab2008414c8295051601242e49463246e55b42e296e50ea61924a8283170b1215c433d825f057a10d431083688093011c093808506c60a6400a80490ae209ac21b829504a60d241148201026202ec21294bd08423d5cb418f968177021414c8021090d021614c8047002a01242b8826b024e52d4010829504a647bc1148211040204c42a981c70f3e482c0348cbf008e008400a82950452080402482990ae209ac093821104a652d48f781310aa6071c3cf920b00d20b2cb48850300361674b1a96331fd2173c2ea81a302124cb40424069a12246f46d08e668093008400a8047052a0a64093855911fe09b436f86432f66012465f8487224d012600d8229122206442c788ee808f012402394ab1c22526c034826d0a6d01a6023804929363844a55931b0dda14da023c0470092304c34d80210919011e02480bb002a011c33380a9071e01a498d86ed017d01a602482990042005405d82290cce080447f801b03e254141c7864301f646b48c28e67212217348ae4047802a02ec114804900d20a64136826f04c6011c29b85570dd652ccab696e5133d01a605d804926361bb4770809d0cce) (ReplayFast.packedGroup 6 0x48c10082d310b63834c2480e50ec201cc7f24197857e3f4a093d033024e107c0844127a066049c00a855b032e187424d97fc832f40cc204902e824f00fc01b8015025a08942f79039032e042416d8127204d065e20e9038824f1b142c183970b66218442c81059a9e3f4a01fc01513fe08941a482c11c4222141ad835d05b6072c8188f431fea40cc204902f086655bc2938d58806f005481b803f021200dc08240bf84aa096c87f866b239900de00a803f017e0d240e58fad006e39b42a48127212d02fe00a80371cda15241129097017e065a01bc015237e099c7368065006e152411285ef212e09ec0cbcfad1a8a065a133c015237e39b400a835d006215242f7909725d609ec12982b6807f152400a82a304ce00fc00a85ef237e0d5c84b92eb04a6106415bc43d1f590a8e151835b1cd90a8e00a909704ce00fc2f792eb04a610f473680bf1f59049e00a802f0bde158c05f83492c9a0d6c0848337088e47148e6825b080e0a8c8db867d01da10ccbd78482817f005401785ef25d63e8405f825304ea473489682f9294504160dc80150bde019410c90c52d2a05d401681f9309235147d691a5060601bc0a88c4d009604b413d91bf024e073418a964d22de3924975810510ad09ee1ae813b1c91049e00a8c4d025a05d403282192d2a05440258563218a61240fc91a5060635147d6802d03723454693825b13121e7c9058127081e34ac87f91b704ea1462133c219002a17bc03290c5189a03c40fc9849212e497415f412d8a9204b20a8cf291fa504e61ab8e5e80cb005409c8035061e0194862984924ae0f0c0444139840200d46fd80151e2e3c5475e811587e23682032cee100ca351408a4065806a0c3cb438dfb02fe09b478a80151e2e3aac2aa80650cfa0be475e827b053a362c13a85ad1f41045678c803508463a4a032c0651e2200d415b8e93022a108c78c4115802a5a5434d80151d5609b45408255022a3b62032c0651e3237ec09d8e93002a6044b4a4065882e00d615b8e9300ca3c6401a841b1e21019600a80652d29045600c826721890196778855b056e3a4c01a8f11080610547878f130c3a1bbc1368654806b00d46ae8eab1de23a4c01a8dfb1e2a156c1b78ed904aa01940258ebc806b3aac7788f15006a045412997bd1941045678a8151006b3c6409c8115006a3a4c15bcd4502fd054678c8f1502723bc401a85231d2504e61a481cb1d2626243cf8ef10aa6103c78781b908423c4c077949b1e0e3c5c18185830b2210cc75e83f70ac64f2c76c40359e32103c7878035002a3c5a01acef1006a1fcc3cf85490372108478980ef1e0e0c0c2c18ebd0ac616bc317884c80cb3bc401a87f30f4e1db43cf85490ab600541b78ed9057a01945c28139026a054478782b72d2905463e28cff01d606fc0a880b108150af600a869b069216449d7801110723c3c2048f1325265a5215bc13b1e2209b434d829084cf0aa413382d68563025ca01411b85c6046a156c1ab12164ce492c42ab86a639741a88e6a84070d24adb81cb0406382a151c54920f90a8681d8faa813f30cc5f08c37013e2bda146c40308023eba132ceab206e0e8c819418f831e39b2122c17506b6313211dc21b1ef508e68d692e0846f07840d74231821a0222117cb79196a31849e9926d0361088e1368024843f12740d7421d9e5607e482541f39ef63b9409d86b6804708940448b6518da30b463a802318ee069ca2f84252a221fbc3f38661104649ac9b2857d260d008e112808918de27244e58b6518da30b463a81a728be0b7c2eb80b91fd21fac3f78c770046150c3eb882305260a641e7936517de2e8c2c18561282e08bca6b40e381c659020f8c975094a26120e4cd45002a07220f5c04b1fa503ae075823a83cf181c32641d384a6545a0e5c1091a8a0114b5281c98b865a520d1d3ef24b1065e00a8c19256e5a520bfc0152d2905d60788dfa82e703ec6fd417185f24e120acc2652f7904b62a190368257117c573412781ce183450a8754821300548b1900d0256042485e900d024e094c887812921de09540ba4127821242f48b0900d1ca24c843cf920b024e443c0b8812d0dde0562096c109217a40348b08e5126421e7c90581270b32443c0b885350a4a14b498c916502e604b40bac5c31f1104b68b2817505f204b416c41758836457429a97ef1166103c679915a82e7042485e807d263245840e0900d0152453cb9580cd26263e24816841b229245741a380c308720b120b8c109217a40348b08e5126421e7c90581270b3201f400a915f077e453c7c48171084245920b8c109217a01f480691611ca24c843cf920b024e16648878015077e453c7c4915f0b2e4c640ac8409082a0dcc8ad915d086a14f20acc8f72a0d049e08490bd024e55e2099d1090fd621ec10f412d9ca204b48b0900d04a609b499080250f3e04749058126825b00548b08109217a40341128f991ca204cc14f8219025a4c6415195792f8a443c15492b721de3e2412a93210f3e1f14070916504da536a099c109217a132c096c01522c64034095c1f91de1049e10081588213042400a9162821307d480640fb802a03c66bc8e2081db0d8c12240cb86aa265a064d2ff043a459420d8f888183083c4a140bd8a6a186c30f95c681773064abc9694814f39b471081f903ea592c6fd40a38086))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee0048015206e085c0308e211fa6012c81a85630376150c176879d0ece075413a829d04464002030c5830b0a409cc248fe480a3183c30983748013029c0308009017e0094111805101e244aa030c349014e0146066800904a6014461f822320dd00260128009212a39ac02580bf087a3eac316867300a2153c01180cd01ba037c07581c7187e01843cf813b241608848de869b29462a0413a807b039d03ae150811f2255002605380bf00a2037c06e8023087a19cc2a781b9019a04147ab80fb0236421409381c7170a1e7c3d387a900121f143b680010276424434d82e71502423c2b9815520ca185c07594d30f3a0a7c308905c82ab0164a8b412784aa41bc832811f8c3e144c880411b817e10f47ab8051019a40b40fa825520de41740949064820b012c05f843d0ce6033407d80c300c609d43b7885d117a0884a4e40fb817e0d24078c35b088e0422028c0bf002a39b48e4805104a610f47d6825b239a425c078818f06ba59340848327237d03c600a8051017e094c21e8fad04aa43fc12d91cd239239b401880cd0186037413a80df2201014605f801500a2170c7d64051802a39b401891c90a92071c3d3876d019a01448df813b06ba0002028c0151cda47242a480cd1c5a02fc078810906b60142078c04304f2009205fc0150046019423080f1189a07e407d8349031e15d41ae81cb021246fc7d680bf0446093454040bf802a02fa07dc065002a03c42308151009631342a481f905f21534066805101865eac12982750ede0a7442e84ba81db0e84211982080db046403640a79c8a0884012826d002a03b410b8015004a0a74053808711ee07b2076c217004a05cc14980df01ba046c04340c39da634aa011c221042e008c00a829905260094a5180c3219a40c48df88f703f255e403240c3804a005410b8023019a030c47b957900ca31340ba854d02a204b41ae89bc81870054011867d019a43145df80870b860d743e5851b027635c2043cf5d1cd9008e11080ed042e0054012862d01f6037c06e8037020a088c13180bb183223242969849293e021c0ae8155024e047c0ab8b8f2f9255bc4b8972b08a2030c480833d0045055e09380fb044a085c00a810504463064a4f802504c623240ae814701ba021c1458037011a18b41ea812f044a055c59f8b0302662bba0abc15705ba069c0f482f50fd61fbc3eb887b032e048c2228b7d0301065e60489af1805055e6338c6918b61cbc0ce89ae824f03ec00a81050446306410b88c50176164c012828b0056047e1128015020a088c60c81d701f6085c06e808716ea08bc046963509924b842808157160500ae29a852d2a0e00acbe44105804a041408f84ad0dc6224a08fc015044a085c01280fb01be037414e8105023603b412598351662516c866411baaf24c6446f94db050a0dca082c025002a085c99780ba81f70894012801501da033403281732d2a4314626979b0a9a0544136824b038204b44de829d306a1c041a4824506ba1bbca4181cb2c4a122c4ac4051819a0142076c015042e149407698492af20194626802501f6156c0a8810924ae0afa076d0c5042e149405d8225004a00dc11198750f9503a60d585f881cb04ec7bd40d1802a109a051cffb1dba07e488540739d3607e47e2406d84360aca005c00b002a01b45df9319084e5f1489585c31f5601cc08480a30846472a051c07d04da536cc484073801601b400a8bbf044a1c12037d0371eea4732036c00b00ab0054626400b8432005402a800b218900de137843c8017089401b800b00aa01b4054838f03ea04242f78e37057e4172036c06d00aa005460c94b7124200dc11282db001607d46a28f6313fe010c03794011c721024865406f8036556457e406d80da015400580370bde01bc0e48673014601cc08440a38392002c01b82250bde0b6c0fa8f6321aa433c8648583072e047a039c1f521aa433c1ce86c50a3901be2e18055002a08943e586750a72108c084406d80aa0d240368ff506920c3c0e5800b006e01bc7138421123d01be00a87ca80db002c7db803680ab015400a93192f8a3e64abc87292a0e0154abc8225256e01b4292806f021251ec211944080df0d24ab7406d80aa005403e949f1f3255e498c97c50e5214942c09849044a4adc036800b006e08942f786730ed64bac3d3908d1eae38bc3fd89bb0212028c1dc838f2126047c20490992966423a036c25329b65abc4c34055801600dc01fc1f900c900f61559756801700dc00a812d13fe08942f7803d00ca0864710802d007e01cc084800b06920b041ae903106720e3c0369027078a01bc2c180d10502039442f85b30d8614540768055095e22d428584e481cb0ce41c7922506ee0f2c0768ecd1fa640bc154804b037e3fda068c03d019f0054862406d807a086400a8b72801700fc0398d451e86042401e80651c4200b410c8015025a17bc005826525b604140778857205e0c1407498491fca07ac036400b807e35147a1803d00ca38840168219006e005409685ef020a215c42e922503ee3f94c248fd3204e06ec02589bd1f4258b4724830300de160c1bb800b01a2033c09185d901ca046a039c03d1c42019400a85ef302e065a01fc17f007b00f42e18f42807b38840938337021200f417f803f011a005409685ef1fa606ec02589bd1f4258b46a78e49057e) (q (ReplayFast.packedGroup 6 0x19210cc24b00be2b820a1c0a90285062e2ba8f668287062c03240f1813a02540b740ab912e05e442a40a1a04a48e44c3409f85c602d41ca40938e0e4672031c2f9041203ac137827b01e2028404980ab056a1fac4128881013e11c4017c7d72b861e0409181a70e76220433082e1027e050cb0d95ed0d12114c073804b005e158c2a2860d00c61da43e2935f109a61743558384813f0ad43f587810246069c39d869708f2592406c8143002a0d54970809f2f5e086411193650449028607880eb0412048c1048785119d00ee2ef80a100750da613a9524800300042f4435780024ada1a9c0010db10d4600084e282fb000427f4169800205f200dc01b02d1093e00d824e869f0004382418b8002062a121c00104850d36000855081fb000407e434b8036118a1a3c001089103fe00080fe8683006c214430d80020c3208ec00102390cfe00083d8867b00046b540ab800202aa19dc0010c6d0ca60009150864f0004a45431f8002335218bc01b286d0c560009400860b00049ee42ff80025562173c01b245d0b9600d88ee85b7006c43742d78002269a162c01b13a10b0600d89ce857f0004bc242bd8036270215bc01b13410aae0009212815300040544229800208a2151c00111610a5e00088ac836b00040da42858002299a140c00111ad09f600088d284f70004473426f8002238a133c00114e109960008a8284b30004539424d800229ea125c00114f909160008a52847b000452b423b803614fa117c00114d908960008a6e84470004559422180022ac210bc00114bd08260008a6a83f7000455e41f780022a320f5c001154d07a60008a9e83cf000454c41d580022a6a0e6c001154107060008ab4837f000455c419780022ada0c7c001157506060008a9282df0004557415d800229e20abc00114fd05560008a848277000455241278002294208fc00114ed046e0008a64820b000453041038002295207dc00114d103c60008a8881d7000456240df80022b0206ec001150d03660008ac2819b000452c40c380022a4205fc0011529029e0008a8e813f000455f409380022a5a03dc00114c501c60008aaa8037000400d406bab42164c79140618132019202cc5ab004501262a48543201100de0d28af68057046411d4023801600260048c8b005630d417b87ef108e1d044138b128013008c14c800900460be461a801513c22eb416c82cf0e06321426d824702ba4d0400c846330922432011c023006e324c00482f9162659f46488bad0c72277c4f18c35034e147c34591570cba196c2a185a3269100de0118bad001200540158c350e06321426d8247003200dca418aa2806f324461a8023175a089c1058c7e80570be400440239922002400a826d004630d40158247190a32ac589402b801209b41358c91192618cc7d7810d1625008e00482cd162600ac64940098046002414a8c3480132c4c0248c910012324c01b8015040a32ac64240379626322c235805925c230d2004cb1300460024645846b098e0a5412c40098012016461a4009801231d42688b130046069c39a82f50fd61fa443a8049192259f48fa88d9120a31fc5f8823d18350026589800908a200dc0114059852a008a01bd6f9006d0026589802300b232140048037986a0a5c01b405996261364ad18c3500925c7464840498532008e5d6811307150026011800918f500de648802b833a1cbc319810d126624c4642890718e9008e0ce84c3029a1cd4ae880230fde2a8c3bc80b70a52496409a84ee8013008c55181a70e6a0bd43f787791016211c9de8c8b08ea31d401580d900b60024049878f13be0f2c9ff8c852696012426191550206218a015c0b7016a31ec5b393ff23f20e0c6424009834e1cd417a87ef00462a8c23a8c7526ee002405b8c7a804b1354b4e40098d860bb41ea93ff289a322a000c025006e002471080010cfa00540668025206a1a6c7e9812d2062012c2b1835d1e5900060008009002a008c0668e21206e009481a82211fa616b42d5803700b2030c13a829d0056088c61c8c2d2736027a02cc0091c42008c1a4857506ba31146359031273657ba01bc0091c4200b401b402b819a005400490371fa6388481a812d0faa04241108217004a0a741118461183202eca5b931900fa2314035802b060e40ca000c0091c42016427e903525c24c9417b821706ba12c43f787e71fa6208c9358cbf084a11ac0668015001240dc710812d0faa042401185ad00c217c40008bf901121da40e68757244a0ebca4c902726ca3f441bb80710411016600a8009206e008c2d58015001240d409680a71fa6085c01290371c42008c06680bf12122cf4566807b00b21f543038ff702124f4430b8615044640bc0b789f515e902fe00a8009206a04b47e98025206e388401180cd0b5a1f5404481092736156c48a81e700f5029e0048015004603340128e21206e40d47e980bf0a8616b43ea80a7021201ec2ad8305060640bc81394b301de520a05fc0230012005481b90350be202fc03d85ad014d00de03280370ce502fea2f87ef10460c041818a3f203607ec1e685751436282419789da814f002400a90370046085ca2f87eb0fae3f4c3f390350be23884012873f05ba181c028902f014e34ac3d787fb1b1604242ad82912966571411189f508c2527c60c40a7824619941ba861504f9) (ReplayFast.packedGroup 6 0x37206cc00b01b10c1e0058bda858b002c66142c380162cda15ec00b19a10ac60058b02855f002c6294287801632b213dc00b176d09660058b408477002c634423380163022114c00b19ad088e0058bcc83cf1bac37784db09be3dcc76341d5809620ba0e1c2b70b3608ea0d1c02b0e59009e4638026833b0a0c3604199885a48aa0b2c2af0331058e719835d216104f675b82551d19042e70191cd03f238aa069c2d91c8901d603a840a814f069c95880a703aa15d423c9704814f069c95887eb0f0224a40bd88ce8127024cb694067842a2daa004c0470012079c02ec73f0a51011e05380358152088a006c03500ba2e6c0068a810586011a006c00d04b2002c5ce805d1736034c5d080b70baa504a023c00d04b2002c5ce804706465694412877b103e1e24ad9889c808f019c0238a8108e22b52033c05d1736011c2288ad508b2019c5cb405d808e11ac56a4047801a09640058b9d008e2e6c26480b7012a0172023c0471502034c5d0811904f5034e0058b9d006a003400a825901a6615c07984df02ca04241df8ad508f610141b6842f172d034e12c800d0796002c5c9810b012e134c26d95b3023202a474c4047806a1204ad981191f4d00d601a8ba1172209640058b9d001a175405b8047243221c43bc863115a9011e0058b9d006a2e843988b9104b2067c00680b7008e0d740d1404780162e745c885751502003412c80b715aa56cc09e8293309900d65c8800d00162e7412c801b150215d401a93c7173500d612c80d31722006c540800d00162e7439b8575011a00d400a80b701e6137c1e3836d008d034e0b18b91033a00d40b28ba1033a09640068ad52b66046423780d31f4e12dc23e8b9682cb137cad9816482c7058c5c8825900162e7426a841f1742006c540857502323eaa0b1c19d006a058c26a8ba101e604220b1c19d02c600d407984df2b6604647c7419d84b2002c5ce800d016e2e6c39e84c910a900d65c88259006a2e4a02ec73d10a900365ca805d033a0034b948481172e2b54ad981190969003609f800b001a512a0cec2591722006c0b1c0151742002c5ce814385b216ac896413f801608a202ecb9502862a0402e8ad517365844421887b001624dc5cb9717045101765ca8a8102862b540b1834900162e7439b82592e522e5c09f832328962d2414e82750a1a3f4c71787bb212a01746ba9191100904fe56a812504b20694540966510621e14ad9813e82c711dc2328b9b2e522e5a0afd8292cc61c2c34641439502002c5ce825917222b5409cc5750e6e11e409c887311025d54af341398ef61e14318817b285d042e12c8b99173a2e4c1588b94801b2e740068b911736096408593831741042e19183271736005412c809502722e541978b9702162a040158743133212c499a413982c65692085c45d0cbe5ea40bd8224801b0c8c5cd8b9d0e7a0964193810b001a2a0423985750a0e5c24421880706be13245cd873d04b20c9c28388450eee21043c484231139042e5d08b9d17364e0c12c408b80561d0cb1b406181320e3c085401b853200361a4802b0e86050c030813900360c6c6c0904d116e0034008808b1246070c2b5401b803604e608c8143002a00ac3a182a7027200ac3a1904d116e24b444a41398e860054015834900c2050c91f904d050e022c4bf401b803602240548143002a042409c981e80c3050c00d985700c1050e00a801b00561d0c0a1815f09be26620afc119011202a40af95b3012e3a4a0afc08901fe134c04141438036050c030c0610111050e00d823308a24b84068801500561d0c153815e828300ac3a18998821702a4032401b8036017c2378e6680c302a4030401b8036114402f819d01a2042c8c1814080370af4162829900720b3c35a814300561d0c00d42c58072094c16786b510f1006e26f801b0de50af602f802b002a58540548172821708cc068810b00be11449f28179068508ce1198b00806b0c4401a423396ea034422884c902260e12068c45105320a6c3a18015005626642588b7501a2092c5cd809526ba08ca068c501264a211412c8777012a496c63e407985320a6c23f84510526034403c82bd25c22b549788b7e857b2dd45e18ae113ba2e6a068c01500561d0c25886f30d660c1c970837c80f3021497095b2807300ac3a1801505360a6414989eb141a1bec1f786b50962567422880392c4e0b1403c91b9257220a203cc02b05320a4c00a8079204900e600a803906aa5a5201cc2990056046469b402b85361a6c184803900563dec8948415224d00e61c1834b045100ae31f864501a21bac37786450c8e00ac08c8f7b30ea44b401c841902120c84b4240398c8e1bbc08c8f7b05ae1b5431f8645224e1a442408191010a530473c402b8daa1bbc32380390d22128c01540398dd61bbc31f86450c8e0af40c8811900563decc3a838709be136c1fd831900710e1e3238e7905ae021423394c0870b140442088450f121ddc44e43098c8e046215cc73f05710ac618482b0870718fc32280d189360342158c19f05610e0600a961286ef00546974037835600da1b7c01507b9093e292824e861b13f418641dd8d260772009c665002504f60d2813c849f14d412743559fea111c37d42e18c763d2a15ac96d042500d604b8035273a042213dd5b3096d09be04a81cc844b13b44e14223812a))) (q (ReplayFast.packedGroup 6 0x1fc0058b8f0306615c228968f01fe00043a3899d062a0bfc316802b092a1b5c70a94f3036e1224c36805316be1c7c4af865904ea003c54095110019003e00881190226003a008c0ff0022544415882af070647a2008c38b058a47a41a1400f834203fc7d28793001e54440ca8f56801f03fcad88c550e6e483cb65887f02ee2d6a005c00909be002c00a86fa8017002426f800b002a4f7a005c7470002002407984df0072002cb478b8f030a003c2e093e12a9e0c54aae400f8072125415b80ca801700541e4400980021d1c00a800924f66014be38811096204640c181850022006c015932f2b16156c14886ef0016194c18b861f2556003c8cf8a3708ad006e0008009300a49ec00d8047006a047c381807080370174004801100020464be3980524f6005400d84b1181a03bc036806b233e53f491683f880db0464b14406b81fe2a0400684710106091202ec001001260143a3904d116e24b408c801b881a046414692df1f490046008800900020464064401180020024be380150dde002c054925707f500260088009002a006c054839b1111006e00880010232002400a80a901da0422008c04f00ca0274004c0090a1606cc0cd8015000200440159703094e5c6c123833f0d6a006c60a83ff17450046000800902320ba40d980470112142c0c281830336114400a805d0022056c102824707c60064316954f0cb210d48f49511193900460d98047011201c4651801105765f6a02ec4bf1f5100460388c991946089c5d940098012120400087470a2e01b425884510966022402385312c7a1cfc14340098002046415f87470a2e01b404484db0962004423e800928f60ce4101400980462e8c63b8c710e6e18e40a6871700120a3c5f7401180ba51ec0118ba318e231bc008801726da1ef46068047182a0634c05405d9b020ce41f990d30023079c63887b518dd000600a806b00020174377801080bb01ac00084b106de017477c82cb059a036c054809d00c9036e14c800f801e022202ec0010dba01ac008c0a92d29003e08680470a620a1c0b78c2700b900063a38517030a5f1c424806b06de02a400084a708f6003c4448161027e0044321864b0322393c21c83730289004600786fb2b3e393c49d8d4511b5003ebf8831b06724af4acf8011089d0006be3811d091221243a38517030e036c08e806b03065f1c1b780e715d202a431686430c965524000804703120a1c0788ca318421cfc25f842a8003222490a8363027e000400782e7032222ec0e140db823a01ac05487472f8e21241b782531ee604c406d862d00ca03c40c4809924ae0d8c74388fd1c590626023808905be32ac64c40db8df61bcca1691db01b504c608e84892f8d04763a38517030e2124015846d0de6476c358811d01b607ba08ec02b01cf567c19e406b81e6137c1df83c9171e061cb47806b01ce190c325834681cf5a3cb0a833c80d71d1c94f82cb00d5032e00a86f880ef11d443888912679014e99780530ca1013e08e804f1aba19ca03ac4ab206d013e0c48e45031201dc098811d088e0d2402182790c5a0fb41d794b508a202343358a37009e153c3b5879f0f4e1e843ab876d10b244ac88e94dd205a0694b2e8d75293253d405b865f241e576406b404f83723eb46ea91a52392462c87f8e2d06061fcc02680cb01ce1e7c3aa81a5026a013c03a4189823a0fb42ad822d0d36349413682f901e6516a03bc1311e8604742ad9001045a3fdc07394b5206a04b471083ed075e409c0218279088e1a6c692826d0dc606241a08607075a3f4c03b8fe48263357408ec1c9047e52d48e6912f023a08040988e2704a604a4b14423f8b860fb41dc8043296a08fc1558920847f010ca5a842105561f2a037d09700de2d1c8e4406ba7c24f7c03541eb841216ac142405980b2019a063c095049501b626f82e880cf2c5c0638067053201b2033cc9508e2019a08bc2f91c89019e0338c39018f0a545d881eb034a008c147829b17ea325411f866102465b2a033c06705da023e100813e80cf019c61c808f192a031c14c8bb0818f008c39f829317ea048c08791fa811f008c0f58067187222fc3f58781011e233c091828b17e9023e0f5802300ce30e445f87ef0f1e1fac3c08bb1012a580a00ec1a705ea1fac3c089f726ad005e08784590039002e1cd802b265e12541d984dd00161bbc375808f022e0d9c1528017068a10e498040178dc21b541cd84dd00564cbc0478117002e0ecc00586ef0dd6031c2418f0b1dc9005e1c6801711450d9e1e995532b79045e1cd83ab06d6023c015800b022e0e1c48e82a4822f1bbc1cd84dd07560ecc00586eb06d600ac76392352abd023e1cd83ab0766002c37786eb00560d9c24683671dca3c2c0478116873702a437786eb2d29079e0898ba28017137c05481e68013002c0044001801600021a8c00b06a105a600581688733002c1fa43978016189a1cac00b30e90d36005834c8723002c2d8434780160d1a08ec00b02390cf6005833c8717002c62e4387801615b20d8c00b03610e1600593888707002c961428580160a121bec00b16a50d7e0058c4a86ab002c65c434b801632d21a1c00b167d0c9e0058b38832f002c0cb418f8016063a0c0c00b0301055e00581568643002c57143198016319a188c00b17a50c260058c6081bf002c06f40dd8016) (q (ReplayFast.packedGroup 6 0x740148a81009a1fac3c088ce803b046401480251502006c0bd88e9026e04d4092801d000600047d3847b096e2f22012c003003a5c0c25880250572006a026c025117e006a012c0290036000c000830700a21fbc026878f04f6025c01240518006000418387352c7e006a026c01d000600041838029009a088c26c97032e3a2a02026c7ef0f1e130c1ca91548053000c0008ae7064200740018029150212043a6801b2ba24e5c3f780890f1e202cb8180f909622b7c352833522aa103c9a940298642000c0008ae70cfa000c0008651003618cc9cb82eb09aa0cd48e384d915bd0076001800105da005400e81430052007439f801b00060004573805f29e100a600d801d000600040d58bb10052059c5d1402980522e9456b800300022ec49ff8101175100a600180011762007400d875915ae253c4a8800300022ec4014801d0036242c05b85d50e7e06ac16e87ef0fce1fb43bc882310da49641e8946100b615842d2859f29ae15ec351885706ea1d5c331832c8053006c00180010052019c15d8ae68053007400d80290aea1d62014d71d15ad00760118003064211bc00d805f00020c1c39a801c8037000c00d829b00020b5c08c82b28037006c001800109aa099200dca810036055c001800104ca085411785d70b56569c43488750da1006e0ab80030002099400685ab04d2069c00d400380a601540018029001a0134b008a8100725134183404d80060c82014c00306420a6c5408053042a000c0ab837d016a06b4b0888450eee035c046805502fd000e02a805300da00e4540806b048a5804006805d0052015403680391502014c03582452c222114436883f103a49acb00800d08ee06a400185ad023e0b8c2eb95e7010605749b293d3260e02e43c581d7014a0ff43c382668053015403680391502014c03582452c222114436883f103a49ac421882b2c02003423b80030b5a0a8c14b807f0b42169c39e824d063e0494b32804d042a08bc17185d70052579c02885730a420cac40993d301724f5c44d83788107085402a801506a20cbc12780ba80ff01547224071809e0422036c06d00d60992001c05300da01c413281ad000601fca6098b116ae2f045dd9345097901fe038806d15ce11ac029407180aa00e49d48055000612c400a86fb0c5a014c01c8a8100e201fc0069601048901fe10a822f18460912038c039150206b441685f510861c2c43d946a800701b4029873d00aa01fc0d6928127c6000c01c809f16ad000e001805300fe06b439e928127c62a040388b4b042a229a001c05300fe4a040d6873d27c6000c0418099099a3d4a04cc05300fe4a040d6873d27c663142ea8099169e027e10a932500190266029807f035a1cf494093e3010635bc00a91c5237e026404a8e7901550266736944b23f20d8c1d9810900ca4de484b408380a601fcc6285d5035a1cf494093e300da01540418a8100722d5c5e097170255020e029807f2502212c3f898c50b9e35bc33e868305ee003417e8451002a47343c893d106d501fe036805500fe014a001c06d00aa014c001807f84ca00e454084691b72175c1178215065101c6239818a80071cf40d69281318a35bc04c9205107e21049f187090baa174c2e888550fba20cc3db881902f202c40598003074a0ea41818547010601fc24b837b1e12205c3b18071029e1e6a03fc30300fe0dec784876307d61e6a041c1b9037a07f203fc3e907ce4a8a038c7b30f52077c99081fc80db052c029406b80a6132499a400f8232003a02ac2f900a9017610a822e80ab014c00682f70fde211c02e8053001a0bdc3f788471292014c00682f70fde211c3a08015264a12c49d38a810346015202ec45112910156263882715cd014e188824b00a60154006813f035622fc7f487e90baa1edc5de913b03ae07fa02ac0530622092c17c829b042a2b845408b51034a1cdca4893c310ce023493593b91221014e18885ab17ae014c14d8a81018e0172029c0c70622003439f813f00a6092c9bb80b7177a47e4ae5806480a70c442d58bd70b5a169c02983490496031c02a862d00562a0439b805d001a04fc06a9377016602dc5de944b2e2e04241918bc30862054a02ec31104960be4147821515c22e045a881a502464e3c16993bf171a051c3ba966f2555015606383110b562f5c1258055042a0ddc5a8939f171901561258311001a22fc3f5813f00aa17cc00a855d0b562f5c2d68bb50b4e014c1a480d526ee02bc05980b7177a47e4bf697170bd604241bf82db1786054c3998a8080ab0c442d58bd700a60154035800d00ba2a04068836a80d70be410a837704ed01760298311049622fc0f2970480a72eac188824b00a60a6c57081391501014e0298bab0622092c006873f117e4d5c3f5817b0f022b84237942e80a708645d54035800219f40088053006a2f42029c1a50002014c5e4814d0cbe04941998831013e08545ab40538cfa00d608684b6802300040088ae6803706ac1224011823219f425b810d05ae067c10a8e79012a280c9fd85fb15be08c49ff8ada801f0e5425b8306801736840258d1680131c84107863480030004004811901e6137c00a83c9077e01fc5c7818730ae1d1c005959f054e3d6446d893b07bd002e0049857001e11ec26f84a70002002cb4780191151003e00480f309be00541e4808d077e) (ReplayFast.packedGroup 6 0xf414e803500020dc418a8250807b01f40f785350a4a013c1068357000a19f4145803d00020126245817d12d100f600180050cfa00543278f8322563914090835b00b100d6a5f8004804f08dc0f182c0803b005488381f91db5001e00a89d8800b0014003813f004e007414c8055041e0772002c03508a2007400282990006015401e8119004100d600e8299023200d201ec0072aa2009a01ac005009a00740038027027e083c0ee8003007a555496a8034807b00740038027027e083c0ee8003002a1d0c4cc86dd2aa200d643c8964805300544bf4027800a128c0bf801d000a00f402780150b8600a401a95a10882020435d8026807b04fc027801d000a005434d869d0d2a0a6414980350182000c21e8916804305b47b8835d12c9007600a801d000a00841a6803d009244b201ec0050002007424684a28043391400ec005003a0084009803c8043008402d8007000a0054736805d00c2037c18c82ad045101862d58c6b26f603aa02ec3550b5632ea02dc007000a0d34010805b017e004411081a7256217543f78fe9108e012418e800103f5016e02f8b0526f62caa010c007027e512c00ec00700aa0084030805b069a04fc100800500d6017c58281ab05de1fa443a801d04722cea00ec01509fa000400e804900b901ae09f8201002a02fc00881a705de1fbc3f4884710ea0c740fd8001009203ac02ed7410c5a01ba010c05b000e001402e806b00be02fc0fd8021037d01ae5828b3300422cea02ec05b069a001c00280010092017407e835d00be03a4582405d800a001c191805b069a0004024813f0402005402e805f160a06ac2fc835b237e072c692806e80bb02fc00881bf034e0bbc9b981250fd620ac9f6405b80b6001402e8c1280c309ac0b8820a80bb0154003813f002a05d410780430485016e003813f00aa0834191800508a201741878339009e122421d843900c2016c0d785090a1e059407b406196ea0d8440688090fe221140d88319017e5c84631405d8912001c02a84330872123409f80011a3a016c0d785091ca5016e00081e105a90156002804d802a2efc04390c506b60d74084804f219901262d5839900be03aa009c0010919001e17c8005042a0a54147800309e2004c0148315000e0924803401385f205fa003c015293e00d40278162800b01340008059002a001c7428e311c52152408b813f0402001412980d2800f001c02a82f9009a27a44f380230002019c3988059002a0a5410a828f225641d46c9900900062da45f98b150092158c45e85d702462164009884f0b02076c85b865103da159c7c1405582760134000806700b2008c00a8c37006e0e5c3f6886d261e425c0968052800f013414d8299000204fc10082d9000d014600a89ad00a607c2026c051009a005414d8299027e000c100800705b20b3c37780551a8a016c0378b5880b71bbc001821b2d760b8202ac04d027e080400382d90dde005464f8d450436382c7ab8053827e08042b1957a80a3013400a829b053204fc100800702820b62003c015007244ac7228059201241d445e80071b4101360268c8d027606b4011873d25024f8c5b48215264a30da026c4c919190106014949e806b38cc1c4835b2255009e17e82fb0082009c001402985f20a6c01482950ca20284001402986ee085416480bd051e0a54305932f2af10036008800d04b200a404a803505861a94c17814d05625dcc14d878f068622444784035806a003412c8011012a00a400f808909b24d743f7890b10920ac201ac00d04b200440a483268053003426a8258801b000419384c900020c9c0148343001a000c14a9325056100a6000832700724c9417c82b0804b1cc426b8076803f0184008401d9686000459d401b8532000a008c01f004a00041048011019a006c00e89f300f5007e012801f003a01ec1f183e5127a0412012c11b0022033400d9324803f03ec00880cd003e082400090470235007e14280cd003a01ec08895d08037007403d84b90986046c000820880230a1400d811b0e7a007403d9851107e1f740a6801f047a1ab49d28010803f006c08d82850296082439e801d00f6614442087890972053419d929100060b3401c80fb08d2210c43d80151a5e0a2431682350205006e000820903d60a14398801d00f6130ca14888f10da006a00ec01d003e13644248285003a007c9ff82170baa00040f580cd01fe3fa200fc01d0002082404480250536007c07d800305ae5a6a012c01d0002082404484d703d6027414280cd027e03fc179830b02d61fbc3f48217103621d48fc945d06da108c1d3401f803a0004104808909ae02a40f58015013a3bac163821502d10076142811b003a0224192932d0bae0044066401d804a1acc00e811b002a1374045801f01f6411c066402582360a140a58208803b007410486b30006046c00a828505ae046400680fb011602240549618803b046c0a582848037222c008c215024d003e33f88cc801b18e4129867d0226132408c8faf04a6194408981191f521bbc31e4003802a000c000801d001a0a6c4248a810036004408c800f005218cc012810d00ce3eb4bdb839109b200d2014c003003a003414d8001023219440868fae8023000c00e800d05362a040088320804b006c0cf8003003a003414d8a81000208545ab80952cae4a349df401d804a)))) (q (q (ReplayFast.packedGroup 6 0x4ddc05b834a801f00d40098064800f003c00a9695000e005473680351a4a001c00a813f04023514037400f800e00d409f8201002a0d240278e15001e00b48958e45223241d46d0801f0b863dea016c349002a00d409f8201000e013c00780a9071e00b40209080805b013c01a85c300760d2400a813f0402001c0078e15005a45f47428fc50096108c00f91eb06d2073a016c0a9071e04fc10080150ac600b472c8fc70626227c12987f50cfa074414e402d827e08046d0920b0f3e00f40e3400f9c2a414c7ec90171c5202a46d0838f0b29001e00a8007001e00cc01b8071005900de692854a805b001c0848033006e003c01a813f040200541a483631a4a313400a81750ac606ec00a804b1b4258b43d792170b421db40328c3d2036351469397ab005a0c047a18091109e551c79d80f5205d00de00a81511d4100ce01f800700e1003e003807102fd001e01a813f040200dc003800f225604547e7400f800e00dc01a813f0402003c08a82d904da09ac82a84231e95003e00785c31e720b6413684231fb5003e0098ea0800f00dc01a813f04020d240fc81f50066011c00381151d6a083c007825325aa555443c8eb7027a095c1388ec2801f00d409f8201022a0c3c00a83490d7a3f1a003c30f027e080400a89ad000e000c7e3800f04da0e3c071839f0ffa3292003c13f002a26b4107825325aa555443c80a304aa095c00382710049011e895811500a900ce01b8035027e08041a48047225604547cf83571ef6108c83b81d300063f1c131838f07261f64836401f80661ebc90587fb0f3e20f40e3810f003d011e01a834901520e3c020cfc7007b094c16c40378692388401f85c301520e3c7e38e4504a600540438e0b0252005e12a8e3e8023005c008403585f2005410a8c1900825a52017c01708a21cfc009937702f604348fd401b802e025400b801b0e7a1144186817b2c11006e01a83190e72005c09f800508a2121cb8b835f012a0d4a00bc13f000a005c0c781810036580406f401b831e1d04228847f032e513406c8fa300f1005e09f8005006e030c00d847f002e070200dc03701861cfc13e8281027e00141a4845103f6517c3f587f10fae121c00d800305160554017827e80371f3c0fd8b75021e18e4b0d825d0942055200bc017003500de39e8451021a1324b70403588a24b82006c035160200440098037002604fc002800d036a2ceca43847f05260a6434a869d164e0464042913b043e3dea01bc13f000a004433e800d090e521cb8b8b26806b00342649335002100a609f80050bd647e4b8b944b06620dfc243836307020b6a009c0950136023409f80050692080400a8c4d02e6576c0a8400f802a000c135805b25f900160028013001e00a2011c21d23c5007600e8ff8801f004c00a8c4d001e004c1ae8172802700140078c13001e0d3c02640058046003c002820d0099001601a82ff009e003c00a8005227628acade8212800b085400980350516013c00a826d0aba0c54002867d001e24e498c8fe309120004ab18be503c60b9428780571c9d004e10a8023000a19f400982d8806b033c0118215006a097caa84035800a19f40118035002a349c0118037007a000c31c8004807b003c00285750cfa00d410a84510516003401e8681091a0004319823304762e7c031403d802a042c02f81810266037201bc0050cfa008c01a8015014600dc10a802304d6001c8f780050cfa00d40128201091a122400082d5053e03843e3875f242e1e94a658fd7081e386481f8433204100de00181191ee100d60098d24804b00546d54023801e051401e8015009e3b1a007c2150046003c1008005002a46fc84b91c91cda01d4238800a804701640128023000a0004823826e8047009402c8001004616b4002867d006e00d425884dd16ea4ac43f7878f264a2dd49988c82806f09047584035804a0164000800500461cdc01a8047006e22fc9d180a71615011e0029047039900d60128059000247e49a28035039a1bfc0f44035804601640008b7525621fbc3bc80050e6e00d4641814d097e35b201ac5ad12a658044e180d500ca02ccae583590211009602c8001004616b40fb8047186600949a28c3109724cd2012c0011866001433e91790049003e0028023002a1144007806b03ee00dc0af805d23910096000802303ee30bc61980b7060a0892007c45100c2008c00a80350002019c00781f7185e00dc2fd808d004a4312007c00100ce001401191090fd61fa443d8875001e5b4a02ec05d186501ae00280232e0a45fc45f801080c3009489d400f8e0e003a012c0611fc60854000806700b20014011873708a203fc01282f10fd621ec049402580ce0164011800503ee0c1424285fb004a30bc9a2804680c3001433e8215007a00d400095551151012600a86b723de002c024405d8002016201ec03d02fd016e02a8da124161e7c990900080ab0054024c49f1f9d00f6228800506ae013c10a80550516000c01e86590506245c8038e451ef618b407f895d2a220d6c57f403d841a085401e805505160124000800306ae083c002867d00b60ad4328891680b7000414581850a1e553c922819c80930834002867d00910156002867d091a001433e8215053a0004129804f002a015402c80a9071e305a02ac04f028900f610a807d06ae001433e81ef0a6a) (q (ReplayFast.packedGroup 5 0x3b0c20d8e8c8027000414a8036801f023c6d04001806a004c00080030b86005c000813f0b86013c001800d0062003c00d81c5003e0074150401f8042000a00ec201001611c4029401b801a0d74150400f801a2562000c01500021adc007801b000200747088349008a00bc00a8003224e04fc97e81c51d8e127c029820f0cfa18949e892890ce24b2a00ec0150006003488f8f811c8a0d7409f820103e60122000c1190006005c00f801b001e156c001800d003a04fc0e280010cfa00ac34c8051004e0b42000c20b197e000468e401d802a000c00689d704aa0072010c00d20ca09547ab401f8006003c1a48e11003e005e00680171c15007e00783491c22000c00682a106920d74006800f1c22006c4ac80028037003c006869b2a2e0004a2d400f802a000c006800f05f2245c21e822b001a07640fc8032801f003c009c0130075003e001800f009e005433b800d1f3a170c0b68f711f5e259401082570d06014c7a8400f8006005433b800d001e004c8958e4506ca43941ae802903b1003e6a280031afe003600680230b86007c02080030072261a006c2f9001a007c00780410071003600780190019003e007801f0046013c0218041102a000c4c18e4522563dec01e812f0062096c83b808f0015003e011813f003e0cdc0208129009e52d40218003001e00b4149800d2b3e0314c388cbf003500b600f8023066e010421e804f2486188a011c0230c3e01040254023805a0be402080230c3e012e025801e8073156c01c404bb08a00ac9e84023804600b60208003020e007a011c01f02b2010401b801100960a4c00a802d015a0aa4aaa8199000232fc011402d808200dc008804b05260d2400a86770006096c01689d7055255540cc8001197d012e1a480150cee012c016404da142368473e404b8552081a023cf5b03263ef2020c01f04be010414a813f04c2098c0028349009e179a020c25f04a600541308263052a47bc09f89e504021e7c90592fd0d6e368424f403d81ca391200fc01f00260dac0024039ab8a00e4aa5403b86d6004201bc007002100ce12b90ea805f0a4401589aa805b1e540568977135a1a0c02840298d06014a00fc035027d006e81891c1224e096c6a28fa68027001c01a8011800a04fa007c00105f2003612f82d8800f001c00780a905fe013c0008035002a00343a1803900560a6434a802913323524459400d800e003c05485c3009e023401a8349071e00040068029000200445ba801b090e109400f82bd06120e14009401f8002006c09f820108a200bc624810d264602dcb4180d71eaa3ce43ba87731f8e1e043c496028027000400d8013005e) (ReplayFast.packedGroup 3 0xcdc09f8201003639bc705841b084239da00dc01b2396007420d842123b900767dd84131f81006e0008253006227943cf920b1b42006c02692e32149006e3cf920b1b423d5c20d8068802f0054000826d04d6005c009801b239a384c20d8e7a80370004135826d002e004c0fc8e031be2106c6fe400f8f3e482c0074017800209b400a826b0026005c00d91e11f8a106c8f5401b802e004c000826d04a6005413591ef13ca1e8442c87a70eda1e7c9058295003642a47d781d523c5006e023841b001e427a00bc013000209b4129801504d647bc4f2879f24160a5409f81f90402005c0398d130836009200bcda11d7e))) (q (ReplayFast.packedGroup 2 0x16006813f000200141a482010ce6388481a800b1fa5003e0009000801b00047af8e20800300040068013052a00ea006c00f0b86003c00b8f7b0002003413994b7002a10548944015809e449a007c017002a1adc00a801725fa00fc00a909700020a54129800f2641005e0008295002a09ac1368017009e) (q (ReplayFast.packedGroup 1 0x1c01a81c906d6000480080050006094c09f82d9059e00ac36b86e300320a740048624800b0004108400380060a5401b8003052a000c002826b001d) (ReplayFast.packedGroup 0 0x350022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38964 : (runProg 6 (evenMask 217) (s38964,get4 s38964 0) p38964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h22 h30 h40 h42 h76 h78 h84 h86 h88 h92 h104 h106
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨Z1129,Z4620,Z1129,Z1129⟩,⟨(R u42 Z2139 42),Z5643,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2889 88),(R Z6729 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7360 u83 83),(R u65 Z232 65)⟩,⟨(R u92 Z1370 92),Z4824,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2285,Z5777,Z2285,Z2285⟩,⟨Z3082,(R Z6879 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z459,(R Z4098 u76 76),(R (R Z7617 u40 40) u104 104),Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5008 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u40 40),(R (R Z6074 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3233 63),Z7004,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4468,Z7768,(R u15 Z741 15)⟩,⟨Z1905,Z5517,Z1905,Z1905⟩,⟨Z2700,Z6446,Z2700,Z2700⟩,⟨Z3434,(R (R Z7125 u30 30) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7262 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4684,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u42 Z2155 42),Z5678,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2952 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z286,Z3963,(R Z7391 u83 83),Z286⟩,⟨Z1465,Z4864,Z1465,Z1465⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨Z3124,(R (R Z6901 u82 82) u83 83),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4320,(R Z7703 u30 30),Z512⟩,⟨(R Z1763 u106 106),(R Z5026 u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2524 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7025,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),Z4508,(R (R Z7799 u40 40) u104 104),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1943,Z5541,Z1943,Z1943⟩,⟨(R u22 Z2757 22),Z6550,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7281 u82 82),(R u65 Z66 65)⟩,⟨Z1268,Z4716,Z1268,Z1268⟩,⟨Z2230,Z5721,Z2230,Z2230⟩,⟨Z2995,(R Z6817 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z340 79),Z4012,Z7451,(R u79 Z340 79)⟩,⟨Z1496,Z4901,Z1496,Z1496⟩,⟨(R u14 Z2357 14),Z5859,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3175,(R Z6930 u83 83),Z3175,Z3175⟩⟩,⟨⟨(R Z589 u28 28),Z4362,(R Z7729 u30 30),(R Z589 u28 28)⟩,⟨Z1813,(R Z5055 u76 76),Z1813,Z1813⟩,⟨Z2541,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R Z7044 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4546,(R (R Z7826 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1972 u104 104),Z5565,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,(R (R Z6632 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3542,(R Z7167 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3811,(R Z7305 u83 83),(R Z162 u20 20)⟩,⟨(R u92 Z1317 92),(R Z4745 u76 76),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2250,Z5747,Z2250,Z2250⟩,⟨(R u63 Z3025 63),(R Z6854 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4044,(R Z7578 u30 30),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4975 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2395 u106 106),(R Z5990 u68 68),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3215,(R (R (R Z6985 u30 30) u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u14 Z689 14),Z4410,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u14 Z689 14)⟩,⟨(R Z1840 u40 40),Z5460,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2597 49),(R Z6306 u30 30),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7071 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z1063,Z4578,(R Z7846 u116 116),Z1063⟩,⟨Z2029,Z5598,Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3594,(R Z7192 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R (R Z7246 u30 30) u82 82),(R u1 Z11 1)⟩,⟨(R Z1153 u24 24),Z4635,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2143 42),Z5651,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2914 49),(R Z6738 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7368 u83 83),(R u65 Z239 65)⟩,⟨(R u92 Z1421 92),Z4837,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5782,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),(R Z6883 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4107 u76 76),Z7626,(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5012 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,(R Z6090 u116 116),Z2492,Z2492⟩,⟨(R u63 Z3238 63),Z7011,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4476,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 Z745 79)⟩,⟨Z1920,Z5521,Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R (R (R Z6507 u30 30) u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R (R Z7130 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7267 u82 82),(R u65 Z34 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4692,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2198,Z5702,Z2198,Z2198⟩,⟨(R u113 Z2958 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3990,(R Z7397 u83 83),(R (R Z297 u78 78) u86 86)⟩,⟨Z1478,Z4870,Z1478,Z1478⟩,⟨Z2343,Z5812,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R Z6908 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4330,(R (R (R Z7714 u30 30) u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1787,(R Z5033 u76 76),Z1787,Z1787⟩,⟨(R u113 Z2528 113),Z6154,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z7029,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4516,Z7804,(R u15 Z765 15)⟩,⟨(R Z1950 u40 40),Z5546,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2767,Z6562,Z2767,Z2767⟩,⟨Z3496,(R (R Z7154 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7285 u82 82),Z88⟩,⟨Z1282,Z4726,Z1282,Z1282⟩,⟨Z2237,Z5728,Z2237,Z2237⟩,⟨Z3006,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R (R Z7461 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1530,(R Z4955 u76 76),Z1530,Z1530⟩,⟨(R u42 (R u14 Z2361 14) 42),Z5865,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R Z3199 u30 30),Z6936,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4372,(R (R Z7734 u40 40) u104 104),(R u15 (R u14 Z619 14) 15)⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u49 Z2545 49),(R Z6228 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R Z7049 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z934,Z4553,(R (R (R Z7830 u40 40) u104 104) u116 116),Z934⟩,⟨(R Z1976 u104 104),Z5576,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2803 u86 86),(R (R Z6638 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3559,Z7172,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3827,(R Z7331 u83 83),(R Z167 u20 20)⟩,⟨Z1324,(R Z4749 u76 76),Z1324,Z1324⟩,⟨(R u42 Z2254 42),Z5751,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3045 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4048,(R (R Z7585 u30 30) u116 116),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4980 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z6004 u40 40) u68 68) u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3219,(R (R Z6989 u30 30) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R (R u14 Z695 14) u30 30),Z4428,Z7755,(R (R u14 Z695 14) u30 30)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5471,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2609 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,(R Z7079 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z1070 u86 86),Z4583,Z7851,(R Z1070 u86 86)⟩,⟨(R u42 Z2090 42),Z5605,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2850 127),(R Z6690 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z7197 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7252 u82 82),(R u65 Z21 65)⟩,⟨Z1171,Z4644,Z1171,Z1171⟩,⟨(R u42 Z2147 42),Z5660,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2927 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3878,(R (R (R Z7378 u40 40) u83 83) u104 104),(R u22 Z250 22)⟩,⟨(R u92 Z1427 92),Z4855,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2300,Z5786,Z2300,Z2300⟩,⟨Z3100,Z6891,Z3100,Z3100⟩⟩,⟨⟨(R u14 Z476 14),(R Z4116 u76 76),(R Z7691 u30 30),(R u14 Z476 14)⟩,⟨(R u42 Z1723 42),(R Z5017 u76 76),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2501 u104 104),(R Z6104 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3248 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,(R Z7788 u116 116),(R u79 Z750 79)⟩,⟨Z1929,Z5532,Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R (R Z6522 u30 30) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z7134 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨Z1241,Z4700,Z1241,Z1241⟩,⟨Z2214,Z5712,Z2214,Z2214⟩,⟨Z2972,(R (R Z6777 u68 68) u83 83),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z302 15),Z3995,(R Z7439 u30 30),(R u15 Z302 15)⟩,⟨Z1482,Z4881,Z1482,Z1482⟩,⟨Z2348,Z5828,Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z6915 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,(R Z7719 u30 30),(R u79 Z557 79)⟩,⟨Z1797,(R Z5044 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2532 113),Z6168,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7033,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4524,(R (R Z7818 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1958,Z5550,Z1958,Z1958⟩,⟨(R u22 Z2773 22),(R (R Z6602 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R Z7289 u82 82),(R u1 Z102 1)⟩,⟨Z1287,(R Z4736 u76 76),Z1287,Z1287⟩,⟨Z2242,Z5739,Z2242,Z2242⟩,⟨(R Z3014 u106 106),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z364,Z4032,(R (R (R Z7471 u40 40) u104 104) u116 116),Z364⟩,⟨(R Z1548 u86 86),(R Z4965 u76 76),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u42 Z2365 42),Z5869,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3203 u30 30),(R Z6943 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4383,Z7740,(R u15 Z632 15)⟩,⟨Z1826,Z5427,Z1826,Z1826⟩,⟨(R u49 Z2549 49),(R Z6256 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R Z7055 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4560,(R Z7834 u116 116),(R Z939 u20 20)⟩,⟨(R Z2002 u40 40),Z5580,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3569,(R (R Z7179 u82 82) u83 83),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,(R (R Z7348 u30 30) u83 83),(R u1 Z207 1)⟩,⟨Z1333,Z4814,Z1333,Z1333⟩,⟨(R u42 Z2258 42),Z5756,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3056 127),(R Z6869 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4076 u76 76),Z7592,(R u65 Z440 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z4991 u76 76),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R (R Z6994 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z727 15),Z4446,Z7759,(R u15 Z727 15)⟩,⟨Z1886,Z5483,Z1886,Z1886⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6338 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3392,Z7098,Z3392,Z3392⟩⟩,⟨⟨Z1075,Z4590,Z1075,Z1075⟩,⟨Z2125,Z5614,Z2125,Z2125⟩,⟨Z2860,(R Z6713 u68 68),Z2860,Z2860⟩,⟨Z3619,(R (R Z7216 u30 30) u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z7256 u82 82),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4678,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u42 Z2151 42),Z5668,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2940 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3882,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u22 Z263 22)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z4859,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2319,Z5802,Z2319,Z2319⟩,⟨(R u92 Z3110 92),Z6897,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4314,(R Z7695 u30 30),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1759 u106 106),(R Z5021 u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2505 u104 104),(R Z6128 u30 30),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4498,Z7793,(R u79 Z757 79)⟩,⟨Z1933,Z5537,Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,Z7139,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨Z1259,Z4710,Z1259,Z1259⟩,⟨Z2223,Z5716,Z2223,Z2223⟩,⟨(R u42 Z2981 42),(R Z6788 u68 68),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7443 u30 30),(R u15 Z320 15)⟩,⟨Z1492,Z4892,Z1492,Z1492⟩,⟨(R u14 Z2352 14),Z5835,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u127 Z3163 127),(R (R Z6921 u30 30) u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,Z4352,(R (R Z7724 u30 30) u116 116),Z576⟩,⟨Z1801,(R Z5051 u76 76),Z1801,Z1801⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4538,(R (R Z7822 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨Z2787,Z6616,Z2787,Z2787⟩,⟨Z3531,Z7163,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3794,(R (R Z7296 u30 30) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1298,(R Z4740 u76 76),Z1298,Z1298⟩,⟨(R u42 Z2246 42),Z5743,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3018,(R Z6846 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4036,Z7481,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z4970 u76 76),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2376,Z5915,Z2376,Z2376⟩,⟨Z3211,(R (R Z6964 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),Z4402,Z7746,(R u79 Z658 79)⟩,⟨Z1833,Z5434,Z1833,Z1833⟩,⟨(R u113 Z2573 113),(R Z6272 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,(R Z7062 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1025 22),Z4574,Z7839,(R u22 Z1025 22)⟩,⟨(R Z2024 u104 104),Z5584,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6647 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R (R Z7186 u82 82) u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3858,(R Z7353 u83 83),(R u65 Z221 65)⟩,⟨Z1356,Z4818,Z1356,Z1356⟩,⟨Z2262,Z5760,Z2262,Z2262⟩,⟨(R u127 Z3063 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4084 u76 76),(R (R Z7613 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5003 u76 76),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6058 u30 30),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R Z6998 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z732 15),Z4456,Z7764,(R u15 Z732 15)⟩,⟨Z1896,Z5503,Z1896,Z1896⟩,⟨(R Z2670 u20 20),Z6410,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3397,(R Z7118 u30 30),Z3397,Z3397⟩⟩,⟨⟨(R u22 Z1095 22),Z4608,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2134 u106 106),Z5621,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6721 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3635,(R Z7222 u82 82),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R (R Z7243 u30 30) u82 82),(R u1 Z4 1)⟩,⟨Z1141,Z4628,Z1141,Z1141⟩,⟨(R u42 Z2140 42),Z5644,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u88 Z2900 88),(R Z6730 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7361 u83 83),(R u65 Z233 65)⟩,⟨(R u92 Z1371 92),Z4825,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2289 u106 106),Z5779,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3085,(R Z6880 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u14 Z460 14),(R Z4100 u76 76),Z7618,(R u14 Z460 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,(R (R Z6075 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3234 63),(R Z7006 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4470,(R (R Z7776 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1906,Z5518,Z1906,Z1906⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,(R Z7126 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7263 u82 82),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4686,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2156 42),Z5694,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2953 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3971,(R Z7393 u83 83),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1469 u30 30),Z4865,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2330,Z5809,Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R Z6904 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4322,(R (R (R Z7705 u30 30) u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1765,(R Z5027 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z7026,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4510,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1944,Z5542,Z1944,Z1944⟩,⟨(R u22 Z2762 22),Z6552,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3491,Z7147,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7282 u82 82),(R u65 Z68 65)⟩,⟨Z1273,Z4720,Z1273,Z1273⟩,⟨Z2231,Z5722,Z2231,Z2231⟩,⟨Z2998,(R (R Z6829 u30 30) u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z341 79),Z4014,(R (R Z7454 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1497,Z4902,Z1497,Z1497⟩,⟨(R u14 Z2358 14),Z5860,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3177,(R Z6931 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u28 28),Z4364,(R (R Z7730 u30 30) u116 116),(R Z590 u28 28)⟩,⟨Z1814,(R Z5056 u76 76),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R Z6212 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4548,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1973 u104 104),Z5573,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2800,(R (R Z6634 u40 40) u104 104),Z2800,Z2800⟩,⟨Z3543,Z7169,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R (R Z7321 u30 30) u83 83),(R Z164 u20 20)⟩,⟨(R u92 Z1318 92),(R Z4746 u76 76),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2251,Z5748,Z2251,Z2251⟩,⟨(R u63 Z3030 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,Z4045,(R (R (R Z7581 u30 30) u40 40) u104 104),Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4976 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5998 u68 68),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3216,(R Z6986 u30 30),Z3216,Z3216⟩⟩,⟨⟨(R (R u14 Z692 14) u30 30),Z4418,(R (R Z7752 u40 40) u104 104),(R (R u14 Z692 14) u30 30)⟩,⟨Z1846,Z5462,Z1846,Z1846⟩,⟨(R u49 Z2598 49),(R Z6307 u30 30),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R (R Z7075 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1064,Z4579,Z7848,Z1064⟩,⟨Z2083,Z5599,Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R Z7193 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R (R Z7247 u30 30) u82 82),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z4636,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2144 42),Z5653,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2920 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3875,(R Z7369 u83 83),Z244⟩,⟨(R u92 (R u84 Z1422 84) 92),Z4838,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2293 u76 76),Z5783,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3095 u28 28),(R Z6884 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4108 u76 76),(R Z7630 u116 116),(R u14 Z471 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5013 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2493,Z6094,Z2493,Z2493⟩,⟨(R u63 Z3241 63),Z7012,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4478,(R (R Z7780 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1922,Z5522,Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R (R (R Z6508 u30 30) u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7269 u82 82) u116 116),Z35⟩,⟨Z1235,Z4694,Z1235,Z1235⟩,⟨Z2210,Z5703,Z2210,Z2210⟩,⟨Z2961,(R (R Z6763 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3992,(R Z7412 u30 30),(R (R Z298 u78 78) u86 86)⟩,⟨Z1479,Z4871,Z1479,Z1479⟩,⟨Z2344,Z5813,Z2344,Z2344⟩,⟨(R u63 Z3139 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4332,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),(R u79 Z551 79)⟩,⟨Z1788,(R Z5034 u76 76),Z1788,Z1788⟩,⟨(R u113 Z2529 113),(R Z6158 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z7030,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4518,Z7808,(R u15 Z766 15)⟩,⟨Z1955,Z5547,Z1955,Z1955⟩,⟨(R u22 Z2768 22),Z6566,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3498,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7286 u82 82),(R u1 Z91 1)⟩,⟨Z1283,Z4728,Z1283,Z1283⟩,⟨Z2238,Z5729,Z2238,Z2238⟩,⟨Z3009,(R (R Z6837 u30 30) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z349,Z4026,(R (R Z7468 u40 40) u104 104),Z349⟩,⟨Z1533,(R Z4957 u76 76),Z1533,Z1533⟩,⟨Z2362,Z5866,Z2362,Z2362⟩,⟨(R Z3200 u30 30),Z6937,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4374,Z7735,(R u15 (R u14 Z621 14) 15)⟩,⟨Z1820,Z5421,Z1820,Z1820⟩,⟨(R u49 Z2546 49),(R Z6230 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z935,Z4555,(R (R (R Z7831 u40 40) u104 104) u116 116),Z935⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R Z2804 u86 86),(R (R Z6639 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3561,(R (R Z7173 u82 82) u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R (R Z7343 u30 30) u83 83),Z194⟩,⟨(R u92 Z1326 92),(R Z4750 u76 76),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u42 Z2255 42),Z5752,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3049 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u76 76),(R Z7586 u30 30),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4982 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6014 u68 68),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3220,(R Z6990 u30 30),Z3220,Z3220⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4432,(R Z7756 u116 116),(R (R u14 Z696 14) u30 30)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5472,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩,⟨⟨(R Z1071 u86 86),Z4584,(R Z7852 u116 116),(R Z1071 u86 86)⟩,⟨(R u42 Z2093 42),Z5606,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z2852 127),Z6694,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R (R Z7199 u82 82) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7253 u82 82),(R u65 Z22 65)⟩,⟨(R Z1181 u83 83),Z4646,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u42 Z2148 42),Z5661,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2929 49),(R Z6746 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3879,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u14 Z258 14)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z4856,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2303,Z5787,Z2303,Z2303⟩,⟨(R u92 Z3101 92),(R (R Z6894 u40 40) u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R Z4118 u76 76),(R Z7692 u30 30),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1735,(R Z5018 u76 76),Z1735,Z1735⟩,⟨(R Z2502 u104 104),Z6110,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3249 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4490,Z7789,(R u79 Z751 79)⟩,⟨Z1930,Z5533,Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R Z6525 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨Z1247,Z4704,Z1247,Z1247⟩,⟨Z2217,Z5713,Z2217,Z2217⟩,⟨(R u42 Z2977 42),(R (R Z6782 u30 30) u68 68),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3996,(R Z7440 u30 30),(R u15 Z305 15)⟩,⟨Z1483,Z4882,Z1483,Z1483⟩,⟨(R u42 Z2349 42),Z5831,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3153 127),(R Z6916 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4346,(R Z7721 u30 30),(R Z562 u76 76)⟩,⟨Z1798,(R Z5045 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2533 113),(R Z6184 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z7034 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4532,(R (R Z7819 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1959,Z5554,Z1959,Z1959⟩,⟨Z2774,(R (R Z6603 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3525,Z7159,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R Z7290 u82 82) u116 116),(R u1 Z104 1)⟩,⟨Z1288,(R Z4737 u76 76),Z1288,Z1288⟩,⟨(R u42 Z2243 42),Z5740,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3015 u106 106),(R Z6842 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4033,(R (R Z7472 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R Z1549 u78 78),(R Z4967 u76 76),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u42 (R u14 Z2366 14) 42),Z5870,(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4384,(R (R Z7741 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1827,Z5428,Z1827,Z1827⟩,⟨(R u49 Z2550 49),(R Z6260 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,(R (R Z7057 u30 30) u83 83),Z3316,Z3316⟩⟩,⟨⟨(R Z940 u20 20),Z4568,Z7836,(R Z940 u20 20)⟩,⟨Z2015,Z5581,Z2015,Z2015⟩,⟨(R u63 Z2811 63),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3832,(R (R Z7349 u30 30) u83 83),(R u1 Z211 1)⟩,⟨(R Z1339 u82 82),Z4815,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2259,Z5757,Z2259,Z2259⟩,⟨(R u127 Z3057 127),(R Z6870 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u76 76),Z7595,(R u65 Z441 65)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z4993 u76 76),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6040 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6995,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),Z4450,(R Z7760 u116 116),(R u15 Z728 15)⟩,⟨Z1892,Z5484,Z1892,Z1892⟩,⟨Z2652,Z6342,Z2652,Z2652⟩,⟨Z3393,(R (R Z7100 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u22 Z1082 22),Z4592,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2130 u106 106),Z5615,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2870,(R (R Z6714 u68 68) u82 82),Z2870,Z2870⟩,⟨Z3620,(R Z7217 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R u88 Z1216 88),Z4679,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2152 42),Z5669,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2943 113),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z3885,(R Z7387 u83 83),(R u22 (R u14 Z264 14) 22)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z4860,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2326,Z5803,Z2326,Z2326⟩,⟨(R u92 Z3113 92),(R Z6898 u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4315,(R Z7696 u30 30),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),(R Z5023 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),Z6130,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7022,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4500,(R Z7794 u116 116),Z758⟩,⟨Z1934,Z5538,Z1934,Z1934⟩,⟨Z2750,(R (R Z6542 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3465,Z7141,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z7278 u82 82),(R u1 Z43 1)⟩,⟨Z1260,Z4712,Z1260,Z1260⟩,⟨Z2224,Z5717,Z2224,Z2224⟩,⟨(R u42 Z2984 42),(R (R Z6790 u68 68) u116 116),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,Z7444,(R u79 Z328 79)⟩,⟨Z1493,Z4898,Z1493,Z1493⟩,⟨(R u42 Z2353 42),Z5837,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3164 127),(R Z6922 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,Z4354,(R Z7725 u30 30),Z580⟩,⟨Z1808,(R Z5052 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7038 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4540,(R (R Z7823 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨Z2790,Z6628,Z2790,Z2790⟩,⟨Z3536,(R Z7164 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7297 u83 83),Z146⟩,⟨Z1308,(R Z4741 u76 76),Z1308,Z1308⟩,⟨Z2247,Z5744,Z2247,Z2247⟩,⟨(R u63 Z3019 63),(R Z6847 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4038,(R Z7483 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1553,(R Z4971 u76 76),Z1553,Z1553⟩,⟨Z2377,(R (R Z5962 u68 68) u82 82),Z2377,Z2377⟩,⟨Z3212,Z6966,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4404,(R (R Z7748 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1834,Z5439,Z1834,Z1834⟩,⟨(R u113 Z2575 113),(R Z6276 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z7066 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1027 22),Z4575,(R Z7841 u116 116),(R u22 Z1027 22)⟩,⟨(R Z2025 u104 104),Z5585,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,(R (R Z7187 u82 82) u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u65 Z225 65)⟩,⟨Z1361,Z4820,Z1361,Z1361⟩,⟨Z2273,Z5765,Z2273,Z2273⟩,⟨Z3068,(R Z6876 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4086 u76 76),(R (R Z7614 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5004 u76 76),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6060 u30 30),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,Z6999,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z735 15),Z4458,Z7765,(R u15 Z735 15)⟩,⟨Z1897,Z5504,Z1897,Z1897⟩,⟨(R Z2671 u20 20),(R (R Z6422 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3399,(R (R (R Z7121 u30 30) u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4610,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2135,Z5622,Z2135,Z2135⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,(R (R Z7224 u82 82) u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z7244 u30 30) u82 82),(R u1 Z6 1)⟩,⟨Z1142,Z4632,Z1142,Z1142⟩,⟨(R u42 Z2141 42),Z5647,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6731 u68 68) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u65 Z237 65)⟩,⟨(R u92 Z1377 92),Z4834,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5780,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3092,(R (R Z6881 u68 68) u116 116),Z3092,Z3092⟩⟩,⟨⟨Z462,(R Z4104 u76 76),Z7619,Z462⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u40 40),Z6082,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4472,(R (R Z7777 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1918,Z5519,Z1918,Z1918⟩,⟨(R u49 Z2707 49),(R Z6496 u30 30),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3439,(R Z7127 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7264 u82 82),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4688,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,Z5699,Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3974 u76 76),(R Z7394 u83 83),(R Z295 u78 78)⟩,⟨(R Z1470 u30 30),Z4866,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2338,Z5810,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R (R Z6906 u30 30) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4326,(R (R (R Z7712 u30 30) u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1770,(R Z5028 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2526 113),Z6146,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z7027,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4512,(R (R Z7801 u40 40) u104 104),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),Z5543,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2764,Z6554,Z2764,Z2764⟩,⟨Z3493,(R (R Z7152 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7283 u82 82),(R u65 Z70 65)⟩,⟨Z1274,Z4722,Z1274,Z1274⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3002,(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z4016,(R Z7458 u116 116),(R u79 Z343 79)⟩,⟨Z1499,Z4903,Z1499,Z1499⟩,⟨(R u42 Z2359 42),Z5863,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3194,Z6933,Z3194,Z3194⟩⟩,⟨⟨(R Z591 u28 28),Z4366,(R (R Z7731 u30 30) u116 116),(R Z591 u28 28)⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R Z6220 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7047 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u22 Z882 22),Z4550,(R (R Z7828 u40 40) u104 104),(R u22 Z882 22)⟩,⟨(R Z1974 u104 104),Z5574,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2801 u86 86),(R (R Z6635 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3553,(R Z7170 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R (R (R Z7325 u40 40) u83 83) u104 104),(R Z165 u20 20)⟩,⟨Z1320,(R Z4747 u76 76),Z1320,Z1320⟩,⟨Z2252,Z5749,Z2252,Z2252⟩,⟨(R u63 Z3031 63),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4046,(R Z7583 u30 30),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4977 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R (R Z6002 u40 40) u68 68) u104 104),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3217,(R Z6987 u30 30),Z3217,Z3217⟩⟩,⟨⟨(R u14 Z693 14),Z4422,(R (R Z7753 u40 40) u104 104),(R u14 Z693 14)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5464,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2607 49),Z6310,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z7077,Z3327,Z3327⟩⟩,⟨⟨Z1065,Z4580,(R Z7849 u116 116),Z1065⟩,⟨(R u42 Z2084 42),Z5602,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2847 127),Z6658,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),Z4638,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2145 42),Z5654,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2921 49),(R Z6742 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3876,(R (R (R Z7370 u40 40) u83 83) u104 104),Z247⟩,⟨(R u92 Z1424 92),Z4849,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5784,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R Z6885 u83 83),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R Z4110 u76 76),(R Z7631 u116 116),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5015 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2496,Z6098,Z2496,Z2496⟩,⟨(R u63 Z3244 63),Z7014,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4480,Z7782,(R u79 Z748 79)⟩,⟨Z1923,Z5528,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R Z6516 u30 30),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,Z7132,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7270 u82 82),(R u1 Z36 1)⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨Z2211,Z5708,Z2211,Z2211⟩,⟨Z2965,(R (R (R Z6768 u30 30) u68 68) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3993,(R Z7434 u30 30),(R (R Z299 u78 78) u86 86)⟩,⟨Z1480,Z4872,Z1480,Z1480⟩,⟨Z2345,Z5814,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6912 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4334,(R (R (R Z7716 u30 30) u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1789,(R Z5035 u76 76),Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z6162,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7031 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),Z4520,Z7813,(R u15 Z767 15)⟩,⟨Z1956,Z5548,Z1956,Z1956⟩,⟨(R u22 Z2769 22),(R (R Z6574 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3500,(R (R Z7156 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R Z7287 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z1285,Z4730,Z1285,Z1285⟩,⟨Z2240,Z5730,Z2240,Z2240⟩,⟨(R Z3012 u106 106),(R (R Z6838 u30 30) u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,Z4028,(R (R Z7469 u40 40) u104 104),Z353⟩,⟨Z1539,(R Z4962 u76 76),Z1539,Z1539⟩,⟨(R u14 Z2363 14),Z5867,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3201 u30 30),(R (R Z6939 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4378,Z7736,(R u15 (R u14 Z622 14) 15)⟩,⟨Z1821,Z5422,Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R Z6232 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),(R Z7051 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z937,Z4556,(R (R Z7832 u40 40) u104 104),Z937⟩,⟨(R Z1998 u40 40),Z5578,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2805 u86 86),(R (R Z6640 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3564,(R (R Z7175 u82 82) u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R (R Z7345 u30 30) u83 83),(R u1 Z200 1)⟩,⟨(R u92 Z1327 92),Z4799,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u42 Z2256 42),Z5753,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3050 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4064 u76 76),(R Z7587 u30 30),(R u65 Z434 65)⟩,⟨Z1606,(R Z4987 u76 76),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z6991 u30 30),Z3221,Z3221⟩⟩,⟨⟨(R (R u14 Z697 14) u30 30),Z4436,Z7757,(R (R u14 Z697 14) u30 30)⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6334,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z7096 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z1072 u86 86),Z4586,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,Z5607,Z2121,Z2121⟩,⟨Z2855,Z6696,Z2855,Z2855⟩,⟨Z3617,(R Z7200 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R (R Z7254 u82 82) u116 116),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4648,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u42 Z2149 42),Z5663,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2930 49),(R Z6747 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3880,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z4857,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2304,Z5788,Z2304,Z2304⟩,⟨(R u92 Z3107 92),Z6895,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4119 u76 76),(R Z7693 u30 30),(R (R Z506 u76 76) u78 78)⟩,⟨Z1750,(R Z5019 u76 76),Z1750,Z1750⟩,⟨Z2503,Z6118,Z2503,Z2503⟩,⟨(R u127 Z3250 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4494,(R Z7791 u116 116),(R u79 Z752 79)⟩,⟨Z1931,Z5534,Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z6526 u30 30),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z1248,Z4706,Z1248,Z1248⟩,⟨Z2218,Z5714,Z2218,Z2218⟩,⟨Z2978,(R Z6783 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R (R Z7441 u30 30) u116 116),(R u15 Z308 15)⟩,⟨Z1490,Z4890,Z1490,Z1490⟩,⟨Z2350,Z5832,Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R Z6917 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4348,(R Z7722 u30 30),Z567⟩,⟨Z1799,(R Z5047 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2534 113),(R (R Z6190 u30 30) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7035 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4534,(R (R (R Z7820 u40 40) u104 104) u116 116),(R (R Z810 u76 76) u78 78)⟩,⟨Z1960,Z5555,Z1960,Z1960⟩,⟨Z2781,Z6608,Z2781,Z2781⟩,⟨Z3527,(R Z7160 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7291 u82 82) u116 116),(R u65 Z127 65)⟩,⟨Z1296,(R Z4738 u76 76),Z1296,Z1296⟩,⟨(R u42 Z2244 42),Z5741,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3016 u106 106),(R Z6843 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4034,(R (R Z7473 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z4968 u76 76),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u42 (R u14 Z2367 14) 42),Z5871,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨Z3209,Z6945,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),Z4392,Z7743,(R u79 Z656 79)⟩,⟨Z1828,Z5429,Z1828,Z1828⟩,⟨(R u49 Z2551 49),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R Z7058 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R Z941 u20 20),Z4570,(R Z7837 u116 116),(R Z941 u20 20)⟩,⟨Z2016,Z5582,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R (R Z6645 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3574,(R (R Z7183 u82 82) u83 83),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3847,(R (R Z7351 u30 30) u83 83),(R u1 Z212 1)⟩,⟨Z1341,Z4816,Z1341,Z1341⟩,⟨Z2260,Z5758,Z2260,Z2260⟩,⟨(R u127 Z3061 127),(R Z6873 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u76 76),Z7596,(R u65 Z446 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4998 u76 76),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6042,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,Z6996,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z730 15),Z4452,Z7762,(R u15 Z730 15)⟩,⟨Z1893,Z5495,Z1893,Z1893⟩,⟨Z2664,Z6346,Z2664,Z2664⟩,⟨Z3394,Z7102,Z3394,Z3394⟩⟩,⟨⟨(R u22 Z1083 22),Z4600,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2131 u106 106),Z5616,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u40 40),(R Z6716 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,(R Z7218 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7260 u82 82),(R u65 Z27 65)⟩,⟨(R u88 Z1217 88),Z4680,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2153 42),Z5675,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2946 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3886,(R Z7388 u83 83),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z4862,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2327,Z5805,Z2327,Z2327⟩,⟨(R u92 Z3116 92),Z6899,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4316,(R (R (R Z7698 u30 30) u40 40) u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨Z1761,(R Z5024 u76 76),Z1761,Z1761⟩,⟨(R u49 Z2514 49),Z6138,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4502,(R (R Z7797 u40 40) u104 104),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1941,Z5539,Z1941,Z1941⟩,⟨Z2753,(R (R Z6543 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3467,Z7144,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7279 u82 82),(R u1 Z44 1)⟩,⟨Z1262,Z4714,Z1262,Z1262⟩,⟨Z2225,Z5719,Z2225,Z2225⟩,⟨Z2987,(R Z6791 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z331 79),Z4008,(R (R Z7446 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1494,Z4899,Z1494,Z1494⟩,⟨(R u42 Z2354 42),Z5857,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3165 127),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z587,Z4356,(R Z7726 u30 30),Z587⟩,⟨Z1809,(R Z5053 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2538 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R (R Z7042 u30 30) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4542,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1970,Z5562,Z1970,Z1970⟩,⟨Z2791,(R (R Z6630 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3538,Z7165,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z152,Z3800,(R (R (R Z7300 u40 40) u83 83) u104 104),Z152⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4742 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨(R u63 Z3023 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4040,Z7485,(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4973 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2382,(R Z5970 u68 68),Z2382,Z2382⟩,⟨Z3213,(R Z6968 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),Z4406,(R (R Z7749 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1838,Z5454,Z1838,Z1838⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6280 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3321,(R Z7067 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z1037,Z4576,(R Z7843 u116 116),Z1037⟩,⟨(R Z2027 u104 104),Z5586,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7189 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R Z7356 u83 83),(R u65 Z226 65)⟩,⟨(R Z1364 u28 28),Z4822,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z5775,Z2274,Z2274⟩,⟨Z3071,(R Z6877 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4088 u76 76),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z452 65)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5006 u76 76),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨Z3229,Z7000,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z738 15),Z4460,(R Z7766 u116 116),(R u15 Z738 15)⟩,⟨Z1899,Z5506,Z1899,Z1899⟩,⟨(R Z2672 u20 20),(R (R Z6423 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3432,(R Z7123 u30 30),Z3432,Z3432⟩⟩,⟨⟨(R (R u22 Z1099 22) u24 24),Z4612,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u42 Z2137 42),Z5639,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6726 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3641,(R Z7225 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R (R (R Z7245 u30 30) u82 82) u116 116),(R u1 Z7 1)⟩,⟨(R Z1151 u24 24),Z4634,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2142 42),Z5649,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2912,(R Z6735 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z7366 u83 83),(R u65 Z238 65)⟩,⟨(R Z1393 u83 83),Z4835,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5781,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3093 u28 28),(R (R Z6882 u68 68) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4106 u76 76),Z7625,(R u42 Z463 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u40 40),Z6086,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3237 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4474,(R (R Z7778 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1919,Z5520,Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R (R (R Z6506 u30 30) u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R u88 Z1228 88),Z4690,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2197,Z5700,Z2197,Z2197⟩,⟨(R u113 Z2956 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z3976 u76 76),(R (R Z7395 u83 83) u116 116),(R Z296 u86 86)⟩,⟨(R Z1471 u30 30),Z4867,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2342,Z5811,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4328,(R (R (R Z7713 u30 30) u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1786,(R Z5032 u76 76),Z1786,Z1786⟩,⟨(R u113 Z2527 113),Z6150,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7028 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4514,(R (R Z7802 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1949,Z5545,Z1949,Z1949⟩,⟨(R u22 Z2766 22),(R Z6558 u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3495,(R (R Z7153 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3762,(R (R Z7284 u82 82) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z1280,Z4724,Z1280,Z1280⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨Z3004,(R (R Z6834 u30 30) u68 68),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),Z4018,Z7459,(R u79 Z344 79)⟩,⟨Z1527,(R Z4952 u76 76),Z1527,Z1527⟩,⟨(R u42 Z2360 42),Z5864,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3198,(R Z6935 u30 30),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4368,(R Z7732 u30 30),Z618⟩,⟨Z1817,Z5419,Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z7048 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4552,(R (R Z7829 u40 40) u104 104),(R Z888 u20 20)⟩,⟨Z1975,Z5575,Z1975,Z1975⟩,⟨(R Z2802 u86 86),(R (R Z6636 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3555,(R Z7171 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3826,(R Z7330 u83 83),(R Z166 u20 20)⟩,⟨Z1321,(R Z4748 u76 76),Z1321,Z1321⟩,⟨(R u42 Z2253 42),Z5750,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3037 63),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4047,(R Z7584 u30 30),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4978 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2398 u78 78),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3218,(R Z6988 u30 30),Z3218,Z3218⟩⟩,⟨⟨(R (R u14 Z694 14) u30 30),Z4426,Z7754,(R (R u14 Z694 14) u30 30)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5470,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2608 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3328,Z7078,Z3328,Z3328⟩⟩,⟨⟨Z1069,Z4581,(R Z7850 u116 116),Z1069⟩,⟨(R u42 Z2089 42),Z5604,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2849 127),Z6688,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z7196 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7251 u82 82),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),Z4640,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2146 42),Z5659,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2926 49),(R Z6744 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3877,(R (R (R Z7377 u40 40) u83 83) u104 104),(R u14 Z249 14)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z4850,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2295,Z5785,Z2295,Z2295⟩,⟨(R Z3097 u28 28),(R Z6890 u30 30),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4114 u76 76),(R (R (R Z7690 u30 30) u40 40) u104 104),(R u42 Z475 42)⟩,⟨Z1712,(R Z5016 u76 76),Z1712,Z1712⟩,⟨Z2499,(R Z6102 u82 82),Z2499,Z2499⟩,⟨(R u63 Z3247 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4482,Z7783,(R u79 Z749 79)⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R Z6520 u30 30),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z1239,Z4698,Z1239,Z1239⟩,⟨Z2212,Z5709,Z2212,Z2212⟩,⟨(R u42 Z2968 42),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z300,Z3994,(R (R (R Z7437 u30 30) u40 40) u104 104),Z300⟩,⟨Z1481,Z4874,Z1481,Z1481⟩,⟨Z2347,Z5816,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4336,(R (R (R Z7717 u30 30) u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1796,(R Z5043 u76 76),Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6166,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7032,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4522,(R Z7815 u116 116),(R u15 Z768 15)⟩,⟨Z1957,Z5549,Z1957,Z1957⟩,⟨(R u22 Z2771 22),(R (R Z6575 u40 40) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3505,(R (R Z7157 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7288 u82 82),(R u1 Z101 1)⟩,⟨Z1286,Z4732,Z1286,Z1286⟩,⟨Z2241,Z5731,Z2241,Z2241⟩,⟨Z3013,(R Z6839 u68 68),Z3013,Z3013⟩⟩,⟨⟨Z354,Z4030,(R (R Z7470 u40 40) u104 104),Z354⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z4963 u76 76),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u14 Z2364 14),Z5868,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3202 u30 30),Z6941,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4381,Z7739,(R u15 Z630 15)⟩,⟨Z1822,Z5423,Z1822,Z1822⟩,⟨(R u49 Z2548 49),(R (R Z6252 u30 30) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R Z7052 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z938 u20 20),Z4558,Z7833,(R Z938 u20 20)⟩,⟨(R Z2001 u40 40),Z5579,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2806,Z2806⟩,⟨Z3566,(R (R (R Z7177 u30 30) u82 82) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),(R u1 Z201 1)⟩,⟨(R u92 Z1330 92),Z4812,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u42 Z2257 42),Z5755,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3051 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4068 u76 76),(R (R Z7590 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z4988 u76 76),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z6993,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),Z4440,Z7758,(R u15 Z726 15)⟩,⟨Z1873,Z5477,Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩,⟨⟨(R Z1074 u86 86),Z4588,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z5608,Z2122,Z2122⟩,⟨Z2859,(R Z6706 u116 116),Z2859,Z2859⟩,⟨Z3618,(R Z7201 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R Z7255 u82 82),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4676,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u42 Z2150 42),Z5667,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2932 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3881,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u14 Z262 14)⟩,⟨(R u92 Z1433 92),Z4858,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2318,Z5792,Z2318,Z2318⟩,⟨Z3109,Z6896,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4120 u76 76),(R (R Z7694 u30 30) u116 116),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1751,(R Z5020 u76 76),Z1751,Z1751⟩,⟨(R Z2504 u104 104),Z6120,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4496,Z7792,(R u79 Z754 79)⟩,⟨Z1932,Z5536,Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R Z6532 u30 30),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R (R Z7138 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z41 1)⟩,⟨Z1254,Z4708,Z1254,Z1254⟩,⟨Z2219,Z5715,Z2219,Z2219⟩,⟨(R u42 Z2979 42),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R Z7442 u30 30),(R u15 Z309 15)⟩,⟨Z1491,Z4891,Z1491,Z1491⟩,⟨Z2351,Z5833,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6919 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z574,Z4350,(R Z7723 u30 30),Z574⟩,⟨Z1800,(R Z5048 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2535 113),(R (R Z6192 u30 30) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z7036,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z811,Z4536,(R (R Z7821 u40 40) u104 104),Z811⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨Z2782,Z6614,Z2782,Z2782⟩,⟨Z3528,Z7162,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7292 u82 82),(R u65 Z129 65)⟩,⟨Z1297,(R Z4739 u76 76),Z1297,Z1297⟩,⟨(R u42 Z2245 42),Z5742,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3017 u106 106),(R Z6844 u68 68),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4035,Z7479,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4969 u76 76),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u14 Z2368 14),Z5872,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3210,(R Z6960 u30 30),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),Z4398,Z7744,(R u79 Z657 79)⟩,⟨Z1832,Z5430,Z1832,Z1832⟩,⟨(R u113 Z2572 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z1023,Z4572,Z7838,Z1023⟩,⟨Z2019,Z5583,Z2019,Z2019⟩,⟨(R u63 Z2815 63),(R (R Z6646 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3854,(R (R Z7352 u30 30) u83 83),(R u1 Z213 1)⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨Z2261,Z5759,Z2261,Z2261⟩,⟨(R u127 Z3062 127),(R Z6874 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4082 u76 76),Z7604,(R u65 Z447 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5002 u76 76),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z6997,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z731 15),Z4454,(R Z7763 u116 116),(R u15 Z731 15)⟩,⟨Z1894,Z5502,Z1894,Z1894⟩,⟨(R Z2669 u20 20),(R Z6408 u30 30),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3395,(R Z7104 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u22 Z1086 22),Z4604,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2133 u106 106),Z5619,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2881 u24 24),(R (R Z6720 u30 30) u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3633,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7261 u82 82),(R u65 Z28 65)⟩,⟨(R u88 Z1218 88),Z4682,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2154 42),Z5676,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2947 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z277,Z3895,(R Z7390 u83 83),Z277⟩,⟨Z1447,Z4863,Z1447,Z1447⟩,⟨Z2328,Z5806,Z2328,Z2328⟩,⟨(R Z3118 u116 116),Z6900,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4318,(R Z7700 u30 30),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1762 u106 106),(R Z5025 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2515 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z7024 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4506,(R (R Z7798 u40 40) u104 104),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1942,Z5540,Z1942,Z1942⟩,⟨Z2755,Z6548,Z2755,Z2755⟩,⟨Z3488,(R (R Z7145 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R (R Z7280 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z1267,Z4715,Z1267,Z1267⟩,⟨Z2229,Z5720,Z2229,Z2229⟩,⟨Z2992,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z4010,(R Z7450 u116 116),(R u79 Z335 79)⟩,⟨Z1495,Z4900,Z1495,Z1495⟩,⟨(R u42 (R u14 Z2355 14) 42),Z5858,(R u42 (R u14 Z2355 14) 42),(R u42 (R u14 Z2355 14) 42)⟩,⟨(R u127 Z3166 127),(R Z6927 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4360,(R Z7728 u30 30),(R Z588 u28 28)⟩,⟨Z1812,(R Z5054 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2540 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7043 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4544,(R (R Z7825 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1971 u104 104),Z5564,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2793,(R (R Z6631 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3540,Z7166,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3810,(R Z7302 u83 83),Z159⟩,⟨(R u92 Z1315 92),(R Z4743 u76 76),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2249,Z5746,Z2249,Z2249⟩,⟨(R u63 Z3024 63),(R Z6851 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4042,(R Z7486 u116 116),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4974 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2388,(R (R Z5988 u30 30) u68 68),Z2388,Z2388⟩,⟨Z3214,(R Z6982 u30 30),Z3214,Z3214⟩⟩,⟨⟨(R Z669 u78 78),Z4408,(R (R Z7750 u40 40) u104 104),(R Z669 u78 78)⟩,⟨(R Z1839 u40 40),Z5455,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2594,(R Z6292 u83 83),Z2594,Z2594⟩,⟨Z3324,Z7069,Z3324,Z3324⟩⟩,⟨⟨Z1049,Z4577,Z7845,Z1049⟩,⟨(R Z2028 u104 104),Z5594,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R (R Z7191 u30 30) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3863,(R Z7357 u83 83),(R u65 Z227 65)⟩,⟨(R Z1366 u28 28),Z4823,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2276,Z5776,Z2276,Z2276⟩,⟨Z3073,(R (R Z6878 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨Z455,(R Z4092 u76 76),(R (R Z7616 u40 40) u104 104),Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u40 40),(R (R Z6073 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3232 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4466,(R Z7767 u116 116),(R u15 Z739 15)⟩,⟨Z1900,Z5510,Z1900,Z1900⟩,⟨(R Z2673 u20 20),Z6434,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3433,(R Z7124 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4616,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u42 Z2138 42),Z5640,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6728 u68 68) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3642,(R (R Z7238 u30 30) u82 82),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38964 ok38964)
