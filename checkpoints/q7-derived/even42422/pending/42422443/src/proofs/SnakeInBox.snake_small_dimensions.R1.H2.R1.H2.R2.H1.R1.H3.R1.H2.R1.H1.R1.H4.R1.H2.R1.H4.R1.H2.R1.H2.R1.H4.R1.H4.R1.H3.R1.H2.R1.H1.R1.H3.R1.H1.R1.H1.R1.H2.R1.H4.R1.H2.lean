import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s31768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557896908816) (lf 90117) (lf 90117)) (node (lf 126456052433030) (lf 1099000916973879352) (lf 126456052433030) (lf 126456052433030)) (node (lf 16443416725) (lf 8707854076080038838292) (lf 16443416725) (lf 16443416725)) (lf 16712130803)) (node (node (lf 11476770955) (lf 1425454) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322962) (lf 7748299118475156291592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103053766813) (lf 990885382684278826) (lf 139103053766813) (lf 139103053766813)) (lf 139105067245757)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 9003001974662858768392) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 8560172053591711318066) (lf 16577798375) (lf 16577798375)) (lf 3293453)) (node (node (lf 86322065875085) (lf 1004418175557320724) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 945837291111481364) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 8707908146763358076998) (lf 7449731119) (lf 7449731119)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 95667980976156) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1099000917779185732) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101255893) (lf 134148203610148) (lf 15101255893) (lf 15101255893)) (lf 13872528070710259515448)) (node (node (lf 1206980094371930116) (lf 136351656640566) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852204053) (lf 1098953083654012936) (lf 7852204053) (lf 7852204053)) (node (lf 1843423) (lf 909828284765110320) (lf 1843423) (lf 1843423)) (lf 9445872513900345000124)) (node (node (lf 116558702747794) (lf 860285394489851912) (lf 116558702747794) (lf 116558702747794)) (node (lf 16980091037) (lf 76969035464716) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803303) (lf 7748515317645549535288) (lf 136905372803303) (lf 136905372803303)) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 111063492804644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131956429406352) (lf 990873288056373268) (lf 131956429406352) (lf 131956429406352)) (lf 132507192107241) (lf 3318163))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 15906349197) (lf 1044950575089516626) (lf 15906349197) (lf 15906349197)) (node (lf 138003542139091) (lf 1062950674377408548) (lf 138003542139091) (lf 138003542139091)) (lf 17249018089)) (node (node (lf 13892722831) (lf 2031736) (lf 13892722831) (lf 13892722831)) (node (lf 16577405111) (lf 8117369107938839773192) (lf 16577405111) (lf 16577405111)) (node (lf 942181) (lf 945863679390810160) (lf 942181) (lf 942181)) (lf 2056431)) (node (node (lf 3825377289) (lf 1098983321566609416) (lf 3825377289) (lf 3825377289)) (node (lf 1630279) (lf 945832893065068556) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9003056044246666379320) (lf 7315742795) (lf 7315742795)) (lf 3244337)) (node (node (lf 1564827) (lf 122607894986800) (lf 1564827) (lf 1564827)) (node (lf 133604958691475) (lf 7305739396888977145876) (lf 133604958691475) (lf 133604958691475)) (lf 16443662515) (lf 3342701))) (node (node (node (lf 335881) (lf 138549740404776) (lf 335881) (lf 335881)) (node (lf 62125695639569) (lf 6789032397843495747592) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555816989) (lf 1098987168514752548) (lf 53332555816989) (lf 53332555816989)) (lf 16846250171)) (node (node (lf 88520417976457) (lf 136354475212896) (lf 88520417976457) (lf 88520417976457)) (node (lf 136351858475176) (lf 9002857859474782650376) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 1044956066809086000) (lf 7852630117) (lf 7852630117)) (lf 8657969249)) (node (node (lf 12550627475) (lf 105013292859412) (lf 12550627475) (lf 12550627475)) (node (lf 180326886850568) (lf 8560181039900245147660) (lf 180326886850568) (lf 180326886850568)) (node (lf 13429788193594314408036) (lf 9002902928456405270596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)) (node (node (lf 15100813457) (lf 1044957721042681906) (lf 15100813457) (lf 15100813457)) (node (lf 51132995510293) (lf 8560172037099036901396) (lf 51132995510293) (lf 51132995510293)) (lf 139104933028069) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 1044957721713770556) (lf 57727649128485) (lf 57727649128485)) (node (lf 1761367) (lf 828755793682972708) (lf 1761367) (lf 1761367)) (lf 16577880279)) (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (node (lf 7852204083) (lf 9002677715489687502856) (lf 7852204083) (lf 7852204083)) (node (lf 139103053717661) (lf 8560181056392919564330) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719085)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 666609713080860684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1958119) (lf 9002902918560800620594) (lf 1958119) (lf 1958119)) (lf 3457297)) (node (node (lf 121508719730843) (lf 1062972117538930708) (lf 121508719730843) (lf 121508719730843)) (node (lf 16040714443) (lf 1098959680723779604) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 9002956974950468698186) (lf 16175194287) (lf 16175194287)) (lf 3342675))) (node (node (node (lf 4630683653) (lf 113260167282716) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965346314) (lf 990900782491205702) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 136354475983060) (lf 891810587452260388) (lf 136354475983060) (lf 136354475983060)) (lf 136905775554793)) (node (node (lf 86321394720901) (lf 131953878499386) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852040213) (lf 9002776794681489833992) (lf 7852040213) (lf 7852040213)) (node (lf 1843297) (lf 1062950674377408560) (lf 1843297) (lf 1843297)) (lf 1056891)) (node (node (lf 1237015) (lf 882810539452432392) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 882782497342259212) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 9002893914660080746552) (lf 132506789388457) (lf 132506789388457)) (lf 3522847)) (node (node (lf 270359) (lf 127558314950692) (lf 270359) (lf 270359)) (node (lf 50033618231379) (lf 6789203541226405904404) (lf 50033618231379) (lf 50033618231379)) (lf 16175177961) (lf 3473761))) (node (node (node (lf 13355835527) (lf 7896134290838605381660) (lf 13355835527) (lf 13355835527)) (node (lf 129754989936780) (lf 1044956072647655516) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003542139035) (lf 945859281344233508) (lf 138003542139035) (lf 138003542139035)) (lf 9445854497302812360888)) (node (node (lf 13892706439) (lf 123159530176596) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 7231952413996934955016) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 1098986069003108400) (lf 1892581) (lf 1892581)) (lf 2023647)) (node (node (lf 1261038683465875464) (lf 122604942032908) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 118211393151111) (lf 1098955282677366796) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 8560172059089269456956) (lf 16040960235) (lf 16040960235)) (lf 3408183)) (node (node (lf 1564815) (lf 122610311200816) (lf 1564815) (lf 1564815)) (node (lf 981902380739747986) (lf 9002839851673342902292) (lf 981902380739747986) (lf 981902380739747986)) (lf 16846315699) (lf 3482023))) (node (node (node (lf 79174032212100) (lf 131952670539816) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 8117197971152999383048) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 1062960569982205988) (lf 68725987057749) (lf 68725987057749)) (lf 68727732019293)) (node (node (lf 720655664502898824) (lf 138555109113976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 8560172030501967134728) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 1099008059235991600) (lf 7852564517) (lf 7852564517)) (lf 17249018097)) (node (node (lf 14698373275) (lf 860285395295158292) (lf 14698373275) (lf 14698373275)) (node (lf 1486237360290619402) (lf 8560235083095773691916) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868452) (lf 8117513256112264724548) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3457353)) (node (node (lf 11745435783) (lf 1099000916571226162) (lf 11745435783) (lf 11745435783)) (node (lf 12544308434414017740820) (lf 8560181044298291658772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9298276040563618513108) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 1004413780731969604) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430134471) (lf 103358119936036) (lf 14430134471) (lf 14430134471)) (lf 16577650871)) (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (node (lf 3422855189) (lf 828737101985251336) (lf 3422855189) (lf 3422855189)) (node (lf 1135030266232520860) (lf 882803388063301680) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653501)) (node (node (lf 5704491029) (lf 9298276029010826690656) (lf 5704491029) (lf 5704491029)) (node (lf 1548349) (lf 6936642381429482881036) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 9003056040948131495986) (lf 1908841) (lf 1908841)) (lf 3424537)) (node (node (lf 103914654638221) (lf 105015306240036) (lf 103914654638221) (lf 103914654638221)) (node (lf 8781650092016033906830) (lf 9002776801278559600660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 8707854110164899299410) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 1098987173548294214) (lf 12550758539) (lf 12550758539)) (node (lf 16644833494) (lf 1062947375842476068) (lf 16644833494) (lf 16644833494)) (lf 136905775456441)) (node (node (lf 702640716170477700) (lf 136351925076026) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437260579666835947542) (lf 882780298319101960) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12987084341976450695200) (lf 909830483788398640) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 974959)) (node (node (lf 712727) (lf 1004413776705437704) (lf 712727) (lf 712727)) (node (lf 1613893) (lf 1044912086343516172) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 8560199078488010473528) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 860288695306485802) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512451469814947858) (lf 7453286327881157722132) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1990771) (lf 3162467))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 1062977068226936936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 1098981670956531748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8255135803)) (node (node (lf 26939175854093) (lf 123159664394326) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655849) (lf 8117396129536604045320) (lf 3825655849) (lf 3825655849)) (node (lf 1990887) (lf 945866977925742640) (lf 1990887) (lf 1990887)) (lf 1827007)) (node (node (lf 1946378259) (lf 882810539720867852) (lf 1946378259) (lf 1946378259)) (node (lf 126457663250566) (lf 7305739392490930634764) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040943819) (lf 9002902924058358759484) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 270365) (lf 1004406082942500914) (lf 270365) (lf 270365)) (node (lf 1744981) (lf 7748479269057321205780) (lf 1744981) (lf 1744981)) (lf 8389599349) (lf 3252619))) (node (node (node (lf 1138699) (lf 9298113868637915480104) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 6272559592575707807752) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441861204) (lf 1098993765584617508) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727329235005)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550600218) (lf 8707754990291166740488) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 8117396152626348228658) (lf 15638241477) (lf 15638241477)) (lf 3162371)) (node (node (lf 33537050976269) (lf 1004403881905946644) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314800843) (lf 9003074034455920082956) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 8707854102468317904964) (lf 139104396091621) (lf 139104396091621)) (lf 3260747)) (node (node (lf 15503532167) (lf 1004410481391730744) (lf 15503532167) (lf 15503532167)) (node (lf 14295916693) (lf 8117477200926966628372) (lf 14295916693) (lf 14295916693)) (lf 1135041812513980628) (lf 85771570872336)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (node (lf 10920940896786848227336) (lf 1044942878508122180) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14430036119) (lf 115454224236580) (lf 14430036119) (lf 14430036119)) (lf 66528440295481)) (node (node (lf 9887580933094851559428) (lf 131953610063926) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107669) (lf 909801896485879816) (lf 4094107669) (lf 4094107669)) (node (lf 794719) (lf 1098976173398310960) (lf 794719) (lf 794719)) (lf 139104664395965)) (node (node (lf 117108525670547) (lf 105012487553032) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 7748299120674179547148) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642281) (lf 8117414170323392626744) (lf 66528037642281) (lf 66528037642281)) (lf 3375389)) (node (node (lf 121506572181645) (lf 107764957872164) (lf 121506572181645) (lf 121506572181645)) (node (lf 16175079569) (lf 882786895388868628) (lf 16175079569) (lf 16175079569)) (node (lf 62129722695729) (lf 9003056064037875679324) (lf 62129722695729) (lf 62129722695729)) (lf 3391835))) (node (node (node (lf 882786900221427845) (lf 113260167282716) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064422538) (lf 1044957722653294666) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 67626206978123) (lf 891813885987192868) (lf 67626206978123) (lf 67626206978123)) (lf 141303956283577)) (node (node (lf 5301985295) (lf 1753174) (lf 5301985295) (lf 5301985295)) (node (lf 12416639155) (lf 1044909887320358920) (lf 12416639155) (lf 12416639155)) (node (lf 15101304993) (lf 1062952873400696880) (lf 15101304993) (lf 15101304993)) (lf 2105583)) (node (node (lf 12282159239) (lf 1044957718224109576) (lf 12282159239) (lf 12282159239)) (node (lf 14228693124) (lf 828739301008605196) (lf 14228693124) (lf 14228693124)) (node (lf 1117024664621449384) (lf 9002956965054864048184) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309867)) (node (node (lf 1564833) (lf 1004423674591936554) (lf 1564833) (lf 1564833)) (node (lf 133605092925651) (lf 8707664924895688933396) (lf 133605092925651) (lf 133605092925651)) (lf 7718199347) (lf 3342691))) (node (node (node (lf 73733) (lf 117659019165736) (lf 73733) (lf 73733)) (node (lf 1071961176664260750) (lf 1099008064269221996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 1044942872669356068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980598971)) (node (node (lf 10035244966473436872712) (lf 123159932829786) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 991289) (lf 7231970428395444469768) (lf 991289) (lf 991289)) (node (lf 7315726437) (lf 990907372917112880) (lf 7315726437) (lf 7315726437)) (lf 8658067569)) (node (node (lf 10537361555) (lf 1004423672578670604) (lf 10537361555) (lf 10537361555)) (node (lf 4765294601) (lf 7748479264659274694668) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 9003074060844199149628) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 794657) (lf 1004411580500721714) (lf 794657) (lf 794657)) (node (lf 64327135158341) (lf 9002857866071852417044) (lf 64327135158341) (lf 64327135158341)) (lf 112434676557187077582389332) (lf 3506553))) (node (node (node (lf 5033271307) (lf 9298167911833444024360) (lf 5033271307) (lf 5033271307)) (node (lf 102266796662930) (lf 6936642379230459625480) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103322218715) (lf 1099005860212703268) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672121417788)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 8117513223126915891208) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099008067021611204) (lf 7305757427780161077298) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 891817739512496148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119860593516682) (lf 846758097832935444) (lf 119860593516682) (lf 119860593516682)) (node (lf 1135039063399416036) (lf 9003074065242245660740) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408207)) (node (node (lf 100067236446342) (lf 1044940129259290680) (lf 100067236446342) (lf 100067236446342)) (node (lf 16443482325) (lf 8117513229723985657876) (lf 16443482325) (lf 16443482325)) (lf 8121147495) (lf 7822176171160722800656))))) (node (node (node (node (node (lf 90119) (lf 117657408552976) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 882810542942093372) (lf 1384489) (lf 1384489)) (node (lf 134705007206549) (lf 9003001981259928535060) (lf 134705007206549) (lf 134705007206549)) (lf 16712130791)) (node (node (lf 13624254603) (lf 116559910174766) (lf 13624254603) (lf 13624254603)) (node (lf 4094107699) (lf 8117233999950018412552) (lf 4094107699) (lf 4094107699)) (node (lf 139103322218709) (lf 8560118005998136262698) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180253)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 8707908112678497615880) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257863) (lf 9002893911361545863218) (lf 15638257863) (lf 15638257863)) (lf 3326221)) (node (node (lf 103914386186389) (lf 1004423673115541524) (lf 103914386186389) (lf 103914386186389)) (node (lf 12322920488879339945998) (lf 990873288056274964) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 9003056051943247773766) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 127555698237576) (lf 909835989198389318) (lf 127555698237576) (lf 127555698237576)) (node (lf 16711868629) (lf 828760191729549348) (lf 16711868629) (lf 16711868629)) (lf 13872496543863466164280)) (node (node (lf 86321394720907) (lf 1523770) (lf 86321394720907) (lf 86321394720907)) (node (lf 4093943829) (lf 7231889363602151653384) (lf 4093943829) (lf 4093943829)) (node (lf 1827035) (lf 945857082320945200) (lf 1827035) (lf 1827035)) (lf 9445872513899808129212)) (node (node (lf 116558232961156) (lf 860288693024784392) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551150198940) (lf 801717702841630732) (lf 138551150198940) (lf 138551150198940)) (node (lf 132506789404841) (lf 8117450199120411656248) (lf 132506789404841) (lf 132506789404841)) (lf 3359007)) (node (node (lf 8117414157133615939724) (lf 122609640030244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 131956429406352) (lf 1044916484390125588) (lf 131956429406352) (lf 131956429406352)) (lf 16175194349) (lf 3375457))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (node (lf 12617859212) (lf 1044957723190165586) (lf 12617859212) (lf 12617859212)) (node (lf 121510733439131) (lf 1098979471933243428) (lf 121510733439131) (lf 121510733439131)) (lf 141303956185273)) (node (node (lf 11745222795) (lf 2064508) (lf 11745222795) (lf 11745222795)) (node (lf 12282388631) (lf 8560090965708674318344) (lf 12282388631) (lf 12282388631)) (node (lf 876647) (lf 990899676335603760) (lf 876647) (lf 876647)) (lf 2056415)) (node (node (lf 10330428900450144256008) (lf 1098953083654496264) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 5839118407) (lf 990868890009862156) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 9003074058645175894072) (lf 7315742763) (lf 7315742763)) (lf 3309873)) (node (node (lf 1826971) (lf 122608700391472) (lf 1826971) (lf 1826971)) (node (lf 133605361377491) (lf 7748461254658811691028) (lf 133605361377491) (lf 133605361377491)) (lf 16577880275) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369155862660497448) (lf 7231754255613330292744) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725718605909) (lf 945866977925742628) (lf 68725718605909) (lf 68725718605909)) (lf 16846119099)) (node (node (lf 9731940489) (lf 138553498501216) (lf 9731940489) (lf 9731940489)) (node (lf 16644513974) (lf 7453367386077380771848) (lf 16644513974) (lf 16644513974)) (node (lf 7315693637) (lf 1062970465587003440) (lf 7315693637) (lf 7315693637)) (lf 17249050873)) (node (node (lf 14698111123) (lf 122605478903828) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 9002902897670079692812) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 8117477227315245695044) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342661)) (node (node (lf 123156108116112) (lf 1098976173398417458) (lf 123156108116112) (lf 123156108116112)) (node (lf 64327672045589) (lf 9002893894868871446548) (lf 64327672045589) (lf 64327672045589)) (lf 139104933028053) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 138548129792016) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 1099000917242314812) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248672326) (lf 1098971775351734308) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577880247)) (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (node (lf 4094058533) (lf 765686706262540296) (lf 4094058533) (lf 4094058533)) (node (lf 1135030266232520916) (lf 9002902914162754109482) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719069)) (node (node (lf 1946329107) (lf 8265105228598277226574) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150620029082) (lf 666609713886167052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 9002920932959310135346) (lf 16577781959) (lf 16577781959)) (lf 3522833)) (node (node (lf 88521223348365) (lf 1098983322371915796) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197967) (lf 765693303735009300) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 9003002010946742485066) (lf 16040943823) (lf 16040943823)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 1004423676470984774) (lf 12550791339) (lf 12550791339)) (node (lf 15034138836) (lf 909824986230177828) (lf 15034138836) (lf 15034138836)) (lf 16712130805)) (node (node (lf 9731940485) (lf 136351925076026) (lf 9731940485) (lf 9731940485)) (node (lf 11363464596172407341076) (lf 801715503818473480) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1585337444088922204) (lf 1098979471933243440) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1056887)) (node (node (lf 188435) (lf 1004410478170505224) (lf 188435) (lf 188435)) (node (lf 1564859) (lf 909804095509135372) (lf 1564859) (lf 1564859)) (node (lf 136904835899561) (lf 8560181064089500958776) (lf 136904835899561) (lf 136904835899561)) (lf 3178789)) (node (node (lf 221207) (lf 134153237332004) (lf 221207) (lf 221207)) (node (lf 63228026183699) (lf 6936777493816350752788) (lf 63228026183699) (lf 63228026183699)) (lf 17248952557) (lf 3490145))) (node (node (node (lf 1237127) (lf 9150593952646429409308) (lf 1237127) (lf 1237127)) (node (lf 129754989936780) (lf 1044957723861254236) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003407855819) (lf 990895278289027108) (lf 138003407855819) (lf 138003407855819)) (lf 2056315)) (node (node (lf 13892968591) (lf 131955623329876) (lf 13892968591) (lf 13892968591)) (node (lf 3825655849) (lf 7305739390291907379208) (lf 3825655849) (lf 3825655849)) (node (lf 1925349) (lf 990900775847247920) (lf 1925349) (lf 1925349)) (lf 2023615)) (node (node (lf 1261038684136980488) (lf 860288693293219852) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 127007486173319) (lf 9002812825677532119052) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 9002893916859104002108) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 1826959) (lf 828760194346844210) (lf 1826959) (lf 1826959)) (node (lf 1089988771796639890) (lf 7231970434992514236436) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16309182643) (lf 3506545))) (node (node (node (lf 92368171745412) (lf 136350717116456) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959873587) (lf 8559919828922833928200) (lf 3959873587) (lf 3959873587)) (node (lf 53332555767837) (lf 1098989367538040868) (lf 53332555767837) (lf 53332555767837)) (lf 70926889558109)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 8707745983091911983112) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6778560549) (lf 6936804531906789441586) (lf 6778560549) (lf 6778560549)) (lf 17249018081)) (node (node (lf 8043618171440365453450) (lf 801722103908155412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246156383641610) (lf 9002956940865608237068) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 139104396091627) (lf 8560235113882099269700) (lf 139104396091627) (lf 139104396091627)) (lf 3490121)) (node (node (lf 15503581353) (lf 860290895269298232) (lf 15503581353) (lf 15503581353)) (node (lf 14832804051) (lf 8707754996888236507156) (lf 14832804051) (lf 14832804051)) (lf 1135043461982863588) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 945863686705791044) (lf 57728186064937) (lf 57728186064937)) (node (lf 16577650899) (lf 107756703318052) (lf 16577650899) (lf 16577650899)) (lf 9150697582724241866934)) (node (node (lf 15944059559947) (lf 1490998) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852154917) (lf 846751500763168776) (lf 7852154917) (lf 7852154917)) (node (lf 1135028616763703452) (lf 891810587452260400) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224522429)) (node (node (lf 172037) (lf 122605479125012) (lf 172037) (lf 172037)) (node (lf 4094124061) (lf 7231790286609372577804) (lf 4094124061) (lf 4094124061)) (node (lf 7584161895) (lf 9003074055346641010738) (lf 7584161895) (lf 7584161895)) (lf 3473689)) (node (node (lf 121506840682637) (lf 122607492284452) (lf 121506840682637) (lf 121506840682637)) (node (lf 16175079631) (lf 801722100888240148) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 9003002015344788996178) (lf 16040714415) (lf 16040714415)) (lf 3473751))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (node (lf 15772115115) (lf 1099000917913403462) (lf 15772115115) (lf 15772115115)) (node (lf 16644833492) (lf 1098976173398310948) (lf 16644833492) (lf 16644833492)) (lf 16712130745)) (node (node (lf 1171471) (lf 9150593969139103825978) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728498) (lf 891787497708060680) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1585337444088922144) (lf 945859281344233520) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 1004418174752014344) (lf 5838921751) (lf 5838921751)) (node (lf 1459221260487139332) (lf 1062926485121433612) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1080992019110461608) (lf 9002920936257845018680) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326245)) (node (node (lf 1319067) (lf 882810541734133802) (lf 1319067) (lf 1319067)) (node (lf 12470512453668838203410) (lf 7748434233061047418900) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 7852679251) (lf 3228003))) (node (node (node (lf 1140924423) (lf 1376296) (lf 1140924423) (lf 1140924423)) (node (lf 11745452175) (lf 1062977070374420584) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 891820483057057828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599027)) (node (node (lf 26939175854089) (lf 131955757547606) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 8560117987306438590472) (lf 8120639543) (lf 8120639543)) (node (lf 1990891) (lf 990902974870536240) (lf 1990891) (lf 1990891)) (lf 9445859000902036996286)) (node (node (lf 3959660571) (lf 1004410478438940684) (lf 3959660571) (lf 3959660571)) (node (lf 126458200121478) (lf 8117396131735627300876) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943787) (lf 8560280145480326545468) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 2214830097) (lf 882810542271004722) (lf 2214830097) (lf 2214830097)) (node (lf 51132995625029) (lf 8117414150532183326740) (lf 51132995625029) (lf 51132995625029)) (lf 8121131109) (lf 3375481))) (node (node (node (lf 1006739467) (lf 8265123222106065813544) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 666607514862911496) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839366271999406669852) (lf 1044956066809085988) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419804)) (node (node (lf 5570453523) (lf 131955623329876) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 9002902895471056437256) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443613413) (lf 8560118010396182773810) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 51129237020685) (lf 1004406080929234964) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 81367081975828) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177957) (lf 9003002007648207601732) (lf 16175177957) (lf 16175177957)) (lf 3293515)) (node (node (lf 12282355847) (lf 891817741928415288) (lf 12282355847) (lf 12282355847)) (node (lf 134704470319301) (lf 8560199058696801173524) (lf 134704470319301) (lf 134704470319301)) (lf 1135043461982748884) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 7822176177757792567324) (lf 1409359877) (lf 1409359877)) (node (lf 12416524425) (lf 1044957722250641476) (lf 12416524425) (lf 12416524425)) (node (lf 16577650839) (lf 120952453464100) (lf 16577650839) (lf 16577650839)) (lf 70926621122665)) (node (node (lf 1206973497100812292) (lf 136351656640566) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852236857) (lf 990866690986508296) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 846777889042399280) (lf 778331) (lf 778331)) (lf 139104127525053)) (node (node (lf 117108525670533) (lf 860280996443275272) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 8117234002149041668108) (lf 12685107357) (lf 12685107357)) (node (lf 7584161833) (lf 8560136028093227171896) (lf 7584161833) (lf 7584161833)) (lf 3391773)) (node (node (lf 121508719730837) (lf 122608700391460) (lf 121508719730837) (lf 121508719730837)) (node (lf 16107962574) (lf 891794094777827348) (lf 16107962574) (lf 16107962574)) (node (lf 13577380161132323242088) (lf 9003074078436385194076) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244381))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (node (lf 12684976269) (lf 1098989372571549770) (lf 12684976269) (lf 12684976269)) (node (lf 67626072694859) (lf 945857082320945188) (lf 67626072694859) (lf 67626072694859)) (lf 16712114409)) (node (node (lf 9731956875) (lf 1785946) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 1098953083654111240) (lf 101717107957911) (lf 101717107957911)) (node (lf 2105569) (lf 1098981670956531760) (lf 2105569) (lf 2105569)) (lf 2105567)) (node (node (lf 14429642887) (lf 1062954524547579912) (lf 14429642887) (lf 14429642887)) (node (lf 15302434948) (lf 846753699786522636) (lf 15302434948) (lf 15302434948)) (node (lf 1925227) (lf 8560280143281303289912) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 1826977) (lf 1044940128319766570) (lf 1826977) (lf 1826977)) (node (lf 118211795902611) (lf 9002812830075578630164) (lf 118211795902611) (lf 118211795902611)) (lf 16577896691) (lf 3211625))) (node (node (node (lf 2751602697) (lf 123156577386536) (lf 2751602697) (lf 2751602697)) (node (lf 26941189333009) (lf 5460866824533992112136) (lf 26941189333009) (lf 26941189333009)) (node (lf 1810525) (lf 1062957271447273508) (lf 1810525) (lf 1810525)) (lf 16846315739)) (node (node (lf 79724190736521) (lf 131956025983066) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 7305757404690416893960) (lf 8120639529) (lf 8120639529)) (node (lf 7852597349) (lf 1044950569250865200) (lf 7852597349) (lf 7852597349)) (lf 8658067553)) (node (node (lf 10537361547) (lf 1044940126306500620) (lf 10537361547) (lf 10537361547)) (node (lf 7047012361) (lf 9002857861673805905932) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234301610) (lf 7748524331441874059332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821)) (node (node (lf 6509830161) (lf 909832140035276850) (lf 6509830161) (lf 6509830161)) (node (lf 46734814781461) (lf 7305793440084505690132) (lf 46734814781461) (lf 46734814781461)) (lf 139104933028083) (lf 3539321))) (node (node (node (lf 5033517067) (lf 9150666016837537234984) (lf 5033517067) (lf 5033517067)) (node (lf 133053390700723) (lf 7231790284410349322248) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709890977949) (lf 1099008059235991588) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792886373586534460)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 8560235080896750436360) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 9002857882564526833714) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 1004411578487455764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128656686538890) (lf 882786895388770324) (lf 128656686538890) (lf 128656686538890)) (node (lf 1957999) (lf 9002920943954426413126) (lf 1957999) (lf 1957999)) (lf 3440975)) (node (node (lf 126456052433064) (lf 1044957721445335096) (lf 126456052433064) (lf 126456052433064)) (node (lf 14832803989) (lf 8560235087493820203028) (lf 14832803989) (lf 14832803989)) (lf 8121147479) (lf 95667175669776))))) (node (node (node (node (node (lf 155659) (lf 123154966773776) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 1004410481660166204) (lf 31339370061861) (lf 31339370061861)) (node (lf 134704470204565) (lf 9003056024455457079316) (lf 134704470204565) (lf 134704470204565)) (lf 16712130775)) (node (node (lf 11476787339) (lf 117659421818926) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 8559955857719852957704) (lf 3825623077) (lf 3825623077)) (node (lf 123709890928797) (lf 7305793452179133595690) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180221)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 9003056017858387312648) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908967) (lf 7453376416366379712562) (lf 1908967) (lf 1908967)) (lf 3375377)) (node (node (lf 103914386186381) (lf 1044940126843371540) (lf 103914386186381) (lf 103914386186381)) (node (lf 12322920488879339913230) (lf 1044916484390027284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 9003074066341757288518) (lf 16175194343) (lf 16175194343)) (lf 3227987))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1004413780866187334) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 846774590507466788) (lf 16711950551) (lf 16711950551)) (lf 13872528070710259417144)) (node (node (lf 9731940491) (lf 113262180548666) (lf 9731940491) (lf 9731940491)) (node (lf 7852236837) (lf 7305676339897124077576) (lf 7852236837) (lf 7852236837)) (node (lf 1827031) (lf 990893079265738800) (lf 1827031) (lf 1827031)) (lf 9335178535360133824700)) (node (node (lf 954848892909928580) (lf 1004403881100640264) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516155) (lf 828739301008506892) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 8560172056890246201400) (lf 136904835915945) (lf 136904835915945)) (lf 3408159)) (node (node (lf 8117414155484147122316) (lf 122610311200804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16107962512) (lf 1062930883168043028) (lf 16107962512) (lf 16107962512)) (lf 16175194345) (lf 3408225))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (node (lf 15839232170) (lf 1098993770618060882) (lf 15839232170) (lf 15839232170)) (node (lf 138003542139083) (lf 882808885621522468) (lf 138003542139083) (lf 138003542139083)) (lf 17249018041)) (node (node (lf 13892706443) (lf 123159127523406) (lf 13892706443) (lf 13892706443)) (node (lf 16577388723) (lf 9002812823478508863496) (lf 16577388723) (lf 16577388723)) (node (lf 942187) (lf 1044942872669356080) (lf 942187) (lf 942187)) (lf 2056383)) (node (node (lf 1261025489326342152) (lf 1099000913752653832) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 5839052807) (lf 1044912086343614476) (lf 5839052807) (lf 5839052807)) (node (lf 7449960523) (lf 7305793462074738245692) (lf 7449960523) (lf 7449960523)) (lf 3391797)) (node (node (lf 1237135) (lf 108864469516336) (lf 1237135) (lf 1237135)) (node (lf 133605092909203) (lf 8117396136133673811988) (lf 133605092909203) (lf 133605092909203)) (lf 16577880243) (lf 3441009))) (node (node (node (lf 92918464454789) (lf 119858042454056) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124826914795094032) (lf 7305541231908302716936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398294557) (lf 990902974870536228) (lf 51133398294557) (lf 51133398294557)) (lf 9298289549712696230074)) (node (node (lf 10805715085) (lf 136355548954736) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475176) (lf 7748515291257270468616) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 1098999263142838320) (lf 7315693605) (lf 7315693605)) (lf 17249050865)) (node (node (lf 12550627467) (lf 1004396185324437524) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 7748542315054057996300) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 8560199085085080240196) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375433)) (node (node (lf 1315106069458231300) (lf 1098983324385181746) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 64327135043605) (lf 7453376399873705295892) (lf 64327135043605) (lf 64327135043605)) (lf 136905641205973) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 891820491177246788) (lf 57728185999397) (lf 57728185999397)) (node (lf 12617996332616565440534) (lf 97859890708516) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577781975)) (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (node (lf 4094058517) (lf 74770012209160) (lf 4094058517) (lf 4094058517)) (node (lf 1008927827197329564) (lf 9002920928561263624234) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224719037)) (node (node (lf 1946329107) (lf 8265123246295321624660) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150619963546) (lf 6567707499954620760076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023655) (lf 9002956961756329164850) (lf 2023655) (lf 2023655)) (lf 3375385)) (node (node (lf 103914654638229) (lf 1099000914557960212) (lf 103914654638229) (lf 103914654638229)) (node (lf 16040714439) (lf 6936741465019331723284) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 9003074068540780544074) (lf 16040943791) (lf 16040943791)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 1044943978019749958) (lf 11745452171) (lf 11745452171)) (node (lf 136354475983060) (lf 990889780730806308) (lf 136354475983060) (lf 136354475983060)) (lf 136905775554745)) (node (node (lf 10537279629) (lf 138550948364346) (lf 10537279629) (lf 10537279629)) (node (lf 11363716799950966112276) (lf 828737101985349640) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1585320401457348640) (lf 882808885621522480) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1007735)) (node (node (lf 188423) (lf 891817738707189768) (lf 188423) (lf 188423)) (node (lf 1564855) (lf 945832893064970252) (lf 1564855) (lf 1564855)) (node (lf 136905372803241) (lf 8707755016679445807160) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 188431) (lf 134155384815652) (lf 188431) (lf 188431)) (node (lf 12470512453668972429395) (lf 7231925398996240449556) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 17248952553) (lf 3514795))) (node (node (node (lf 13355901063) (lf 95668786282536) (lf 13355901063) (lf 13355901063)) (node (lf 15839232140) (lf 1062972122370768988) (lf 15839232140) (lf 15839232140)) (node (lf 138003407855771) (lf 1044938474622779428) (lf 138003407855771) (lf 138003407855771)) (lf 8389615707)) (node (node (lf 7600842263877932630150) (lf 136353669906516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 466999) (lf 7453313342881852227592) (lf 466999) (lf 466999)) (node (lf 1990885) (lf 1044943972181000240) (lf 1990885) (lf 1990885)) (lf 1958111)) (node (node (lf 1261038684136964104) (lf 1004403881369075724) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 126458200178887) (lf 6936804511016068513804) (lf 126458200178887) (lf 126458200178887)) (node (lf 15906726091) (lf 8117459208518689669180) (lf 15906726091) (lf 15906726091)) (lf 3506487)) (node (node (lf 8191210140627507527822) (lf 1004403883919212594) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970819895442) (lf 7305757411287486660628) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9224480056519836713138) (lf 3539313))) (node (node (node (lf 92368641532038) (lf 138549740404776) (lf 92368641532038) (lf 92368641532038)) (node (lf 7717969971) (lf 9002641686692668473352) (lf 7717969971) (lf 7717969971)) (node (lf 68725987057693) (lf 990907372917112868) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366109)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 9002893888271801679880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906709733) (lf 7231952437086679138354) (lf 15906709733) (lf 15906709733)) (lf 17248952545)) (node (node (lf 1286173) (lf 1004400583371014164) (lf 1286173) (lf 1286173)) (node (lf 1486246157188947978) (lf 9003001976861882023948) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175177963) (lf 9002956971651933814852) (lf 16175177963) (lf 16175177963)) (lf 3162443)) (node (node (lf 12282306695) (lf 1004406083345154104) (lf 12282306695) (lf 12282306695)) (node (lf 14295916741) (lf 9002902902068126203924) (lf 14295916741) (lf 14295916741)) (lf 1135043461982863572) (lf 3506559)))) (node (node (node (node (lf 80273610948740) (lf 138548129792016) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727649128457) (lf 1004418178778546244) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134423) (lf 108856349163556) (lf 14430134423) (lf 14430134423)) (lf 2039929)) (node (node (lf 15944059559941) (lf 117659958689846) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852154901) (lf 882780298319003656) (lf 7852154901) (lf 7852154901)) (node (lf 1135030266232471708) (lf 990889780730806320) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527069)) (node (node (lf 696341) (lf 860268901815189512) (lf 696341) (lf 696341)) (node (lf 8389107771) (lf 7305577262904345001996) (lf 8389107771) (lf 8389107771)) (node (lf 8121032807) (lf 7231970454783723536440) (lf 8121032807) (lf 8121032807)) (lf 3490073)) (node (node (lf 121508719763613) (lf 122607894986788) (lf 121508719763613) (lf 121508719763613)) (node (lf 15101190289) (lf 828743699055116308) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 9003056058540317540434) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 1004418179181199434) (lf 15771984011) (lf 15771984011)) (node (lf 1794139) (lf 846777889042399268) (lf 1794139) (lf 1794139)) (lf 141303956283625)) (node (node (lf 3154255887) (lf 1687630) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 945830694041813000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 990895278289027120) (lf 1843421) (lf 1843421)) (lf 2105595)) (node (node (lf 12282159251) (lf 1004423672310235144) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 1098955282677268492) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425576) (lf 8117513249515194957880) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424553)) (node (node (lf 1319063) (lf 1004410480452206634) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421138) (lf 8117369114535909539860) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 7852679219) (lf 3260771))) (node (node (node (lf 1140924423) (lf 113260972589096) (lf 1140924423) (lf 1140924423)) (node (lf 16040452267) (lf 1099005865245966440) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 945863679390810148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 26939175837705) (lf 136353804124246) (lf 26939175837705) (lf 26939175837705)) (node (lf 466985) (lf 8707691939896383438856) (lf 466985) (lf 466985)) (node (lf 133056612319460) (lf 1044946171204288560) (lf 133056612319460) (lf 133056612319460)) (lf 2105473)) (node (node (lf 6107144219) (lf 891817738975625228) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 8560117989505461846028) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250187) (lf 9003002003250161090620) (lf 16846250187) (lf 16846250187)) (lf 3506491)) (node (node (lf 6509830173) (lf 1004410480989077554) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045651) (lf 8560136008302017871892) (lf 64327672045651) (lf 64327672045651)) (lf 8121131093) (lf 3424633))) (node (node (node (lf 1812045835) (lf 8855446054063609479208) (lf 1812045835) (lf 1812045835)) (node (lf 133602945163411) (lf 6567707497755597504520) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492372788973043740) (lf 1098999263142838308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792889672658419772)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 8560199052099731406856) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906676933) (lf 9002839868166017318962) (lf 15906676933) (lf 15906676933)) (lf 3227907)) (node (node (lf 51131384569877) (lf 882810540257738772) (lf 51131384569877) (lf 51131384569877)) (node (lf 129206509461643) (lf 801722100888141844) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517101) (lf 8707908145663846449220) (lf 16980517101) (lf 16980517101)) (lf 3342667)) (node (node (lf 15503646895) (lf 1004411580903374904) (lf 15503646895) (lf 15503646895)) (node (lf 134704470319253) (lf 8707773011286746021908) (lf 134704470319253) (lf 134704470319253)) (lf 2023543) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 8043537106642709839900) (lf 2483101701) (lf 2483101701)) (node (lf 15637881001) (lf 1062972120760156228) (lf 15637881001) (lf 15637881001)) (node (lf 118211661586583) (lf 127550328537124) (lf 118211661586583) (lf 118211661586583)) (lf 66528306077753)) (node (node (lf 1206980094371930122) (lf 138550679928886) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3825508373) (lf 1044909887320260616) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 882806686598234160) (lf 778327) (lf 778327)) (lf 9445872513900345131228)) (node (node (lf 85771907383428) (lf 1004396184519131144) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091067) (lf 8707529812508821061644) (lf 16980091067) (lf 16980091067)) (node (lf 8121032745) (lf 9002857885863061717048) (lf 8121032745) (lf 8121032745)) (lf 3440925)) (node (node (lf 6936696433977169445004) (lf 108864469516324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15034073232) (lf 909808493555744788) (lf 15034073232) (lf 15034073232)) (node (lf 13577380161132323242032) (lf 9003074085033454960744) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3277149))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 15906349227) (lf 1099000918181838922) (lf 15906349227) (lf 15906349227)) (node (lf 104576584825608357357961242) (lf 990893079265738788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905641238713)) (node (node (lf 9731956871) (lf 1835104) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 6789203534629336137736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843361) (lf 891820483057057840) (lf 1843361) (lf 1843361)) (lf 2105535)) (node (node (lf 14429905047) (lf 1062972116733624328) (lf 14429905047) (lf 14429905047)) (node (lf 125358554259588) (lf 882782497342357516) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449976939) (lf 8707854095871248138296) (lf 7449976939) (lf 7449976939)) (lf 3359023)) (node (node (lf 1269911) (lf 1044957720505810986) (lf 1269911) (lf 1269911)) (node (lf 133605361361107) (lf 6936804515414115024916) (lf 133605361361107) (lf 133605361361107)) (lf 16846332147) (lf 3178861))) (node (node (node (lf 139273) (lf 131952670539816) (lf 139273) (lf 139273)) (node (lf 62125695688745) (lf 630578717038575624) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555817045) (lf 1098986069003108388) (lf 53332555817045) (lf 53332555817045)) (lf 16846315707)) (node (node (lf 9731956877) (lf 136354072559706) (lf 9731956877) (lf 9731956877)) (node (lf 136901614297257) (lf 8117414143935113560072) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 1062964968028782640) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 12550643867) (lf 1044957718492545036) (lf 12550643867) (lf 12550643867)) (node (lf 7046995977) (lf 7305793435686459179020) (lf 7046995977) (lf 7046995977)) (node (lf 1941613) (lf 8117459212916736180292) (lf 1941613) (lf 1941613)) (lf 3227973)) (node (node (lf 10805813393) (lf 1004423675128807474) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158293) (lf 7748515297854340235284) (lf 64327135158293) (lf 64327135158293)) (lf 136905641320661) (lf 3187075))) (node (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (node (lf 133053122240658) (lf 7305577260705321746440) (lf 133053122240658) (lf 133053122240658)) (node (lf 139103053766869) (lf 828755793683021866) (lf 139103053766869) (lf 139103053766869)) (lf 139105067245805)) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393243) (lf 9002956938666584981512) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047274567) (lf 7453367409167124955186) (lf 7047274567) (lf 7047274567)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 909832138022010900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128657491845258) (lf 891794094777729044) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584211023) (lf 8560280150977884684358) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 126455515512966) (lf 1062954527768805432) (lf 126455515512966) (lf 126455515512966)) (node (lf 16443416773) (lf 9002956945263654748180) (lf 16443416773) (lf 16443416773)) (lf 8121147447) (lf 100065222246416))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131951059927056) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786647049) (lf 1004411581171810364) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 9003074038853966594068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130743)) (node (node (lf 13624270987) (lf 123156980039726) (lf 13624270987) (lf 13624270987)) (node (lf 3825623061) (lf 8707529810309797806088) (lf 3825623061) (lf 3825623061)) (node (lf 139103322218653) (lf 8560172049193664806954) (lf 139103322218653) (lf 139103322218653)) (lf 139105067049149)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 9003074032256896827400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 8560181060790966075442) (lf 16040911047) (lf 16040911047)) (lf 3440913)) (node (node (lf 121506572230797) (lf 1044957719029415956) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893198023) (lf 1062930883167944724) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 8117513259410799607882) (lf 16175194319) (lf 16175194319)) (lf 3277139))) (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966160039946) (lf 945864786217418822) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16711950549) (lf 882803388063301668) (lf 16711950549) (lf 16711950549)) (lf 13872528070710125199416)) (node (node (lf 10537246859) (lf 123157785346106) (lf 10537246859) (lf 10537246859)) (node (lf 7852236821) (lf 8560054936911655288840) (lf 7852236821) (lf 7852236821)) (node (lf 1827023) (lf 1044936275599491120) (lf 1827023) (lf 1827023)) (lf 9445872510601273245884)) (node (node (lf 116558702747780) (lf 1004406080123928584) (lf 116558702747780) (lf 116558702747780)) (node (lf 516151) (lf 846753699786424332) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 8707746009480191049784) (lf 136905372803301) (lf 136905372803301)) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 127556167467044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728595) (lf 1098959680723877908) (lf 1728595) (lf 1728595)) (lf 141303419347177) (lf 3440993))) (node (node (node (lf 1171591) (lf 138548935098396) (lf 1171591) (lf 1171591)) (node (lf 15839084684) (lf 1099000918718709842) (lf 15839084684) (lf 15839084684)) (node (lf 121510733373595) (lf 909830483788398628) (lf 121510733373595) (lf 121510733373595)) (lf 16712016057)) (node (node (lf 11745222791) (lf 138552290541646) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 6936804508817045258248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1594336947366314084) (lf 1062957271447273520) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2023663)) (node (node (lf 1261038684136980500) (lf 1004384090159480844) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 127008023109831) (lf 1062926485121531916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 8117450201319434911804) (lf 7181262891) (lf 7181262891)) (lf 3359031)) (node (node (lf 1564823) (lf 122608834625584) (lf 1564823) (lf 1564823)) (node (lf 1089990970954121427) (lf 8560117993903508357140) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16846315731) (lf 3457393))) (node (node (node (lf 756683911430455428) (lf 123156577386536) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862660448272) (lf 7748263089678137262088) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725718605853) (lf 1044946171204288548) (lf 68725718605853) (lf 68725718605853)) (lf 2072701)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (node (lf 16644513960) (lf 8117450172732132589576) (lf 16644513960) (lf 16644513960)) (node (lf 7852564549) (lf 1099005860212703280) (lf 7852564549) (lf 7852564549)) (lf 17249050849)) (node (node (lf 14698111115) (lf 122605479002132) (lf 14698111115) (lf 14698111115)) (node (lf 1486246157188972619) (lf 8117513225325939146764) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1639378441399517284) (lf 9002920942854914785348) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424585)) (node (node (lf 12282355881) (lf 1098976173398679602) (lf 12282355881) (lf 12282355881)) (node (lf 12544308438262509879316) (lf 8117459186528457113620) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664461525) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 1004411581708681284) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248573974) (lf 101158828245028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16577781943)) (node (node (lf 7453250302387237781643) (lf 8265069182209072152622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852236851) (lf 801715503818375176) (lf 7852236851) (lf 7852236851)) (node (lf 9298167940976811344028) (lf 828760191729549360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653533)) (node (node (lf 237589) (lf 8855419057754612645974) (lf 237589) (lf 237589)) (node (lf 9224227823600260169882) (lf 6789068428839538032652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892551) (lf 8560280139982768406578) (lf 1892551) (lf 1892551)) (lf 3408153)) (node (node (lf 121506840682645) (lf 105014769303588) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165199) (lf 8707628896098669903892) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 8560280157574954451026) (lf 16040911055) (lf 16040911055)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 119857237147676) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 1044957722384859206) (lf 15772016811) (lf 15772016811)) (node (lf 16644751572) (lf 1044932977064558628) (lf 16644751572) (lf 16644751572)) (lf 16712130793)) (node (node (lf 10537246853) (lf 119859250413626) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 846751500763267080) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 891816085010481200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007711)) (node (node (lf 450583) (lf 1004411577682149384) (lf 450583) (lf 450583)) (node (lf 1564847) (lf 990868890009763852) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 9002902921859335503928) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941)) (node (node (lf 778263) (lf 860285396771553322) (lf 778263) (lf 778263)) (node (lf 12470404365078758055954) (lf 7305712375291212873748) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 1153054011731837160) (lf 3539297))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1099000919389798492) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 1062952873400696868) (lf 138003407790235) (lf 138003407790235)) (lf 8389615675)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 7748461248061741924360) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 1098987168514752560) (lf 1925351) (lf 1925351)) (lf 1958079)) (node (node (lf 1269787) (lf 1004406080392364044) (lf 1269787) (lf 1269787)) (node (lf 117661570228358) (lf 7231952416195958210572) (lf 117661570228358) (lf 117661570228358)) (node (lf 15906726059) (lf 8560181066288524214332) (lf 15906726059) (lf 15906726059)) (lf 3522871)) (node (node (lf 1318945) (lf 846774592856358962) (lf 1318945) (lf 1318945)) (node (lf 1089990970954113170) (lf 7453331363877431509012) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2007157) (lf 3277173))) (node (node (node (lf 92368641532036) (lf 8265096200508301541416) (lf 92368641532036) (lf 92368641532036)) (node (lf 7718002739) (lf 666607514057605128) (lf 7718002739) (lf 7718002739)) (node (lf 68725718556701) (lf 1044950569250865188) (lf 68725718556701) (lf 68725718556701)) (lf 68727329366077)) (node (node (lf 5570207763) (lf 119860995244116) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 7453376393276635529224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 7305739413381651562546) (lf 16443580645) (lf 16443580645)) (lf 1157563659344281824)) (node (node (lf 15944730714125) (lf 828743701672427540) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519692063694858) (lf 8707908114877520871436) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980484331) (lf 8560280149878373056580) (lf 16980484331) (lf 16980484331)) (lf 3244363)) (node (node (lf 15503646889) (lf 882810542673657912) (lf 15503646889) (lf 15503646889)) (node (lf 16443416787) (lf 7748542319452104507412) (lf 16443416787) (lf 16443416787)) (lf 1117027414004498644) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 1004423676336767044) (lf 57728185999369) (lf 57728185999369)) (node (lf 16577650887) (lf 111055640854564) (lf 16577650887) (lf 16577650887)) (lf 66528440393833)) (node (node (lf 9887580933094851559428) (lf 123157516910646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107685) (lf 891787497707962376) (lf 4094107685) (lf 4094107685)) (node (lf 1826911) (lf 1044932977064558640) (lf 1826911) (lf 1826911)) (lf 139104664527037)) (node (node (lf 5704491029) (lf 666607518017028104) (lf 5704491029) (lf 5704491029)) (node (lf 68723570860061) (lf 7453151215494289850380) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098345) (lf 7305757431078695960632) (lf 8121098345) (lf 8121098345)) (lf 3522841)) (node (node (lf 103914386137229) (lf 122608163455012) (lf 103914386137229) (lf 103914386137229)) (node (lf 16174932113) (lf 846758097833033748) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 9003074072938827055186) (lf 1974385) (lf 1974385)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649227) (lf 1004423676739420234) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398278219) (lf 882806686598234148) (lf 51133398278219) (lf 51133398278219)) (lf 17249018101)) (node (node (lf 5301739535) (lf 1736788) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544570728470) (lf 990866690986606600) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 17248821469) (lf 1044938474622779440) (lf 17248821469) (lf 17248821469)) (lf 2105591)) (node (node (lf 14429642899) (lf 1044940126038065160) (lf 14429642899) (lf 14429642899)) (node (lf 15302557893) (lf 765688905688498188) (lf 15302557893) (lf 15302557893)) (node (lf 1117024664621465768) (lf 8560235107285029503032) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162411)) (node (node (lf 1319055) (lf 1004411579963850794) (lf 1319055) (lf 1319055)) (node (lf 120410953392339) (lf 8560090972305744085012) (lf 120410953392339) (lf 120410953392339)) (lf 7986896979) (lf 3309923))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (node (lf 16040452239) (lf 1099005867393450088) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029609626) (lf 990899676335603748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980599003)) (node (node (lf 10035172900632860393480) (lf 138552827412566) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639529) (lf 9002839845076273135624) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 1098989367538040880) (lf 1876069) (lf 1876069)) (lf 8658067577)) (node (node (lf 6107389979) (lf 1004411577950584844) (lf 6107389979) (lf 6107389979)) (node (lf 7047012421) (lf 9002839847275296391180) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 9003056046445689634876) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 270353) (lf 891817741525762098) (lf 270353) (lf 270353)) (node (lf 51132995624981) (lf 8707709960891962720276) (lf 51132995624981) (lf 51132995624981)) (lf 8389566549) (lf 3449251))) (node (node (node (lf 2885787659) (lf 9150593959243499175976) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 6789068426640514777096) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492374438441811996) (lf 1062977062656868388) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658288700)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 9002920909869565952008) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547845) (lf 7231970451485188653106) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 51131384569869) (lf 1004410478975811604) (lf 51131384569869) (lf 51131384569869)) (node (lf 128657491869899) (lf 828743699055018004) (lf 128657491869899) (lf 128657491869899)) (node (lf 16980484325) (lf 9003056050843736145988) (lf 16980484325) (lf 16980484325)) (lf 3359055)) (node (node (lf 15503646855) (lf 1004413779926663224) (lf 15503646855) (lf 15503646855)) (node (lf 14832804037) (lf 9002920916466635718676) (lf 14832804037) (lf 14832804037)) (lf 8121147507) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 8264898035527627112476) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 1098986074036666436) (lf 15637749897) (lf 15637749897)) (node (lf 9076798001593970114710) (lf 129749620228132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926621024313)) (node (node (lf 1206980094170578948) (lf 123157516910646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7852204069) (lf 1062924286098178056) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 891813885987192880) (lf 778319) (lf 778319)) (lf 9445872513900345131196)) (node (node (lf 954848892909928580) (lf 105012487651336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100906021021) (lf 9002677717688710758412) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205487820840) (lf 7305793459875714990136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 122608834625572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16107815056) (lf 945837291111579668) (lf 16107815056) (lf 16107815056)) (lf 13577380161132323209264) (lf 3293533))) (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 1004423677276291154) (lf 15906201741) (lf 15906201741)) (node (lf 121510733439179) (lf 1044936275599491108) (lf 121510733439179) (lf 121510733439179)) (lf 16712114361)) (node (node (lf 11745239183) (lf 1966192) (lf 11745239183) (lf 11745239183)) (node (lf 12416639127) (lf 6936777487219280986120) (lf 12416639127) (lf 12416639127)) (node (lf 876645) (lf 909834881834975280) (lf 876645) (lf 876645)) (lf 2056439)) (node (node (lf 963870385950048390) (lf 1098953083654234120) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259588) (lf 891789696731316236) (lf 125358554259588) (lf 125358554259588)) (node (lf 8255283307) (lf 9003002001051137835064) (lf 8255283307) (lf 8255283307)) (lf 3457327)) (node (node (lf 1269903) (lf 1098983323848310826) (lf 1269903) (lf 1269903)) (node (lf 120410819158163) (lf 7231952420594004721684) (lf 120410819158163) (lf 120410819158163)) (lf 16443662547) (lf 3244397))) (node (node (node (lf 2751602697) (lf 136350717116456) (lf 2751602697) (lf 2751602697)) (node (lf 62125695688721) (lf 630578717843881992) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 1044943972181000228) (lf 68725987057755) (lf 68725987057755)) (lf 16846250203)) (node (node (lf 9731956873) (lf 131956428636256) (lf 9731956873) (lf 9731956873)) (node (lf 12416630952) (lf 8560136001704948105224) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 1098993765584617520) (lf 7047258149) (lf 7047258149)) (lf 8658034785)) (node (node (lf 14698127515) (lf 1099000914021089292) (lf 14698127515) (lf 14698127515)) (node (lf 180324605132808) (lf 8560172032700990390284) (lf 180324605132808) (lf 180324605132808)) (node (lf 13429788193594314408036) (lf 8707755023276515573828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741)) (node (node (lf 15100813469) (lf 1044940128856637490) (lf 15100813469) (lf 15100813469)) (node (lf 64327672045637) (lf 8117450179329202356244) (lf 64327672045637) (lf 64327672045637)) (lf 139104664576213) (lf 3375485))) (node (node (node (lf 10403029131) (lf 102266258800686) (lf 10403029131) (lf 10403029131)) (node (lf 133053390676114) (lf 7453151213295266594824) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733455517) (lf 882798990016774186) (lf 121510733455517) (lf 121510733455517)) (lf 139105067245789)) (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 8560280116893024223240) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 8117450195821876772914) (lf 16040927463) (lf 16040927463)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 1004413777510744084) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173398212746) (lf 909808493555646484) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584210991) (lf 9003002008747719229510) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 126456052383878) (lf 1062972119954849848) (lf 126456052383878) (lf 126456052383878)) (node (lf 14295802005) (lf 8560280123490093989908) (lf 14295802005) (lf 14295802005)) (lf 7986667575) (lf 1179664))))))
set_option maxRecDepth 524288 in
private def p31768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc63ee86f08f071f743c146b38fd61aca3dbc7ef0d651ed63f686b28f671f9c35944c78f6a131a3d8c7b3098d1ca63d884c68e4f1ee426347238f6e131a0d8c72903611c6e39381b08df31c8c0d840078df2001a37ac6f5000d1bc637880068963075424c84b10f4a1f8c38d815302f61f8432786770f461fa43a8829505dd0bae19282ea85df0c9417742f1864a0bc221ec49b0879102e24e840a881b1274206440f893a103a1c2c49f070912be24c84ae8957126425544ad893212b2767c4a31d9d048625181209d1b0cac7464e4d8a1e3932739c5471ce5393e2e58e4e9c6f0c9471b4e3b894638ea772c035067537362788dcc9b8312046e04ddb806e376a1c8c4a7072111462518450861f0cac187430986560c22183c32b060d107e252841e858f0cb416344598946116222ac4a308a9114e251845288af128c22b4e0b865a382a771c0350ee5374601b8dd09dc3011c0fe4edf828e3b763d387118fae1c4212cc1f903fe142412c47258e4a06c239ac7d70e691e563d687948e971f5c3a54edb808e073276cc5890b5d3b5e11583069dab05740ce4ed387f601ba768c50d0a0a192219fc4f5067d3b3e0b3812084af1b4c12b81cc86ab013c28783549d9b031c06180149d63391c7584ecb974232d40b88b429b5305946d44ec98cae12043504ec787ba35a2762c3e507ba35aa761c1671d8302ec0e64ebf89da14d275ec1d50f5e05ec390c7590e413aee0ab8651075210f2745ce8b18aa2dec1eb8c56896712642594eb980620cf275bc5050a693ad62c2858309a93ace3d387d58fae1f52758c49903aa11ac2574eaf85b60b4c4274ead815a0692298c5050a613aae6018d7307b6364a754c6b70d7e1a72753c15b014e0672752c6e50aea1a7a751ccc9174e0f6c66f430b86560c2a39dc7570e753a8642f82d111353a7e07d83cc9d3b3a5474c40678022019a74dc4a5094210b274cc04303fd3a5e25184a5078d3a5628685090da53a4e11583089d23097c4454e8f81f60f2a746c65906153a2e7458b8107a62e0a745c3e107b631b2719c6e51c653a26017806a9d0f140c1a84e858a0a07ea186c32b06193a0e195865906193a060ae81a29cff1b5c2e886769cfb16442c684d49cf701dc1144dd580ee375273cc6d90ced39de19585bd0b820c3a6eac5471baa39ca73ac0251ce139ce03d82289ce3138c19947618f421d82737c63f05cd39b627986970bd539ae34c8e6987f217b2733caf916020f645734e659cca0f8c1eb8afc9ccb2be41ee8b009cc7133c26886649cc3132c26686649b7f143c6df4117822e05ea72fc4ed0a0a390a353c0ad014e1a9c02380149cbb138433785669cb7390c37186d28c87129c25283548c6318c432186d29cb301ec1134e57845a08bc1be4e5584ba1fea729ce5309d213946bc4e5398b6138462e4e5189aa176c2bc4e4f820a0f3a15ac3270569393615c8dbe84eb00546e28275058d392e04183789c9312946e3801502b2073239ec7e90e79391e3d28e458fc61c6a721c6550ca61352720c08306f538fe32b84810d4538f6041837c9c77196c1de84548f571eb43d54e398066377c00a4e378ca2055c1774e3586561984719c5830da538c6251832b0cc61b4a717c037067538b62e5810504f9069e2dd84d50c0617ba0d2c1a50366069a709c4c71c26159a715c2d1112538a604484cf0472389e0b080149c4b038c0584e238cb21b4a710c6e50d39387e3df872e9c3b1e3c3f4870c9c37083c0f24e198cda159a70bc20903c9385626483509c271ef43ee87b09c2315042b14e0f8ace38363ae87bf8fa21efa705c611027a0b1a704c1e50a36158a3b6c76d0fba1d6a703c597073d38163b687dd0e55380e005833a9c03038c0344dff8b4e16843694dfd8b92198c13f4dfb8eda1f7437e4df98c5218d43694df782e602826fac1310bf6052c6f9c6251be31c543d687d89bdf100403741278e8e1fa43e941218cae1152037c127001a0482036c06f001201b26f6c52f1bd718bc32086d29bd3141410e8de7857e15a602581fe8acb15a425f85649bcb377c08e4de38a82159a6f0c559011a0dea6efc0f701ea07326eec32f04b13686253859307211a9e0c0818b014e073407a8da08d4b1a9435a86a69b4302c400a8181031636823ddc0011bb11e1e3ee876c8e6f1f7439b46f78dee1e1a379c6f30f75376e1ff83389bb315041b54dd78ede1f443c24dd586d61ce637d87389ba7159c3b687dd0f79374627b84048ee713c419d4405880a0cf237dc6fb0ee5373e36e86209b9b0ffc19e4dcb8f521c263e487089b930774054819e9b8f04dc09d80149b8b04e409a80149b87128c06080bd002a0efc22a84530aaa0dea6e0c65702be11526dfc04f03fd36f607c827c8be7018c03280148bdb17cc26685ec9b770b64166889a9b73170413e4db7836a06f40d14db582b6057c1be4db3836e06fc0d14db19a7e0a9461e4daf87be0f4c69c4dad85720b8a6d5c4d104e608026d2c2831b4a36ac628828519f536a635e86b504620c32141cda905360a0c14b8c329b4f369c14d8297184136ae144829f184936966d28da99b520a3c1528c229b53310c1458cf49b4f303c1528caa9b4b30d467582931a39368e0238da1809607326cfc0330249006e00d8d9f003200745844d9f803629bc0118a5a8037006c010802714b9) (ReplayFast.packedGroup 6 0x153471e503580d240ce00780b0a06301e43988701013d40be1c38de0a05b1044815c04506a540a603d854706d9409e03c809ea04b13dc19b5023896a10aa810c74d0e2a051a80fc3f7067d40762a68578a03713c47fb4dcd806e373280cc7bf0ac1405e47282d31131405626c90138b32158a808c5c104f5403e03b809ea01b12d424a500b8026048a804c6ff0e5d401e27785eea00b0cb4801c63f05c540060cc8d9e9fff10447fec50306a53fee1fa8ff981f6048a75cc4f707fa3ae27fbc03106753fd62df8e9e9fe718fc1704ff1865a0cbc7f7c04303f13c8679081e49fdb13441a883c5878a107a7f5c6e90a5a16ba7a4c5c91e913fa625a839c9f0b00547668f849fcf13dc7724fe59bba08bc7f1c1eb09a93f862a78578870702e41c14fdf8d6e1b1c2d74fdd82d2198c22a4f958db63e527edc1d900ba3d5a7ecc0bb017a0052741c1530c9e0bba37cc31d1d05074e36d845f095d05be0e987a30f521be4384816f01ad3f5e0ed84b282fb11b40be4fd58e661c9a666cccd06b23312438c46d10e13f4e1058c1c8cf73a4c33d4fd19fa23f4c61f8207194d3f4e10a820f181d3f465568ad304122a423d7c7a70f521f543e386250d62166a3a7c4b31f9a1d3c3d74fcf87de107a71cc0811c713f0e1698fc29f9b0b4c0978fcb8bfa0ada7e4c13d083d3f1e32686789f8b17ec3104fc3825e3ee2081c159033903fe08180ff03993f0628d83609f7f0edc2184fbd87220e6a7ddc00b001e01aa7dcc6df1e5707647954fb7865605740e64fb582ba0c327afc05d1ebd3d766d58f5c9f6706346ef4fb19f2e36927adc15d1d193c7e0aa8465022d14de29b84c90a71395e2c98ec30196395c0f481eb06a60e4206cc1db1e3e036238dc1d3021e01747ad814c81a7054c19281d301a605e406880d502871c6c388814281a71c7438c87110df2034c0a14f9f9f3e058c13c4faf89e617aa7d6c23d1f573b0c1cf4fa980ba052a7cfce2d1f3e09ea7d3c10f03a205ea7d2c7150e993e8e0a382ef0ea61c3a7c4cf8902f53e861498aba9f3f172422a4f9d805e01a27cdc77d0f513e661358e368f6f04cc3db4f9781f209e27cac4af1f273a4c33b47b7893a0c942ff826b056a1d3c3db4f91879e101a33cc6db0cf13e3e0d680d89f1b004408e4eef9dde05e2798cf310ef53e2e0b181cc9f131c7c3aa4f878e221c6a258c46d09613e161168ddc9f070c943a886f905de04a413482c69f0309ec13c81011c753b0e0658ec282a31c0c3b1410d821a05427bfc2cd1e593df636286a29ef700d419f4f799bbe048a7bbc02f1ca200527bac03106713dce02684190a160d4a7b8c15f08f6068a7b7c0f902453db626584d30bdd3d961188f649ed71e443d34f698d823c427b3c1f31ecb09c400a4f6382b2056c2f94f6182b2056c00a4f5f825e052a7aec2c304f93a8628d805f1d413d6e79380d89eb3056408c81a09eaf12cc76e814c9eab1adc35f86a29ea7159c7a8c7030f813d3e20081229e9b03ec1f881229e97182436943838b020e0a7a4c5c50da53d1e6da83909e77057479d4f45804a027a7a1c04500d13d061158f11037e3a0a79fc6db095d3cf611586b50d720c340df8f109e7708ac79ccf111e6f1b041864f3589ee0cf2799c5111db11da63b487a89e631e442074f2f80ba0362796c1db00ba3cae2598edd02953ca601a83389e4f1c443834f2582a63c8e0be8e450f4a12b2790c7330ec53c7e6e584b29e3b02e41c24f1b8cc611620a8c15102f53c662b984d49e2f02ac05280149deb15f477a4f15806602c213bc65d02c209dc1874f13817e3c461158ddc8fcb1e5c38c47259c8a1c92390c7210fc93c3e0ab865105e13c3611c82469e1708941234f09808607f2783c50503f93c1627a83369e073bbc0a24f0182be115a77fc50f06a53bb670f85668b3b3bb42ce4efd82d2198c22b4efb83aa12ba77cc0bf1bb93bde05f8ed69deb02dc1c14ef389de14d2778c65708ad3bbe722870e9ddb1f2c2594eeb86860d82774c3a908791f2e3d587ca9c33386406c4ee7817e08ac76bc5891bb93b0e2c98ddc9d77141474c4eaf89e20cda750c0d91c32167a33cc4af0cf23a4e3e187a49cb3372c06c4e558e761c9a728c03f00820732719c0070e45386638587cc9c2f02dc06c4df79826139c6104dc38db611b425747ef87b22e623f6ca6f07ba2a823f5c1050b9609fa353c0330d4d1fa605d8dc284af0cbc12b4275865a09d23f3c4f31ca11f8e0108df68fc3138470c47dd86563b5a3ebc4a31d851f4624d8eba8f9f195471947c9865e3a4a3d6ceaf1d411e861308e548eff151c72c475989be385a15bc327056d0ace19382b285630c9c15842ed864a0bb2128c32904a10e0e24f838283631d640d8474f8eb21d3a38bc7590e2d1c2e3ac870a8e3f1eb438f476b8f5a1dfa3abc7ad0ed51c563d687148e671d5c39947038eae1c0a003c7a1000d1e7e3d0879e8e031e8438047c78f921f1a3bec7c90ef91da63e487688e7f1f2439f478d8fae1e323c8c7d70f211d9e3eb87668f871f8c3f047998fc61e623c5c7e30f151d4e3f187528e8b1f8c3a247b38fd21eca37cc7e90df11e5e3f487968f1f1fa43c747778fd21dda3a8c7e90ea11d1e3f487468f731f0c3e7479d8f861e723cdc7d10f351dbe3e8876e8e831f443a046ff8fa21bfa394c7dd0e51)) (q (ReplayFast.packedGroup 6 0x310461a8a5905e6302252cc5431cf5295652c8a5496470ae40ff4a5985520a8413e82b91649295614a82a91645000e266800d00062cd452a82911695295659a8a51853a29045ab4003899a00340018c7b053a350c1488a411a25000e266800d00062a84524c291158a0ebe14e827d05722b5a02ac0790de2015404d4003899a132c26b84c9001a002400180ef06b631841a88353070e0e042048c6b00f215041b587710dee0ec42dc8c33070209f413f82b905d2310c14c8c5105e6302c6ea838718d5000e0778017001a002c004820f03ca0a7439587870f060a441518a49000600f452a835106a60e0420483b1075e131421a837d06d6294252acd2f14823422528cd331482342a524c783002e003400580090de201dc03c8a4904fa09fc1ad8a5106a610241d7843506fa0ae46994a5199160bcc6a84a4980160024685837d086a0ebc204835306b63422522c4cd001a28b45228a2798f20034148829d144e344415c8d40948b003426682a9052a0a846178c3f14830ae413e4a2d980a2e14149829f145a2edc15c8bc6945b0a4c13e8bb6944f0a4413e8d10944718447e44a1f899613241c38351001e0dea50cc0790a82374c1b54a13804600745314a0d8fa61892501c63f1cd527f63ea871c93f303cc2dc83b293e71a544f7c4f30be127ae31f85ec93bf00b481a49db801a004c05849d7866638342b149b189da26c24e9c02d1c01271601680e31e8526ee1c3839e8fc3150c3f0499d886e0db24ccce1f0ac524b604f84671bc524860218f9c923316fc1e5480d86560cbc4d9426d901a09b44918999133a0cb41978e85043e40ec48c832d065e3a1410f903b050a26ec4968359124126764ce8999065a0cbc2828201002200247a78a1e937f134c11c499d9332267449149ab8c7614ba4cec32d13560a744ce898a93570cb44d5899d8c7636ea48cc99d06b224624ccc923137e0a7c4cc49bf865a0cbc742821f207626fc1ac829f133926fe14f891893670934121854f0471248e196832f1d0a08744f7832d065e3a1410e821f124640ec1ac89f2936316a429749af87de0f2a4d3c5471caa39ca136c80d04da269c26f84dd1331269e50c84eb134d09b6406826c8f27133c2bc477d8efa1e4a4bac6f30a3d25a627985e909a615e24a8c0e31f39252e0988fc5126f37c40a3492984be220a48dc54d1c8109b648d826c923f134c2f5491ba0760cac4dd8937141a26644e9891b05160a441428a1f1406247c4ba89ef09e61a5c4e289eb064624a41fa8197047a007401e8a1312a2276c4d94937a07624dc4d789a6926f00ac4b4893705160a1448f89bf13be275c11e824103ca1cc4380832b064605b480289b1201e252a4f5c32d065e17c4268820113cb0024008812293bf1a5c4ebd00513d5271610d8ff0937f40ec518835714a9247e1018ff104060cb448f82df13f1247e104820f123d24de4dd903b126e24b24b4c9bb20760a4c4eb893786ae277a136c26d1376246c49b8969134d24de81d89af137640ec149835713ad246e4cc829313a509b61368937123526ee195832d065e264613d827909a226160088200925b0cac196892c926f0cac1968937143e40444e9495b8472091249bd03b06560cb41ab892d93ae4044518491b86560cb452a901113bd09b61368a19134e246c49689369277020411c492da0760d64516491b8056294436786bd1fe2080c2d781e50e621c043b08e7107a20cb419780430402134481d86c50382246c25a8a4907c20f4c4c28a41005e3a7c07d811f08ae0054034816d0106033c050895a92371b3c0e4839b074a0e4406780e3131e256c4dd889180ee026a393c0e304df12d41d2426d932226fc13689291fe2086c14289ee84db09b449d8ff104360a144fe426d84da22444c7826f0a86246c7f8821b050a26c2137c7270b6216e41374891a0760d5c511426f84de080c496426fa0762244015826f20760cb41978043040213240f2872f0e5a1efc37989e50b320d5c4e249e58a3e15841ab86150cce28c451383ef0bd11c9e015826f0e4e1ccc496820303c924b681d8ff111230d5c496426d805609bc2a0826d0e4e1ec439987bf1c1109be81d832d065e13ec27e8201008624b2136c32b065a09bc1368890937f40ec4cc89af86ae26724c8d03b06b60d74506498f86560cbc4b0c559011a08e2406d03b101a135c27884f709ea0cbc19684c903f6080c10080430656132c00784cd00220a0481f80090672263c4b0899d13ae0a4c518498f934e29544b4c29313bd2586195832f047225844c789bf052626ba4b0c969135626441ff829512c125a627e801d12d2279452c83ed0a8629140f285b91fa925a614983ff055225a281fc94112320a4c490491580120cea406c80d1c5e0cec19b803107fa245448c82a9128140f62a3836a9453097c44049a1801a0cf24aac4cf06f52036406903b06561b3c0e4832d065e38bc772833b066e0024005800d07da0fdc81e8201099e1344282837d05020e444d0903f037207040cf8a29144e255421b883ea07f0d0c1ad88eb148210dc524480d866e014481d81c7039206e436583ed083e3b9402e80e9101925564aa897902e628a2703c381019e381a4edc07701e640fc0f249a192fa268414889daa07f001c398503d8d8a07041f683f708a940ee196832f2073143c0278200a06f) (ReplayFast.packedGroup 6 0x12fc26083b30f121cec73d850505d2135413c85c51bfe14e416e852e8acf18c429a4563898a0eca21dc031154200dc54482a315c210ec58380790df6000c00b800d001215f41d784bf0ace1bf43c3836d086e158a2b3c01700621bec01b8a8900f2159a2bec0790e561cc439b8701013e05b40b98b010d3608f455485471cf60ba419143af853a2b5c1518ae105222b144a08945068a079458282030a7216842d38f49075d10ee03c8031006e2a2455086fb0006005c0068009054610ec2b3c09f02e6158e1fb8b008a7314cc29c84d109fe09fc17b8630887715042728079127e250c37e87030e021e1c3e0873118820db42b18567068a079421b843b0b2e1b642be8e79160a080c29987df09f61ecc2db8722944f09fc17482f314b22aa24bcc2b904f11fb62a3807706da1dd439d87030e66089c04d825b03c91bee00183368a2710dc477434589be0794148829d04062b1456b82b9075e13440ff43358a9a0dea02ac4cf03f9014e2ac837c800700d40188037002e00340058009099a13dc27a833509e2000c02a83dd00a629243f640538012002c006801700aa0f74289805306890ed6190824c868b0f7426b83d7166a132426683450b7229445a5434596da083c0f2872b06b62d8c1a984090f0603bc1da843505222d2c1a282a316b50d1625a8c2a80a70024005800d002e01541eb83dd0a26014c63d8c7509ae0d146358a1f06b631821a2c541068a1bf438187870f8231042b183810b2e145625a839a868b01e41d5809f019e05b47f484b5092a0e043338a1880a70024005800d002e01541ee85130996135c1a280531b1a0dec1ad83871b09014e03c820f01de005c0f2872b0e621bc4380811100a6025a1a2c0090016003400b805507ba144c10784d703ca1cac398872f0f0e1e0c38087410f7e0d121b4c54118820da41d5434587ba0f5c26584d709921bec1ad84cb06f60df44bc84a309ae287c1c583891462333c6bf8599096a11141a283a501d207742158a55081214524bcc0d5143e333a37dc6fb1b16339406a83aa8df70d6c37d80cf01aa3fa466b838118811bee25a83ab19ae35ec1a88353071a102420b8599075628ec66b8a3d04ca093c28a816d012e01dc64686f384720c6c1264515892a12343338a45098a1582289c4cd144d0eae03c809a86df19143694055899a015451643458866295437486d280ab0d1426684cb09ae132402a85130df60eac26584d709920dbc5bf8a1f0a290dbe10781e50e5e1cb43df86f312f20f545f884b506b62f941a88353071e10641b785991739291621a8657076a1b4c0028a448a3f122c0af849486df2fc41d3851f06de1584333897d891612540af84588a3f2fc44be856106df130c1b7851e92fb25f44bf86670cde122c24a8bcf089206540e6497986fa0dec10781e50e560d6c21a878307aa16cc4bc83b508120d4c8118be692f3083c0f2835b09461cc438083d5000a0e1c5f38979088a0e2425a8a9f148a1b4c52ac4330c0a10aa522c09702da12544a3c6e308651bee5fa837b06b60e1c5f545138a26301c5c389470a8e2e3c37d8b87180e0a9413f82f317ad251e70d872b0f0e16cc03c872909fa2fac1a8838106d51bee1498bb88a27144c5c483d517061bec3ba87870e061ef42a080790ace027c333816d20191bee620838106a214561ad8b7c8a27150403c820f03ca1cac398872f0f0e1c043df8c4101360da6703856280ab133426b84c9163a2c2458f836907aa1cac3978b1b0f7e01541ad8b1480ab0d441a98409083201541c38b1686df1854219405587021e0c3c385b30a82015421a836f000a0ed202ac947071e12d4245848d0cce15842cb83a503ba0a4c7db827f1619000e26584d70992005c006800b00122914001834500aa2c745848b1f0b660da439587870f06144c58b85410e5213f458a835106a60e0420483b1000a0daa289c37d086a0eb41ad840906a62c521b4c20f09ae079202ac4cd0996135c2648055180e2e1c1b4835b17d50da610785b306a20d4c1c0840905262ee40f283690e562fd43c18a5506f90da603c820f03ca1cac3c38369086a10dc60084b518560a945eb40558996135c2648055171216cc1ad8b7d06a20d4c50f838108122dfc2a08c410ee21bec3dc86f70e460eb428a8435086e176447a8b830cce10942454055981201541d5cbf706f60e1c1ad8bec80ab083c0f2872f0f7e1cc4380872b0f0e01e42a080550a260eac1b64c09841e079439787bf0e5616cc604851306b6302a289c5410e52144c2b14c0b8b66083c0f287310e021cac3c18be506a610241d88005181530ae245848d063e09fa605c09b01aa2e72604c5b3041e0794398879f0e561e0c1be8435075a10241a9835b085612a425a8be70cda11c254fc0d51735295621a83ac868b29bc54484cd05260a7c53a8a4114ed000e26684cb09ae132400b800d0016002407780030b6629541548a9f14ba0a9c54983450f121cec14a8a8f04fe0ba41798a5915150d161d883b3081210d41a9837d152e2a6427e80790a820d147194a55899a295460482a90b6603bc6058295099230c43c2876f09920d6c6148351143e0e046158c4180f23762618c3b108120d4c1ad8c2898170a546184c0989920aa42d980ef099a0a9c150827d04fe30243c483b108120d4c1ad82b918713026174873b0572))) (q (q (ReplayFast.packedGroup 6 0x1e0c21b83b301d6151c2a0875f0f721d8c3818a4b12ae1764338835d124e247411e893c949701e4017811d02da027a51cc4a5094e13f4507c355141d270e10489c2943711cc35d86c9148a19244fc8a0f06b626f449549f9894a129c1aa49bd805e086c4d4c04300d5262625284a706aa28ca4b3c979147d25961f98a3108e6293c4b283ff142e136c1e883330ec61c0c51b80790942129c1ce80cf0135259601283ff142d24b601b833e8fdb0d5451543f3946211cc1e88401130625fc49689890fda0fcc4bb84dd004a0ccc3b1873312ce1d644b147ed930602440dd81c3033e128c4c0843712c6137c3f6897302ee20fa3f6c023047a25943f68966930f10dc4fc492d80f20f4423984d90a82261c4c083f312ee0094199875b0ec61d743c387030f7e24b41b649878a8211cc25f87870f7a150426c901312cd25762e0893981f209fa496c079125911ce518847316c629d45298a1b135213ac49c895d004a28c41e889bd130e0cca4deca3107f211ca4c3c939171e292c4c38a531436257401287630e0629c404f89bd00f228e25c7ca31080211ca5b1c401130d29d649c895d146211cc0b983f9149529c649c895d14a6286c0128173201d27ee80781511ce124e65388473146210044c384a1094a10c431f89fb0282274c49c4a7188e628c4200898709421294218863f13f60504021893894af128c2538e4a94a728c41fe847294730dfc51c4a4381c60e72239c473143628b636686bb0942129c1ce8a2d073528ee1fb842a94631284252842a88e7295c23983d114e911ce239802b13512826324843088e7295c23982a9135127860ec86df095e2436759862488e727844c38a57121a11cc2e88a09149610dc51d8a389413295c769819b14120a944d449e194ae24342d9847309ce0ccc3af87b90bb227844c386671496128425183fb0915278621b866d14a628e2486ca57094a128c486447394ae12942518473121b290c72789e112f229c2239ca5709ce0ccc3af87b90eb61e0c2d983ad076603bc4c38473149628c448685d90c2a28ba518c6bb0d920b243248a2f87f63a6a486ca4b130e1284251894307f624324a1c13103b21b6c260cedf095d11ce52b84e706661d7c2d9875b0f060eb41d980ef130e03ac098879d08e601440178a31023a05b4260466b85b637d2239c93909ce0ccc3ad87830b660ecc07780eb075a04c43af879d1462250c3358987094a129c58a847302da0d6408e8a2f00120d3a58ac1d9160f051c38887a70965250e3dc84e7094212944a185d892f30fc44bc4643808a190a53ac3e507b229d44c34af78a8210dc1b349a187da128c25283c91d2e13344d04aa98c7e3a6a54fc4a5094e1cea54cc4f51dc92a1e1fc8a86951f13d4545c3f7066d2a1e25084a309150dfe25184a7011a15641bf4a7f8b8209fa529c94114a529d64bc8a4294e30a544c34a59894a128c7274a5180563c841994a49806e0ffc0914a45894212942184a3b8946129c72583771282257429d8a5309c6383c73a4a31853e26a2516c5af039606ec27a8ff71dca03a2513c3210d451f2e3e5859e93af05441d546f581361bfc37a49af869e0d3400484c9067525e625284a312f126762df8e9692f303ec1e44957894212944a1c61508611e261fd87889283128c253893f8a9a0dda3c4c4a109461a6c245473b808a0d3a391c35512ad18c63318169061916de2a0857d89c6275a29cc04f1dfd0d167598620844f1b9471140f381fe26ba001c031006e003400586fb07a2000c2d9834501e629bc07783af054e0a845498a9107ee089c4bc44c188ea11cc3358f2a844f2a6c1d382f31fba2a2c1be8a99086e151c1d98dd7097d03ce00182a9000600c401b83af000600c401b80f3053e29da079c00b006e00c41a280f3000613a42d986fb07a2005c0068009044e07943958783076610d41be8a7f086e1302113c2031646134452040f3800600c401b8017001203cc0778a75044e1cac274829f14ee07941018a730eb22a142828b22844f002c01b8031068a03bc0798a7500061bec3c3829f14ee089c543857d06fa29fc2a085388afb00341d383f71fba25e2113c0ef006e00c400186fb068a0a7c1528a7901e6001401b803114ee1cdc53a84e90b6600340058009074e08f45208a7109a2089c394854714fe0df41fb8fdd05723e02113c4c3044e093c15c82008acf16a42bc4539897e13061fb8a82868b0d1400144bf80f2267221dc75305dd0d16006803700620d141d7c3af05260a5453743af94ea0aa4547434589a609f41a28a6f05420ae4548434585520a7c15c8a768007000c0188037002e0034005800915122a844a2894108762bdc1d78b0709ca0a8c57084bf0e5607941a28291053a080c5828ac515ae14e426084cf0aa215542b344c1840625044a2837b06fa161c6fe86311d6d12fe0188037151203bc55086fb07a20ebc58382a315c210ec57b800d00161cdc3c18291158a12fc1be8435076616c451344bf89a6156413f8aa905d229621d7c03108762bdc5508037151203bc37d83d1001a002c2a6837d086a0ebc39b8783076627e426285b1158a0a8c570823d155239ec174827e875f1bec005803108762bdc2a6837d086a2a8401b8a8901de25044a283d10006005c00680090e560a44151829d158a2b8456b8dfd047a0d141d78aa9160a) (ReplayFast.packedGroup 6 0xd6461c4d7b87da288a6afc4b50a3d1da63b484b2921b1b7c4864d5181fa0732699c10f160d32361a1840e99171b3c36681971bc931ae0e280e898630d6c1ae8d5e9857120c34e4c0b81fe0f3a486c90d096530261c48de097d71c041d54be587f210ca050c63f086502762fe862480030284000809c9773011474349d7804a275c73a47c58dba17f42cd86250faa1f123e3c7a90f8e166a5dbc6470a6d2ebe16c88e4971f09542ca4b63801e01a253ac1b3037e03a2538c1dd0339295e1c48e4094a701141a84a4b83ba03a23f4c4cd09920ae4591801105011ed60df87e881e71ed40794a439cfa3f9251ec1d91ead1db61e9876c8bb313842ec4a3988be3f1a51ac04b1eb905f60ea817c9463075c7af44b1862a12c2516cff11d3924ae080892a944b008c0f242278656089a50ec0250665286e2718de2942b0c6c79d47858c221e1230bc01d0c2d284e0158a12878b18241e24a11862e3a0a507c1df1ee1281e0ea8dc287eb0fd47fa4a05894637024fccfd1040a084c54e41259bbe04924fac02f024527c6277863b1d6d276627f85010da5270e23f89c293ab17f415a49c7845618c24e1c3b7136f057c22a49b5806201a24d0c29d05422a824cfc6c70d82173475a4993809a0d3a4c4c1bd036a067a4c3c011026e3fb24bfc50706a125e602481cc92db01447e889538422085c7e9494183ba02f40e6493387be0f945ff493192620a4c1488bec92632ebc1548d08925f24bc68882a9176d24be1498291180924ae0e181c1124f3d2413f491d894e03040e6479b8a1e390a3c2c3ef1f911db621b898708ea1e6c3c24729821e045441542ad84d60ab2391c58b09a9111e045844706f9190e35c86c10d3916e62518f8a8b6307540bd456385520a544c9403b89421294288876d0e46158c01d8a1d09e6266c1518a050d2e0a7414889f113aa18fc24bc5c10bd5072e25084a7148500ee2b187231336137c3da8a15124e190c24b891d01de009c0f2872b0b6226d40e5895314ae284403d86f1007600f44e9892a8397158c39184970c86249c4cd84df123a16c44da80270f6a28540f2872b01de01dc378803d039624aa2d8c0270f6a28540f2872b06fe28442a087290b6216e44ea892f05462812497c2f304f60ae414e89f0924f158c39189c31335247628884a1094a1db649881ba8da3080c173456386ae190a25fc4370ac612fa0e5c6d103960aa4151829d05221db45058a0113d2010c10d82b91646134448e476d85220a7475c89f113aa086c15c8ff28c87190c21c472387fa28c221cc4a5094e10e2321ca310e462624321892f0a220d7449983ff055206ea391c511128203ac0dd8723080224543b6892692830a744b28926926712942538a0e8edb00cc14b8285128224cc0cb80f90249190e54f8643140e267c2888957019e038c39189c701d600843ac87310e021db411e8891136d255e25084a70739190e54f899f0942129c3218a430e45247613d82f304b1190e28882a301d5131601680811c49125e28884fd12fe06ec24b84c5126625e41498927122a2622262c51109f613f4262892f0c8625fc0dd8957124e25b448e8401131125fe27e84c5125e13ec24b8291053a24cc4ab892692f30a1424b494193f2281a499c4a5094e2502262c4c506ba28e2262c4fd09f624cc262892712da26241fe891d053a125a48ec4fd0a2203ac0dd8723092e0a1414b89d9123a281a4b6c29f092d131628884c509f624cc27e896d13120ff431f84f70bde17044ec8291092d25b61548496898b13140dd49658c7e29124abc21b00862c8a4a2c199091925061aa89d8927b088c0ff4933894a129c1a6492f894a129c1aa892e926310042154927894a129c1aa89f48e4712942538722892f12942538496923b03e40cb8d9e922b18fc48a451387a6144a48ac4a1094a10042144913857209ea485c19911f3128425188eb87f61232424c19b00dd1ed61f7899c8bb319b42ec47958e062242075c0eb12821db636686bb0942129c2d7839a8ebf03e408e475980461d62075c0eb03760fec51846c98666054404f461b8f0e310230bc4df1c35151626f81e4892f13f421cc355133d06ee0dd8a2d12ee0d5c23943f3894a129c48a834e86cb076c33c41bb894e129447540eb88e60fcc075898312fe1b244c6898312ee02440dd81c3033e0d9421c898d130625dc1ef84a3074e101c4774439894a128c4c08e4f081725b4149896286cb23e41ef84db004a0ccc3af87b90ec61c0c3ad80791226129424b84a3086e10e44c08e4f12da16d43b686170c361ca42a283650f6a1e5442483570815212625084a5094e242c230884891f3129425384fd11d70d544bd476d8b6a1764233809e8d93129425184a71342260421b86c912f623e41a188ea8d93129425389ae81d703ac262c3ff146103ae4b283f308e625e450d84dd004a03ac2628a35147a0f4c2d983330eb61ca425284a709fa2472262c47309ba1b241ae84c48d9300941e984bf0eda0cca262c979098903ae1f98a1b08e625e4075835d098b131449940eb87e6286c23980eb0d920d74498491d86aa2892364c3f301d6286c2398a9f06ae2892338cf870289131635d84a1094a1b2426240eb87e6286c23986bb0942129436480eb06ba2514262c431137a1922075c4c507e6259450d83d3004a11cc26e83330eb6)) (q (ReplayFast.packedGroup 6 0x7b485390a983a2076441850a79b76429c85488e0a14f429c86450d389f21c8a833ca2320cd43461c690cfa18e0e6a83bc6c720ed227e2198431218e1b1c123824d0aa6430c060838d01d206d40ee8fcf1cf2107c7d2864307da0eec01c889f219b08c419150a78dbe41643d387d5013a224a44fc311002a07b46dd90cd11c2210444f90a7120943366dd90c90e9e224a83bd0770e4542a647188312152236213ac1ed04e9431e86385a5219942ae36390aaa19b02940558399086243346e390c4a19b16146e150cb83a2043c50846f38de6091a864c835211223a2863c5a50732431c07481b50b4a16146e190c5886610c436390c4a18f10cc21885850b0e1b1c0e290af218b41dc7e7841f07da13e475a50c38a121652860c4ed21091f1646f85170f893f4e3118fc51fa6234a85fc6cf0d821b3435c89d9210a42f6265859487831b0436385cd0782005285dc55106f535f628b8aff1afa0d646b750b981820e6a85bc509040142d636786cd216701fc03e81cca163002400580cca15f01241a850ad8aa239027d2cfa508613f3e7e78430a15741dc75a499f87f20fac4cf50a9821e1c82853c10f03a21b5c2e8905ca0f70f0c83d4c2f8fd60b1a390c64d08ce0554390417d88da30bc0be50a588ce22ea851c041027d428621784b5144616fc321493783a224da0a6c517021e17440a65077a0ee107a84fc5df08650d7e0eb805d06bd427636381ed1c1604f44bf907d083d130636d84c0a1371a5c2f8435f868604c478e877b0e221d9c3c8814506be0f6c20650998a0e370a7cdc3431f3612ca841c4ff0a653cc6235811103ae017425690830f4a06ac7984f9b9f363c726eac6c10d72168c6ea50978786173273fc4d109a61652390c17b0e4239fa82ec12f0bfa417284ac2c7027207f2844c6db021e422249bc10f126d424e0878fdaa1230c4c069508d8dae4232847c1bd024142360ea8620822f054c18981168983076408a84690981422e2ef869ca11311b474e508780660472759ceb30c45188618c86209d3b074425787a70f4a1c447228e9d028d188623685d10c4212ba7c4c35114452846508831702a63e22842c4ff0a5d1c8e2c787229c3b075c70e508388d604442568edd9dba0512506ca0d208d34ce09781d9059a34ca840c5891c1141fe2c98589074541f62e584d4a0f709e42e64b7d96fa3952328c02d00d510f632881570879317e62f835918b128362fd878f141941e62ff8d8ca0ef0ee42194627822a17540a646238c4e1aac3115075819a0732839c6df0ba212ac310c7a70f4a1f543e186210d5a39fa838c10f10893b7e08a81d9025e3b7a798ce450b6104ce05c81331e6141be32782ec9e630d0c2ff8f30a0db0fac22c506588624194219506b8db63caa834c3ed083d419e3638dc30402012c20f5065876e288a831c04300d141860988144a0bf179c615448189023c0270ec05d1c39417649b8620a0b7161c1ce417f821e05fa82cc6df0965415e009801101993b7e76f84aca0ab0354503c10f0632281c23687a70f4a1c447228145035616c2829c45907d612520bfc31902fd3af6497893106b6395233dc46d140e0c6433d4b0783b212cc3d28e45021e2c1c51e81ab01aa05e2723cebd095d30be72384ae90f71b7c43d4b7d842a081c5be492f925e2df65be8c2f18f139561d78e54a0a3174436b870f0e2a1f0c3ec86750d5a1882617c295055230ba827c7150fb20272826c29315853cc679883849aa305846a8830aa097077448e4e1d8262411c70e814a8f8f07643e350498a2e2302823c1312031411662c820715d1410e09789d4a083115c2288163079540fe47288df0e9f1b7c3a74eef821e3bba80cc3430bf6103a3a7c1d90e9d404e37084b296fb24bc5c2493192622df2777c1d11dde051a15bc2b70e19401625a86a09feb079c171822298a70d741ad8c529fe704ec1004fed8a2e1f1a7f4c02b06653f966ef813e991700cc64547c591c21f1444b4fd585fe07327e9c51711a91f1e37087c709653f367c381469f9304040e64fc78dc23caa7dfcfbf08653e961f8841e9f1705a40b083cc9be3052c6f886209f033e947e64f7f87f621227b8c01100d1360636f8dca96072c0c6ba83591b013d7e80c872e9b1b04cc6c64dcb83b612cc6e580d69ebb079c17142b78e8e0ada712c1011c4927e64fc80e89e9f008c7a788909eaf008c0008f4fa01207926ecc6471bb13cee25a8456875f0ebc544829115893c86702836c9dff009c0f241a9867213e20a6c6270fb21c540a4c14d0352052274ec1ab02f53a5e213806e82ff11b45038e4702fd12c636d84b09d0739ac027859312fd39ee20484309cf310cc21883eb083d31860b085f298530fdc19c4b7d98c22df414a8c289ce705a41874e6b809e07f26f9c5fd1be628c272ac3af154130ae36086b918550d162e8834509652bce5798b0506ae2bb2719c04d08320d4a712c2f504fd387e0ec8e1e9c4704bc7bf4e1f8bfa04bc36f84b30f4e1c443a587d513aa051c14a86209c372f844998c049c13164c1cd49f983c20e6a4b6c96d13f1381e36b85d10c41380636f8dff83b212ca6bfcc371afe2a426ecc63f09f1375e10e8bb69bab12d434e4dd387ee3ca26e1c38d009e0d426e0c0090671367e2c9839e96c7002c5b14d8d86863bac207878f0ec936160278e869aff) (q (ReplayFast.packedGroup 6 0x430e20f842e926f142449b509d85c630aa845c8bf14521f0a494c9291195381e0e887f08fa71f4c7034a1183a2043c50850598a9215e281fc1db20b120be22f882e90ff223418a887ea02f2ef4675829118693b6e0538edb02ba061468382449db70afc05386cf0d9a0acc0e681910489350e2bb84d49857088c02190b68f8702743ff46738f8619ca49bc6cf0d9a3bbc76d8200910b04542eb83e69007088c3fdc02d20c51ece4ed9086893b169424e466992760c8c122449d893a087449b81ed013a1b3c36688e51916413c16c805d15ae2a44154829314ee2af407c86a7210d12762d2809d206602748608c8b11ca405c10e89370a221b3c366849d1c16108440085d5022a2f2403780f90d4d12763fd8329100e239481f857b100610bc24e85fb026230ac312888510161f4c24285d10f66350c3348d3e820b04141e6507788f21a72833cad706b234a280bc21d126e405c7488430a0670b644045017813a0e9244cc8bb075222e243ec87d113124de2d289369b9742bc20f493789fe144404e90c11b9624dc5139016926f239449b87fe9b9736ec6e548e791ce097c44650179d82080249bd017126e097c819501785a621f480b504f805a01a2748c4ff0a52160c2c3909c9b97027474888e50122372c04e88e51d221d3c3fe487d84be21f281fc6dd100d40ce47390331131372e36f805d1e5a06b46e54937926e2222819ca310dae413a49bc6dd1be621f2442c6dd0fe224dc3124803910a200a748ce9110092216442825f11a53a4681988de91cb202474888e4a067097c4434ec1801240ca6a8c9db04fd2ebe36086b921151da636786cd048e088c17182bf0ed207321dbc1a307f6067204ec09d07320eda3e2c0b904a11da617c8df4876f0edc073809d0b46037c3e28baf1aa21da436786cd039a0be47604d51849a029407080db1aa12ebe07185a3048d28461358a1091370d5c498459b8dae238a04ec59b013a152444d48d5862622aa3e2c7c5076d166e2cd88be8f8b018c85b459b876e02742ae86c10af6166c85388d5175e15dc190903f0f8a10c41cd838d027a41da81fc6dd015a077404e8549076e014436688dd2186090c0608fb71d812ebe1db8baf0d8202742ae90c10b36429c46a8549207e238c28b85d11116350281fc09d0aba15ec81f48d5815a014447086e111aa28f41908109022a069424488cc8b37429c2cd4baf84360eda46ec1291e55235637081d903ba01447e38131147a042408a88cd11d223547b189c3033a23741888a388b3702741db80510af62ebc36e855d207e20c428b810f0b36052438b87cca07f07647f64baf91c241c4833488b89e615e20a6c6cf0d9a03f47e4409da07e222c1db903f013a2ebc868814c975f0edc8638baf00a204a44728fb911bd431e853903f1116431a513c6c10d72121c51350c787360edc04e90d1025201448638fb9117943460ee86cf1ec62472863c09d0182077481f83b700a21b3c36688e10dc23cac094891d1f6e431a85ec231011d3b0636786cd1a0e37d47604c6182ca318204ed03f013a222e1ca814d848e154c861409d917e027416c888a813b0edc445903f029a42f418e809ca19f086c163409d80a21b3c36680df01ce02740e690c7848e37d60448d06813b1b740948fb91062145c0e88df50296234438a813d0fb2027444b50bd8d821ae434f8be50d4505361db888b207e014406f80e70dba1b3c3668247049a0c8c17c81cd02523ee4471814d1061222e470907103b223941db88e1207e01442bd86e1111612cc3d387a30e221cf40a281ad1e160942833c6e114791da609e843086c31da41b0503f81c60eda7e7c1010be535462f986cf0d821b341228d511a0d3e9641888a7062e238a3b6c46111750ede3b685490b460edc44dc39521850ede219876d076e168c860890f0a921b1c8618223071a3f3c7d2874b9b5a3af21dbc76d047e090405280ad0a92157436786c10d9a15ec2d180dd01ca430c860858f072a0e34111843108660b2483383b701fe105478b81cd03da05ac18482690e961f14470474b8e9640fc44c474b83b2404c7f687a70e96226c158c12f05610ace15c8fd2824f17f404e81270565421636f88de9fa71b0411d830b1a0d3bbe02590b69d3b0b648464d7d8d9e1b346f24d078aa608e2680c10f1761322e277908498d713c48424bf383ba02b40744bb18dc23a724fec5070699243e0da8c6a913f132485e476d913e078486386cf0d9a0e5485f876d2186088c2a9824701ba03fc78b81ed05c522a61468cf4907b239c4198317115120e668e8bbd052a33aa3b6d099218e227c1ca90bf1cfe12d40f086cf0d821b348618223099e132c2a985510592091c1228451012202b406e8ee50622322c833842f080e173c2f5866705c636b415f81cd029e1db441a8eef026223523b6c90f17621b7441c883d0a2e35f45f98bfb0eda2f8241ec1d102f227f47e948398dba043c28b883d141a20e25d8c8331dde04c44694ac3821e210a487cac310863bbc087813117662ed45d88437121d2b0e28b8d071a020d6456150a785b2230244fc89f01ca4344867858b0b1e029421984310d9e429c122906704720fb420a83ef0772247486982ff219308746d250a78622227c86890cf0b1e029405580ad086610c483383ed07de0eec1f583b9076e190c8698511002a) (ReplayFast.packedGroup 6 0x98a87fc50503fd43f62de85bb0da53e4e10e8eb69d9b046408d8ecc89571b6c23485d70c9e3e4c25546258b3e1ac431250fb89da14ba87cc6030c02135287bc58921eb15d47f54d438ade350a6fdc3ab1bf631027d4c1d71f5143ce1b98390a1e3195c877c6e30d3943b620e804d06a53a862bf80b51d412136426885c925324a440049fd869a27f4875c50b0da543a64ec852ea0cf419c69750e786b23322426c84d04be1fd2872c3d307be3652762c043002937566ea8ec51c35167e36e859ea1c7141429750e189a214ba6eacdd51aed40168028cc319ca0f945d050df87c2330286eccc306ba2ada86dccc319b20f6c5d050d9806e0ce286bc55506ed43562f190d389121a92868c6c10d6a16ba405c6dd1015431e29385211c85431629185291c8500ee01d8472a183140c29950ab840e3d6a80ac5412029428627f89aaa13f147c5388494a13b05cc0bb8b96914b13d42bc43179052229418b88c6a127205c430831710a1424612a8ea290e721cc43c8467103d2076235881c910f221c42d4a3581fa28d25c7c553171d31de2758c76960f1574583459b8dbe166a703c1d71c0d421636e9084a11b16848604f1d8b023c724c3c609130d3d6e2728a248903195c2404e6b8a1e39aa52bc55114ad0f1609b83c4994f0c7c7ad4c9f994e32741ab8c9e8f971f2c8094e838a123a0a748cdc310c525fe1c6897e997b168465e42db9d220b6c4604edd83b23b72845c00d002201aa834c4ff09e214ca82fc03118514176071824ca0ab15441bb5043808a25fa81ec4232055407e018901ea06713d47fb4ea38086387a6eacd9507b630123c5cdd50f163a8a802d005174e0f7c5cc500587c60f846644fc5817e03a20fdc50903f52e3e2848b8e9ea7141c1c685949e77329c64e835d15593c96030814a94d70f7c1994a6594ca0d5c5354d8386ba0d646c1407b80f640f2791c3df07a62bf240ec45d10393c2e2738c789d230b644354bc3977e2f241ec8bc298ef138c26e8c769c7f137c27284eb1ae9387e28481fc9bef37dc27484eb199134e670f83e507b634e270fcd2907ba348255ccab9041a2a326eacdd51d4538765ce8ba11732144c5cf4dd587ba0f946604ccd83aa3c8a65ec4ff11bf13b4299488791be09744434ab3997a2ae45598357156132f6666835b06ba32f26e1c51d0a36241a082c5cb02092ebe2748f4e96c3150c03b8f5301352c1e2718e5291df327464f835915591f2e37087ca91d3075479248ab88c223ba447c43320d210c241bc6cf0d9a20d607f83c89017404c28b87ca8b3f145c2cf480997f20f645ef45b182aa11842d847ef883e10c23e1c6c10d7240123c5c7ef173d1da61ac8b608b3b1b842ce4757845a029412343bb88660eec21847558456057418d830c8e4308ac18e82448e2b1d5c3aa470f899a09fa1dec3bd09291aa61908e3e8c432b5c06a8b56868b1b7c1a243e98d9e1b342a982391bea02140e642f993aa06ac17740d788fa1a7204ec7c3013a422c86390d50b0e230446186d703ae15ec45a80b705b2174402e8e1d1172108445b81150c4e434c82e870d0e1e224c3bb878b070a0d041ab8a23074e0fa204ec82721160be42ba87c3013a230406b8baf0c4217bc6ea4621a11615d408782d903ae161436086b921a61c3c38a8e450fb2188418886a90d3a173c3118511213a370c85046a988b611e40bd8155117518862ba86c10d7212d435140d7a1160be42ba8809013a12f406b409d8d520b64413908b05f215d43e186a9013a078c40480d70c420c442c3857b021e1c84453888f118a127c70e90d301a6234438681290eee0e141a090aa8e431b7c5834621a1160be42c285830d821c8206bd08b01ae1da431046a98f86035c17c908b0aea161c470883510161aa41648dbb03da25fc2188e91027a4312354c10f115601747ed831302a60524354870d0ea23c2c178480ba116035c17c85850b061b0418e880a8ed3422c06b809d0a52091c683808516c61da2405c6210e431c847524809a1160be42ba831d10111c8684f84d48c4315cc12642f9904e230416c82f90aba230446187c3021e0c6482890d285f3422c46088c30c422024188858701ae0c8c360824705f23784390480981ae0932390c1d1021e1c8479d88ba8fe31fac5114621917a15ec04e908b0b0e1fc440486df101618844108829016a3f5c16c85d11c3e1e9c3d188230faa1ddc7e28623070a20b42888341027a168c8624621813a1fc440482d9013a1fc440481d910161b7c310480b8dbe0b6484988369013076441a88e920aa05fa3f8c80520661fc4405908d101121f61fd84328877043c09782d304d6054c84890430d5e10ec3a447fd89061a8208fc0f7023d127643e87fc85670c4c18a883681af422c2d1908b01ae431c86881df0b0e127404e82b3030a07b482790b520bd434e02e81489db73b6c46142b3813a422c06b90c70b0612740ef90d1056624ec12242b38d9e1b340ae90d305653c0623d8f00a1ab15d451350d39ca2413a868c49d21393b6e18a88a28567088c76d81bf0565431e04e905b2115223e05b80b5111d1c4e18c872081af209c85387c303ae024402e90c70e261c2444080b501ad431e0878148a14b429446150b5857e088a82fc6cf0d9a42d483a4baf8906417c5d78eb48567088c12280810565227e73f889f0bdd))))) (q (q (q (ReplayFast.packedGroup 6 0xd04211876701ce14e42088c87072a36fc09e850b1cd63b0c741850f1ede0cbc54f81cd06de23246ea863f14fe382a464c4230a3e1b8c72d8fc10da61a0c6ec4767919207643b34901953e39ac7b78c870a1e3a0c6df850b0a7204f4036804500d600bc01884111202108c1ca8ec3065e45240e689071c9a18fc32286d30aae454428f916e920f01b402285391b7e39ac741806b005e00c4208890108463c4c8458e0b14fe241c1098205170a0a8463c4fc18dc63f0462f51519cb645446ec436f839a3f54182836f12cd45be4658dd59d1608246ea49079786232a480c901120d42165e38c3f055229fc6a04901990e01b41ca8901190e01b41ca908500a20d040ec8360a2db0e1c19a425b9102096c3ff516b8b860f3276ac31b1da945a620884068a17142c308902aa17b059485e43618a3a0d828b3c46d03aa19e28b2c6e30c92178c21551638a16181481551618aae0bec11c515f88821992821c44b080d2eb62c39042942f2eb450b515d8a92152c369515b88d221b283ad0b320e91e4e2648792a2b313cc2df85f0a2af0c8c12151559cfa13542a78ddc9fab0b0c7ea4943928620b28a9c6b50b994546287857709aa1e6c2e64e3f8a92153c77c4c778ffe4544429491f8996247a62dc7bf0ac922262df83cc910738fc63b8c5b09b23162403c5db0bc21352400c88304b620023d0c7a1100e22228a8c261117d201e12d8806a29f030405d837aa23316fc88c514d8b1202728a5c24d0102091237dc6fb06711d9e3b390129f83444c2f08e5a8ecf1e9c3b38fc0a28f32641488ba6942f285c62e512b84661984187483581fe10fc1f58835225610542699146a293039c036405586fa450402a5147888e07328a2c555088a0df28a1c387190d45060298ec306f144fe043838b06f1435e22290d6a27b07fc74280471bb944ee21a8052a273287c1c3833b0012002c4aa8350a26f0e1c1a8513589e22a2a895c43f0799448614982a505522eaa84ed09d05220a8c67d509d97b20a2c5dd47f18fe2382a7f2c4cb09a617c27e4c00b005a3c32412c2b31049159e27685669e9709ac6754f0b807643f2779c4a51e9539d626884cd0a69380e7a482809b3b0f4403790049a7313342bc416382c60efc2294d0d852a3082167c315059d2f0e69c8bc297d7133c269827f212923d689088f4976704145114a598a9a0df2527c2cd11252936292852b09a928fe7f281cc946f1afc20f4a2b90a6220412e88be942f2eb4681829117c5277627584df1a49272627184dd09ce36724dcc4dd1e15269626784cb0a5d267619786ed0b121b4a4c1c32d026a3f244b3c607058d25667b0819c92af3ad42d7409f804205c404f493589ca26647ad492b97d61cc247bc01300160472448c63b1de51fb66ef89f48de30c0c49541338b0204ca2dbcd430d3d127684e8b0b02ea2cea202c83b11ee11b447843f380ee1bc20e5c407085503b6166849c807b269425084a7073600f40768a17006a2ecc0768a171dc600f2076c0ed14b224d2076c1cb007b256401e8935080a285c076802307e634341018957019e16dc3f6853309da13bc5268a4f1cea1d8c15482930e06260c4ee8001005e03e40b6811c8fdb0fcc2828d0c8b6f033c4ac85970b6e16a452645b79cea16dc3b18a370e060dfc44889b8880b00f449a83f3203634321f9c959007a24d41f98a17080a3ae41548a4e880b406c07543f392b2008c27581e50e621d8450e80ed89420f440768a4f133a28fc1ed912b01d503b61f283d912ce260a01ec03d146e1fb425184a706ee0de42658e02807b0fcc52784e912b200f410389c8807b01e401e802303ca29643958a170de203b44c18dcd01d50fce4ac80231392081c06a83f314560d6c23984ef226a28dc03c8a59142e026c01e86fd0de203b44c18037080944d625184a706fe26e47a784e5127e29321f9c3f30fdb296450b43f389ee0fca01ec4a5094e00f43f64a59894a129c1ae835908e644b451540ed81de03b452c4d0d88e608244e44a5993ba296451f4bb38d9a1aec88285ae8fa716cc1d942f985f22eec1ec8bb285f30f941ed8d0c859f0b3c13585fd0c9e1f4c3a3875105f13dbe73580cb190d3c7e0af81df08f606823f2cca702ba3a040d080331edd1f462328f1f0fca1f420a3c11503b2051a899c5e50bba1352898c32f0b221b4a897c1dd015a068a896c5030699448e0b39122a25718ec21943718cbe13541b88456a25316f42df89b6a24f05a4892c663061544662799118a247058c00a4df385a637ca78dc1691e3544862ea85d71211197e32d865f09a9447e045837ca23b140430484d49e8700c47a1511b806a020c05851198a9a135288bc0cf00d144560cc8ed2925b0ffc4964f6b802207b413c436d8a820db2207d0131ed6103a889c5db0bc21c8a826c32d0c0e1b4a78cc56d1e3119ae0eb805b0cd5014e04680529b470e5c643c04f20993216293852109a9317e302864898a7368c1004bada2260aa41498bac95473214643835b15452a5e54b8c5318bd41362878350953b2a5c104904c952f2a7454a8357152d444e5bd8295184d444626784cb0a69443e7a4827aa21b003c0ff510b9bc2440c1bd45c38b8e170c36951098c121b4c2e3841e98ab0f5462a510787b231b247ac8f70ba223d2882c4f50675440e0618ddca2031d64104872f0e82) (ReplayFast.packedGroup 6 0x100c01e440b91d61aec01e803b14022654154878912e10dfe475803b14022654154897103762734179893909a20dfc4fb80f908161b344e0823b047a25344ff892b124a00bc021821f1f0a3c22205c8eb007628040dd89cd0d7600f44ca82a912e203ac07c894d08070fec80041bb88160a3414588eb051e26b44ca86bb007a06ec31e83f91d3506ee35d803d0942128c0dd80eb080625144a4440b91d61f4c14a840b13da2594505440b8fa6102c475829514021aec01e8699150d102e3e9810904d21aec205803c8fa709a447586bb007a1f4c47c89710817280c20548ff80123e323e9c8ff0fa6265a47fc97311d624544f648eb8d7600f425084a30076393c47f89ad0536265c0cd88ea91ff00ec727829f052e282c47cc6bb007a066c47c403b8d7600f401d83f911fd393e72789ad0542258a727c29d053e263225fc7870f0612fa523c24d048e08cc19149d1859a225a4d1c20713311f4e3e98a0b051627a24c0c5050a651f4e14982a513a1158e25184a50816393c2b1898086db12842528647086100161b680050fa5137626e8029066523fe31d8e9a8d87191c17346bb91fe1b0c52386bb08b61a8c2ba91d291ff128c47f89a2948f268c251876d1346128c19088fe9347128445e476d8eda209a22fc81508be203a47fc8bb08be230a432c86d08be2192455c131162920be230890511fa119c420446188c220bc423446188c211b447f4563948e0aa44d1440b8ac6102c4c645638ac627a414889ac907f20fc23588aa907f20fc22e883aa3a71284253839aa3a3180c30086c71e323faa8e7c3cd0b7e194c35051cd8656128437386590a0d385619c833700123852821c445208519de2eb846f0ced472e36d8f2ca39303bc1ed83b0a38f0fb475751c589de18f424b51c385522ea2807c6fd201d47066558c0f0526323a8dfc37d07213e865468fa1155546f6213812297272e9c5c9829316e546ee02e8e54a13713cc84d51b989de17c24bcc04d12f13bee3708efaa36f3ddc0cf51b59ec2067a8d9d03706fa15543514c2598a20a5461251b181920052770c30f039a094c77051af815e029c6e3492b81aa007449590aa909b149c42691ad8cbe05aa17ec2fd064546ae32f830502d546a632b869e8f8b1cf43e251a788de24123e2c5810f89208e4108823105204cc41651a59c3216ba8d1cc870fe1386636386b90c91167e0eb805d1c32167a8d0c3210349467e28284ef0c6a37e487e855709a943ae282821f0a65141e28390eaa2070c547cc50559bc2450482a9102a33b171c22083cea33737e42ab9132a33319b42b24d6784aa091a6b1ce110aca359c3368d629a1b343460651978c7e17aa850c1210645070e0e081c282fb07540be411783aa045a7a0c31d1e81212e188884a9e1709b478540d78cae035a7e9c4ef214102060408fd29f130ee47c44da1805636824dcc4eb137146561fe9024933b12844ce4e4783aa391a21dc3130875281e0ea8a068c4f0b6431342758c1609d2844c31921113e262688f8882ff07440bf467b8db619ea079c5bf01e5464e1698a30a3233b0c1aa518f8c8e36928c6c64b0d451e563ca8774a3171b6c2595189884e0b9a8c3c3211d5946160ef8485033d1e3e1a187770f1e0e143588c8ca307141410f8e98a303104429c517f8c5618dc369517d81063c528bdc5a30b5643f28bcc3e107b634d2765c4eb09ba3072426c65d0cc2321224ec49d1d951e863d0884ca2ef11642298657092945d609e86111cf13526276857895b345d456c835b1a9145d61ac835715bd347e1ad8d1e9137285c44d892ea2e707741db51718dd23b623eecf11037e1f72569c52d04452b2e565835715a534ae1ac835d1a552bee2d48ab295d32ba457d83d315fd045e2358116a2df1ba42968648a2c7317c21551518d821a82644c35d1911359628b8d64a293196418e8ea4a2431afc3504df38dba37ca7c3c12f05a63e1c51845b1821e16c2865d14d0b5d43060ee80ad1f8942761ab8b989f3716047cd4df38a2e37ca339c6730f4942161cd83a520e303041c84fc186863c722a3cf1b092108a603c85470451070e0e186d29d7713ac5284dd59bfa11424ccc01d09ca26640f2417d8db605f26d0c4eb03c9364635f869e9ad3448484e472585222af2335c12f064e1c947d345198dba14643354d3796da2c0406a8ce4987706f40da81a097730d6c6ae4a9f8196368251eca7f0fd6040409049578992134429089569223181c7689094920f35a47828d909203171c1e348c99ede3772459c8b318de084c61d48b38412081469b48738646093216bc2d71b4601b216bce6b05ae14dc2818bb92182458c81580cb0b26133475d813d1e22422c13f8dd7058d212e42582a52139212e4258b89051e2dd2425c28d054e30ca40ec81d10e50b5e16b88528ecf1b4c225916a8a171a3c34186d285af01b48458dbf1cd63dbc16b8e6f190e3b0c29c832f153e382c2e080e71faa09fa1b7c4f322a90b5e643806d008a19441ca890106de10cc29c841100d600c4017908b1b7e3a0c7b78e6b080e142c29c8e0b04d2116c6438395027a3b0c1978a9f00a2039c0e68fd5124e1b543b381890d260b5c16a884b20e228f2425c84b1166432c48842d78a320b5c8424767849a1a3c377450b92020b9c1b7c539190e01b4022839500d600c4017908b00a2)) (q (ReplayFast.packedGroup 6 0x481e09e81cca40b1b942d7520389e627042f8520182c2073407e830ea3ff25247d75169801e45a28fec4530cc91c4e0878712a3f7382c29c51a58b860f2a839c8c320e623020e4c6e9234906e60dc81c901d147e64bc8352a3ef28b40fc51f5a3de25340b551f383ba067a8f8c6bb128126164c2827c8d271a1c34951ef81ca03740e651ed8c1610e28f5c6bf05ee0b1a7c6c32f1bba011c5ae4c23808e07fa532c00f1f19298e6218c23052a2dda3b4ca6314ca0d743b451e9884a25e41a751e7892a12441f58f1aa3cb12ec21c51e38dc624926cdc5ab08712d7e2c4832f0dd243e421c4b5d8d7607fa531cb5d16be0d6c5314d719ae2366a8f0c3e11011477e40483e51d5547762a591db8cba13527c6c0091f194766779860d09a9458e8b18432a3af295420384130861356e1ae835b1ab635841ea8d5ca3ab0bec87e51d38b86101a8e4c8071c31425e33084d497d3197c84b4be18b862f6e07f83ca8d271a4c21c474f8e9e22f2542ca8507c20f8c6944a859a460f9469f4a7d87be2f1253dc50706a1183e3078be1150a0d645f4460f8c1e0d741ab8a7c8c1f29ec1ad8bda8c17183c30584d4a36f448c22b519f8aaa10e276ecedd1bfd466e1dd8106a2ff18b431c8438a2f7181421c4d7187ca0f8c6b8516b897e1d6a61ccc37187e0d5c61c492f942e39541ae892ea2d3004c09f515d822a05228a3cf0b1cd944c607f84068837106c218511591d606340c18d4ea21f1a143488438a2130b8c87ec6330c8a10e2874c5c90cc9438670584309a8b43143514c89958e34541ac8d1696a329845a7835916a130c64b890fa960702140664af18be63f640474aeb8d7a1b3c2d74aa78326077c218916908652a965818c3115d60d5c5784aa395462a9c6448aa4954f0d5c1ac8aa68fdf0eec3f74adba1f2192256ccad915b63512859ce191fd541d63038648a0db09b447c82c5131a1352826c491092a197c8365001a2ee12327f4c26d039a37144a04fd58dc61a7a7dbc4bd0da53ece2778eb69f1b00447624f79884614e27bbc1bf036e06827a5c6bf0d6a19227a4c193030e0732113c2271c62122a79cc55713353cce30a82e69a9f04fc0e64adb9a9e0d7456d4f219a3a0aa45de4e358ae21b944e0867d1c693b8619782550a0a3b8256fc209040e2b7a770c52f1d3743e42b14e958d12252272dc4c90401394615c90389c9f143c7194c518542314271cc6bb040138d635d84d49bcb038c1114d0d81f200525b7cde51a192cc65b78b3309b22cc25b7c4df09ca2dba713c29d05423082701cdc7083d37e604581cc9bdb197c2284deb81fa04fa6f2c2a9228d377e2728f569ad313942748c068757008c1d54c538a823c82612c25d1119302e5f782a918c5213647c827c8f63004400785211099113622681c28edf197c22b44c7860a08e2002c4e10a8210dc2d987b1098e1dbc37b800497fb0a8c1528ba697bb2c9461e817316ed2c160b28e26957304d408347b588fe1ed2554c5f50d6e3ccc4864a878dd214b476c4a458026059c6fe845886c31b7c0ed805f06c128fe6b48c2516f128ee1668f4a8ce30c9c0978670846f08dc0b28f3893fb27f41038209160928ce21c897912fd28be2758fe8945b012c02381cc944316cc8e44a0b85fe0732464ce83119239aa501c02f094120264048a0317fa0f7c5ee4a0387a60f545f148099012300a500ce6b20720b7470549ff811207324fecc2119ce083c55d437986f60de42aa845493ef397c6a449ed84aa341a4f4c1cd1ec212822f4c5e913d216ec2de85a50b5a10e24f4d0e10bd100ee01d8ee092f300ec4bc49d98076467a283c03b0a0d273601d91b6938300ec8bd49ad8076466a4cdc03b22fd265e01d910e932b00ec83a498d807645723b3c03b0ecd260e01d916a8a1700ec285497b80763f524bbc03b147d25ce01d8f7892e300ec6f549658076380a41ac03b1069258e01d91308fdb00ec3f6495f8076260a4a9c03b2211249e01d8926929f00ec874494d807642ca2e1c03b0b85252601d90fc928b00ec4fe49418076314a492c03b2099049601d8124922b00ec4a0490b80762762113c03b044d23e601d8f4891d700ec7d947d380763eda3e7c03b1c7103fe01d80fe8f1300ec7bb46d38076394212bc03b04ad1b3601d87ce8d7700ec74a46a7807628b231ec03b0d4d158e01d8e5a894f00ec6fc44a5807638d2251c03b1bd9128601d8de488e700ec6ef443980761b4a0e6c03b039910b6164895312da2ae2205c03b0b86302a201c03b030237921bfc03b12f20d421b6c043043e3c1a1aac4d1099a14ca0ddc4d10bdd03ae3238f92807b0b74218403b81d61aec01e8f7f00760dfc35d803d0ac60d540dd8a450c8e11cc1ab899b07ee1bea0ddc6bb007a12842528a3b06fe0db40dd847306ae0d5625284a708720d5401d897b055228ca0ddc03b14420aa44bb40eb81d61aec01e83f901d62aa41bf40eb880626b450582a3037627a44c680f906fe1aec01e83fb200228bc4af864701d5100e1bf86bb007a1284252840b132e0aa44b98403132e0aa44b986bb007a03ac88a894e88171aec01e82a5054e258c20580eb12162522205c2a5054e258c1bf86bb007a128425284038c8e0fec216437f91d600ec500837f13da0a944ca437f88160dfc12388eb132a06ec4e6803b14020aa44b880f90d76) (ReplayFast.packedGroup 6 0x91c1918d0703ba3eec93b42cb8dd205342b68573059608fc77b8adb072e09b4901842302650b2e2d183970ae615b4374814d20f60c8c12190f915b637841658a75037210e4901894907f20fbc8fe42cb829a41ec07380df0ada1ba42b9832315b6173c2ae85971f76422c6f789b3101a09e41278b5f0c96497442990a905a244041658896a2033e94191901685a34404898882505a211b43395131a2ce0b42880c323220220945ee849d041234ec0bb8b54a203326c68d8b4d220230d283dc5730ada1ba40a6907b14ea06e456d8dc99b92480a83dc14d139b07742d183970ae615b43748fbb211643e456d907b0d8a16f4901920907f2273283dc4390386071c6be8dc987f210048f94d7d93de456421584d114a6107a6a6cfbb1365267e0b08f16829b0e640a688bc928709b44b948d783ba46d243ccc6123bd1ed618d8bf30cca1ed423f811b1b91208e35291a90919207e43c8319103d11263d891ee82fb197c2e6414d85be48540be8575089202ac05686e5072e12a47ef90d115d616bc06e80e50d9a1614171923d0c7e0c74321814d1852376426a899f104511260be857505be0b8c87a863f0b1245242244823885612344c3907a8893091c18bcd07001e42da0bec2df062e112407180ab014a02b40be80dd01ca0b8c31f8feb14ae35f429686e91db23fac25482451a0e368c49b91e702d20bfc230884b10fd11261718317047e3bdc2b980ab014a02b40be82df0dd214b431f863301c6368c13683970b463b9487e84491a5a07c478b816123de28d4183444984da039406e84a10952235c224882308d6118422684069047208c43f44498892124246bc26d23de371c099431782fa0c5c12641678952116c0b38460862f0b8c0be82c90dd218fc31983970b4649fc0dc90fd22620c5c7898e31250611846a6810900de108c945894311ad3536121830110950c5e0be82df226249fc53a85a3072e14b42b9856d09520c5c0f58da3221641343b784611d8e21fe6a68adc862f0b7c89881d924fe0e5c2969283104a0c5c43f928b08463c14037872908d612b43d187771e3a0d04307528b8632235a898c5a324fe29d431986e902fa12a486081dd17e60edc92a80bb136505f60be82e297bf448c00a8491226105f616f8bdf048208ec77b80ab015a0244188852d1fd618fc1cb832301ba03946be89371b46053c17a817d08463ca444d4bdf85be48545ef5167a2ce209a944c0650be6371c07f841e97bf0b8c3748bdf17cf3bdc11e8ed897bf49fc1cb82df062212a49418feb250e108c94481dd00de1254394846b17fe2a0c1ad8be706ba38545ef528994ea24da943c39702654a0e1648397037215742d190fd0c9604cc2119283116e4a1623488c2a5074a0444e8edf119d4a060ec8678a4ff086c16f51df811208e2763c2b311453aae75591df1d8e2022235c4a908d549f66668816a4f70c0412141339126220445c81331169208e4cb884a82fb235c0be8822a4f3043c3075053a0a6124293bc90f07d2091a6a6cd5306b6353293ac0ff130511ae202846908d6211a939c06110a549c68b08246a4bb124424a844924b919ce36d8672a4df353c8e946738ce612ba936cfbb0cbe0df271ad0c5087115c629685710dca2bac7ef895721661b34403457184da1b942b8856b1c6a2b6a935c0e701be07328ecd1d9087149a6374895696df04245b7414d829a09e2933c5bf020d499654b860f05462b62931ca2d03f902a605180a900294986218843307e2288a92fcda71936389c5cb5207865a12240c49207085548260af9208a4bb108c478525ba18e25c292cc3411e39495e4a49006a4ab089c74052538d821a8a904c1c10386057490452519a3630d41078ac69a4f1afc693524f88621844447524d8c2210a2925c26d0d7549267358a2290e309cc16f481b90e2206a923c013011623c20b3cfbf08a505960b381650cc93f468b481cc9a9f124421384929997448c88f42d190c20b4444e4c3d95a234ec1078c3c91af231c44e88d70266223247ecccb19c123c63698d4e907f20fc47e88f108ca2102216c42d1fa1332e55b835b199549160148b08a487115c22c83eb079549066098cc90526324291fc32b039948f6403869ea47700cc0924d7187c235c28bad175086148e61fe85eca35b34b48d65237865a135430588f9212948d676c81fb0b5d48ce27b833aa4633d2c62f894494170cb409e8a0b1c1548be65b8aaf06ba32b2916cdc50fa5184e2808612a4571b9434f4b3f968a2cf41ab8b3ea453321c5595227972e0aa465d5225951a30541ac8c12a44732dc657835b155d488660e8c1506ae304a84ecc11053e32ea828ccab172a0a546474905974642745cd4149a0d605247dc9051120941ae481906b1211487e7ec8a4aa43b00a45b9521b8c160b1a90cc64712cd1fd602e80610fe9485e1f18ae6a42b14b417151d39292474a1dec3bd0921484e1f885cca12f152c4b84b0789ce13ac5838c7a9cab0c3c32e9096942f13bc4a485ea91a3020c1c848c59262285c1ac8e54914f14144a0471591b2231446888a71dd61c547874bc190622314468810f06862f02330c65d0cc229328edc6430ac534b61958439094b12948ed4d278ab6447256acd2715aa0d64696521191fe3e72907c0ff079d48366e282e2a41703f44264e738cc639ca904c98d0cc9))) (q (q (ReplayFast.packedGroup 6 0x1122139c00f03f9038612382f30499036e0a4832d0ada036c3748273014a02ac6e285730c16114206dc273047e3bdc0a485730ada053417380e101b511462d191ef05a31bc421c40e18b42169c282923681b705241968273014a02ac6e2814d05ce0b4407080db008611440e64273872e052441885a90ada09cc2b9860b112e17048ca86e91d6a249478c8575029a0cb436a9203084610041f783f9111a233c4668a7508a6143c4298ad911aa0a6430748d5987a11845e0488d8b8215d417b8e251b920c8a139c2730ae605242b6860b0aea0cb42d585a311f210e478c86d503ea2232467d08b04860c0449348cd8ae605242b6860b0aea0cb42d585a311f210e49048a7124f624e2139c8310ae605242b6860b0aea0cb4466832304e60bdc75a8d9a919b0c6c224488da4f62232463c8cf063220aa446c7eb0cca29144d94831857205222b0c2e7029b0e5c0a4814d05ba15840f68c870ce719cc78b47c58b963e2c3f5478591aa209236ac335127e004c6fe45618ac205240a682dd072e07bc0f686d51e3115860a6821b0ac1166e835859b0d773cac45e4561921e15841cb8149029a0b7464386bb086210cc927878509f11aee1cb814d029207b40f782dd0d761f12389d0a911c620c446c871311c11aee0a4814d05ba15847ef839703de07b4643824d048e1aec53a832d0d9a08cc191843322ea046c8f946bb8d761f1626a86d588623e2421946bb846a0054339c4310776288a2b0c21d029911268d18430829b05240a681ef1e3215cc2b6860b065a16ac2d189c111f245bc870414d829a05242b0852d0891158605580a51b8a0cb47ef91ef03da0b1c228c1011e2d11260a4814d0862382c0f68f1704e20e5c8d1414d82920534031806508a214b43748feb12ae42cc2c19133089210aa228c14d00ca018c0a484310893382c12383971eca468a0a6cad302990b2e16c88cc829b05241cb84310c2207bc8d182230b4a14a42d68d2c829305341658673029215d422884491b7609b43728397190e10c42ad80ab015a199c101859701ca03742508223218a14a42d291d90a7635fc56a84e50ac21f043998da11dfe2efa2adcee304451126228814d059605242ba86e50ce6080c2cb81b9121e36ec22485290b4a431421c8431082e476429d907b1c72002419d8b5115aa24d46bf44498dca16bc7ef90d121321122228c0e30596018c0a485750dca19cc6dd84510a2243142d2824d04da10e419085f5117a42a444644519db242dc2d741498ce636ec33982cb029210c435d80a5015605346e384330daa3b8c05685290a46248c1cb85ad0b4a03748f78c8712a6135452182010022156c11d8de1046646ac0b589651f7e11447348da48ab7148c29485a5190e3b8c49184311b8e16b44a984d5048a156c72581690645156e69391ad0ab51b5605580a50a52148c2b6823f1dee3c646e3911d077240e420f46bb8ce60b2c0a484310d7616b42d48397121e06e453a85a50a52148c2888247190e37844a984d520f6155c1008439122a17d46dd88bd1182059c4f046bb8596052429485230a2219cc02886bb048e10c41cb8a530f8a039c06f86d5083e17d436581cd1ec642a46dd88bd111b243446046d5825236ec45e906b0b361b523e2c43108660eec1dc85f3046a135235dc5a9029105964b0915682930b2c0a68de50596053411181491fbe2bac165867301ce037c35d8ef7045a368c0b246bb829219cc6dd86ba8dab36ec79546bb8596018c06f80e700ca01448688aeb048e38e41008e290daa22f446e81cc82930b2c0a686730ae6052477b80bf045a290c11180651d8a0e5c4c3843082930b2c0a68de502910596944843082930b2c0a68223059619cc218814d01be039c2d585a3072e1f142b98ff700c615b481c820104da134428686bb23fe4a24009816504fa07340948da51b760194028855d062208f4578893f208604240a447c5886619ce165814d0dd214b48e8916f0ae219cc19780bf1db227040f5836e8ce70534165852d0ce630ac7f54673859605342968223059605348e8916f072e19cc21192868ce735f40e39202895b12b433987a3118e1f144464e898a4e1484317826d0ad316942b142cb9d1247f416591311d0a02b42ba86e5065e3bdc773823b01ca43fc28285691d6e004427791a923e947f674482cb0a42149c918832f0b1241ec74d51319d120b2c1cb91310b4a47f473a92311e8243046c290ff0a0a3adc008889109e20a0491ac8ff118948c67428e88a42b0c7411c51fda2623a242d281b924b60b2a898d1831d130b2c2ba86e52469112621884331cf2107c1f78e2085970b2c89890ff002214147448ef704763b9c2c4832f089205342d6853512ca13bc6d251e7986a326c1038ac6a36b04040e644499d1202b416585210a4e44c4197907b21fe15a42248b5e92e309b44b84e899d120b2c2d491311dce43044395167918217444615159817649c2898ce85059544062ab8246a0f708bc77b4e89a3060b2a334c16123dd0b2e33482cb1dce3fba44bc6e90c91213e37490f91a59203637492310e76108c90142cb909e0b2c0a6842d1019214605d8238909f0b2c6df80431d323a2426484d11fee09ec2f5889a901b217c4278851059e2182334c14d05a310b442942cb8dd20b2c2d78ed90b060b44056866885a31ba42d78ed9049a) (ReplayFast.packedGroup 6 0x192240fce1b1266207a647cc0f172a0a4464745518aa2467a678ce9115d510fe21f9004911b146c575443f887e1e2a014c88d005200945854ca3821e2e8248fc91f1115305e7138b73053e2e9a60ac2a918292e7660b82a9173931361538c20985b44cc70c4c2b83ba3b525f5ce9904b21a9c1158e6297cf38647a591e302912bae5758c1c97833f94445425792c6379c12b4b5d808642444928b5c972708ac1914b85a44e30425b7c5e10ac519ae0aa866a96a3038413f4aeb97460aa46734ae1865a181c4c647af8c721eba56fcb6f17252a762678e3f1e1129162bb8ada934f00ac4d349fb93c2352242ecbd5189a0aa46ab485590aa2172499ce1b12660f846cc49f98dc62b6a4dfc39520c925561c3895514a522ce4458e1890671b8c35043db865a47b212ec25d1065084e102821307b622ca140c2ff137e0a024fbc39b084e22da3f2c22f0fc9278626784cb0a6527360129244934f008c0138b129197146c465499382ba477a4c3c4271ee925ee022897e91c74014471878a92af0e6c1c88053224e258249fc6c70d8217343914931896a45d2491c6ef1c61238e8168507082246721edcb8507b63162470c62b0c6e263444548dd993a2e541ed8ca291b3153c44548d5982630641ed8b72919b153c6a448ad89a20f3a446cb3d00422e6243fc6591365217e68b8d1b06ae345242cc1f31f09215628d851710bd213e21088b884bb205c12e8820903f35dc1f18d6e901b304c400c2a9199109667f880431fde02fc12c47e583ea13523e8c4d31a71019e00680668b6b16d44d347b5a32239aa3d8c0db00d91dfe5d18c1d0522325a39cc77f0e7240a23d7c62d131a44ca3c4c1b5033919de29690b28b030c6433b435f8b020d7a110c2210d851c560e3920a8d9b0b648ae46798a9627da11bc02513f5030e06182368cd7074433546518dba1eba18fc31f0fc915a606d839a895b036c4fc44ab865a25ea228c3130fa10c5618a84aa84c3098475043b7972a303c1548caa84b7096c429439985460a945e44397819a0732168cb9918260a4464842b39002215a146ccc918260aa45cc427399220a4c609414d8b82499a06dc39901b50526715885281b705240a682d10c0e036c2ba832d0d9a1ba41398ed921a216bc2c2923d063a01ac1908397100e1a7464381fd1da60024614845080d7010c7e4806a84e70b44293852101b60524303832d0ad1036e3c4871502920cb4139839701b602b405580dd01ca2a642508c8708a1036e14680db11790a3613982b317e602ec0ee814905a2181c14681f514ea1e242d186e913660edc92a40db85660a34268839702920b4406d8273190e29d437487890b462494325856d0aba1c540a6832d06221ed47829203095a21845598a9700c22a744fe44ada50211a445b42b3917a0acc16880db029209cc48789670c7e42a4303828d03ea0e5c53a86e90f12168c492864b0aba05343288ec71c620c1c6a78461044a12b4152828f185919469398ae1157e0a4c54942b385a2052485486070dd21e242d189250c96157418883231c6222f4230867911850a361cb814905a209cc4878c8714ea1ba43c485a3124a15cc0a6832d1e32197c4a9842b051a07f40048011122a0cec08e926e851b0b4438a81490dd21e242b985a3124a197c2b6884f072e036c6438967059209cc0a690c117ce353c1468fa50f62214a146c46110fe209484482b3115909ce3c4814905a2181c374814d065a168c492828d103e20342688273057e49aa139c0430ca2482417e82731a9920360a4814d01b61c543c48043072e01ac01785731fee0cb478c8a531019207e0a4814d01b61c543c4804301be01ac01785731fee0cb46d181f522aa20364e0889a851b05240a680db05a21c543c486070086194406f86e90b4624943258fbb0ada0e5c1bd80e700d600bc2ae832d112e382c4e682c7101a10ac2e780f307f206f4899845303ea21541888243044a207c5e0846119e20a345e2481fa152216416a881e90b311842564855a15221545e084611f2a230a42ad0a910aa0b5442d485588c23e5416a886c8f131c540a482d101b61ba40a683971db216bc2c2878890633c5c48747898c0e42546438ea31c3e011c5f988ff1cde3af238ac5a905a2052430380db0e2a02ac052864705e91c560a48831027a0b443748397132604d40da81bd0252148429385a5124a144430380db029a0cb44878d2d0cbe01447dd8789048e0934112831113b2215438a8f2b0db6230a42ac93105aa21641a1885490630b440a480db24311ec691186f195be2a4c10a8c4c8dab16942d681c28b4f230c236882685eb371416342d181b605340a482e721c109ce182824281b709cc06d82d10dd205241968607015a037405280ab1b8a03940e681011e2e169c2d782f5020229fc15c8e188b4f1ba42d287b10871114693c882684e7036c16886e908a216bc2c18ed912ae0534139856088a3052416886070dd2036c19684508ac3091c070823888a3255c2d28527087223e488084d485eb0bd417f824488930f5c8f08d6c85a30e5c0a48451089202940558dc5065a0b148f785a50b5a0b42224c149029a158406d8fdf08a202940558dc5065a47bc0808f1703e6169c22482448b4f040417f8beb23bd11262288561015605240528dc5065a47bc17a844888a3036c0a4856101c2)) (q (ReplayFast.packedGroup 6 0x30dc1498d28972739cc2484b5d82323e125aac00906a52bae7af81e495c300444aa4aad94be000c55a4a9d8aae199253fd24b24c528fe07e827c94173dcc1c849f781b60e724eec50323f11ec66d3909d0f6126b64d6884a8eff1dfc0e649bf921613524d4c50522792556007816b145902a651680a891bb1e6c21c4855945a3c1a425c6350c52158c4a491b8904b0184556459d8afe1672404c28918191f8e7908c348f8b03f413f47b19b4e326a3c4c3f909291d76248920f080d112631c894908911a9e4c68d488bdf17bc62b467ba17a00522f7cd73052633fa224c66522fd0a2e22482a50516340a224cc5d051e309a221c84b147d0c164618319104d0bfe344867d07b50b960de8788851b06540c481cc800301b4071800084b3448c22c42218cbe1152109c191030a07320b2cc4d16e5054600a80fd81fa46d202ac2bf13d1000622182e502a21ec402a83550a6e422c00084b50c7610941e58113916e01ae755880907c6112202ac11302a212ec036800100aa01ac42940f38cfa1f8a035c06d01be0cb4073811300d60b5c0a8800102ca1094079863f096a422c1098a7f0b820b0c2558954842722dc745821313b9059621782e702c9044e11082df02a212ec036908b00d61ec474c8ed105b6044a110c06b00da054416b800109761d740b29075085d05460a8806b05ae01b4000842b0442460c0b2c1651c150546000843300da054431f842b21160bfc31b80558d4e015412c867d20b9096674c850900aa3c2c4f7905c82a30004215815100d6000403682d711363fbc0b2c32d027a0a345114151a11601ac16b81511d32134413e889a82a30cbc000843314aa10ac03680e701be01ac16b87b1027a288c93587c51c161914704877e80ab3a642848f0b1d321a9c2648150800300042138055230601547f7816500aa422c6dc80010bc617742f2806b00da215407380df065e096473e8e99099e108c1fc899b11e20c1433288f311aa0c8c46e9017212620941048bdc82cb01548c1800110aa422c02a87b100d601b406f82d71c32108c44d8e2d04fa09e420384cd0c020cac070850b0bdd01563d8800100aa1794875800100aa178c03687b100d6215406f8165110e0fe433d48cf821e097233dc7b100d60b5c03686370b9e181c4d480e701be257c1968ea31e12133c4cd89bf0aba19ec53f82f7119d19ee163898904ba19ec43082d51872277610488dc937f3f2482e86ff85f6091a0b2c5dd0bca0cb473e81f51bba3ce489940558f6201ac16b80011f760cb41cd80550c821bfc1b640558f6201ac036800110aa0e6c06f82d71c320e443038fbb084645944d4800900aa23cc4df8f0902ca226c3c980e0937f01b4000860710aa1ec403589a900123eec1cd80df05ae38641c8805511e6039c4af842322ca3c4c191905d0bde133413f8da491e7057c47948e3821e391a42ac0010c8e18fc03582df05ae1d7615c889a8dff3b0c54f8b5d20864502306c7230721044e5158259045609e442a88dc8003183417383d10f6201b425a82db0a6e033c42a8d3b16aa2f1c61f8d2502e6277400086ff02261d74199460d80d60b5c03682e70862238c3d8839b137e3fbc7618a9f1d32014c3068fbf08fa423c20f49bf85ce1ec403582d700da0e6c21888e30dde3fbc54f8beb1d321a9c26484d10bd6410a471c0e701be0cb4705813d1446238c2e58955a4d6389412148f388fe47ca471ca0b0fe123765e38c3f052233ca46ac2d510a522361238b93049901ae7dd806a86ef15441bb406b80d6110e01789a880d701ac172c0311351054634085f080d7110c0a8806b0c7e0b92035c44300d6054403680e701be0cb431f908b05fe10ac0798395096a1ec44fb88dd11aa436c14e870f97320f4c5cf42ff865a04f4705926b14fe1f1417f88c91445110e03584430e1e22dc3c58e2d02924142387c2df08871c3c035815100da305c2218835896a401445b44438c8a181c19680e701be10ac09e926b116e1e2c802877f0886147c360848d240e1a7a387c1510e1e18dc03587b1178219f43538bc10cfa2b843f1d24b0fcd1c3e60b870f05bd1dfe22692748e1f1ec438784ed21d51c3e0a88607211601ac03680df0f621dfc7a58e190c92478c37587930856382c54e8f090af23c44387477f865a422c0a8806d01ce037c3d886450efe1e2c80288e30a2a20d454f8ea307211dfe03587b110c62234479428d8f8a49aa035c28d00da054421184270c7e1dfc2f285dd01be1ec41cd82e50a721c8c196899b072215541be926d0cc607d4035477f8bca178c06f87b10bdf0e6c3c9901d20b240ac1c8428d851a088460b43e19746339c14a8c96851b0a347bc8150851b2bac14683571736305466742e5a11636e40a48c8e82a30b947ba82e50f6214dc03680cf086612d43f185ef10aa33145d18ce107c205422f7c4f30bde170442a877e8fc714dc8028cf085cb26fc75c89bf0fc6422c6dc82e505b6323a3f1c9bf07a21ec429b806d019e0fe44aa885502a3220c0148cc5168a2e8c670833302a21f8a4aac9bf07de0fe401483d10f6214dc036895510aa33145a28c1d174633546708cdb09d60ccc077916a9a2b040407e923f04f5305e60b83b6937f1ec429b8d1492ab255452c89bf066919463288e009a2b2bac42acdc310a931f62a8837c846f08dc63e49338dc6) (q (ReplayFast.packedGroup 6 0xb9c17e83bb01ba039405580a505fe1e4c0568ed51fd209b40de840305c61ebc0f68f1702c23b1c56c8c87072a2f7c21943bb85ce0bfc76a809d107a090c56c8ed505c60bf448781b90a9e07b416083bb097a12d474083048777153c3779065086210cc4a9843900a60eea41ec24305fe3b5417e8a750a9e40bc6438e5123020e540608a4b11160c1441e8ed3125d20f656e845308c21c4a3c2cf1304563cda328c785107a3e9428b865085ff0bf417f82410372239a494c2a90c1d239e17382e30582079c04e910e85ff0b9c2b785771eba0274171832d0c160bfc28583b903de12ec6a547b5990e0e541dc42fd85fa191c17e89a50ace0bf427688e7211a269434286911f7d1e8610e898085fb350c3da8ab30f42350c17e87b511ce2a5c49482dd074a1e4c7b9820115e6002400882a9237a183a3dacd4305fa239c11e8ed1074a10943da4ae395de2bd41ab8ae291cb3e048c942fd92521f4447382fd1566350c7368af31fb2239217ec2e71b1e0e7c1c783a51a86132c7a9892911ce40e481d82bf058212f425d81cd08723fcc17e4f09839a0bf421c4d8f925215e41d28d43207240ec16084bb1319350e7d688e69253239c11e85770ade1a5c3428691063a0c841d2839f1d8624a4213806f1d2224ba494cff115661e8404e8fbe91cf239c5db821d11cf363c47387a11cd62aca473cd8f074a350c7848ab32052109c494863f15e6175c47350299e12350c48f901d9b362b62784cd8f1da2350c1d28d8f097a12ec7848ff3990e40e481d9099071e42d416087d124120732784c3a51a86363c25d8e512076426429c91ff08423c226a1c3a51b1e1b9c2b7857704da3fc456c8ab31b3619f492588071a86027474a4ff19ea640e43cd83da9b1f3eac1d28ff11fe640a480e823f141e0e7c6c78efea05308ac7d5501d9d8e2b646c7cd8f0a713fce19785770ade0e7c2c982e71d3607d416f4ff1874a3fcc7f8832f0fa20e7c7618593019608fc11581e71486283c7308e5705c61bac8bd4ff3874a3fc47f9839ea01708ac7638c8715b13fce761822b03ce3b1c56c8539084a0b8a7f8c32f0aee15bc373839f0b26032c0f58a431c863a5435091d908f2395a7ecc5d111cd231e76388c70c623132670d0dd19c13e462108f909f7f0f6c1714c39831630e21ddc431083e3efc1dd83f10cca00e47ec867a9f7b03747de494f8cfa1a244a74fef80a60e425becb7d15bd3eee0ea84b29e733ce45d04fb59bc2090a7d7c7eb080d3e2e25a806a9f133a344d94f738fa22f047afc4271cd92a5610a820915293ce654180d51635239e47388149e57222c2a782429e471f4c11c4aa183c209b453a8aa09d03068c74091de9e4307847e24f0980de110a660ccc119920f546614eff9d86014c54f4ef7a1b60f5c86f4ee78aee0e6c2c990fd0cae1e6c52c8a9e9bfb29d46fe8a709adf07ac12a8e9a95cf2b9c6b74ed59eba0b9a768c2dd20713b266098cc5041e2ac25aec11b16b93aae13684d11fe6254a751c26d04a607a411681509d43029c74cc0af00293a4615c899097bf03740728bdf23dd1ebe3e887930f5e2f026aed0871aba1eca1dcc2e7077210ca6aec0f701ea47ba1dcc56f0aee0b8c2188dad0c1607bc6a18c3507721732573cd5d06b62b9a745c2c105c539a67618e4b817e12b21cbca2d057e0e5a6b6cec3190d231e4638ec71ada01aa715c3df179517366a18e430b99389e32286ee9c4312248d04e1f84020b740fe4e1b837e06dc0ce4e0985ba25026fec1190236487a550c793128121b660d8ce1041e2ada19ac08706690c0e1ae8aa085770aec15e8303038607323d7c7af1f5d206640c831910d907ee73581f903f6011c1c84de795b209b46e44d7d9afa10e26f2c0c5236137264c68f530871370e4138313114536e635c91509b6706946db8db3023607dc4f4459d917e22042ce88bc9b4f1adc8904da3a496350a6cdcaf3054a2a5a6c7c42505cd360e005900a9afb492c2ca4d618d06171c8af4d538a02142a6a5c5771c861a82622cc4519ee0a4c6a54d479f2e36f42e48fb488bb22f422e88ba8607073418187c498ab26e427484df1aed2bb65768d6118a92c8e0088b2295bb2b746a3835d1aa5315e8728c569ad72064237886c98ab315462e4c579ad60f546bb4aed98ea441c62b4ae59b3235bc1ec8d8e90df3c8c57283d515d9206e40d886e9ae73b248e74d6d8c62041418483070b8e3e2a6b0c3df07a631c26abc5df0cfa141c6a146cb8d7e1b1c36591d89a9f153488f4d159a2a09f2593cc4b16f205cc5934301811a0c0411c45558aaa39026a6c28d0929085e105821718e52bce5798d831ac20d6c6bb44598cbe1162431c86722b6218a69cc6e519fd326e64d8ac701aa2d325d5cd3905420a245d54d3997b20a1c67d437f871e0dfa695ce430d3d349e3728d4493ff02144ff4d2581f2249a5d4c425069d2b2e5d48d2b1595347e8628e208ecf104c3b34d1b8dd2345e06d8cffa0b616ba679c42b14f6107a678c34708552a761808a9c99b7449c2454cd58aa238f212dc0db04b5313621191d31f212efe5a2835d14bd234603e88d094fb2a145df8a7d17912ea66928d1f159115f6012857c851f0a3c1538ba8987304640c08979002930d62ef85e709a9309e4a680b0982b2b5c5f5c2a914ed2f762e183c690b3162442c4bc799da) (ReplayFast.packedGroup 6 0x2e8e35e8f7c94e72e8c1ae8a72953725fc55945ef98e617bc1ae8a9a9b3712dc3774a3f947e39fc2ce4d6f81b635ba6c7cfdd2141343e26f84db09b231ea639cc731b320a4c6874d6fa17203a2140c1cd01fa0a02402c1d7100935b611982449ad7065c3d94235846a08cc5a68322998b11fc0d24bd9860a2f6445e4a95952a4112622cecb1826137c662428b851631126b0cdad15bd213645b9285117916762ce884c992b2e8464a829519c9355e245851f12fa1044921437986f2114a6a1c3df07a6337a68ecc231dad28a651487fe99db0f5c6904a29945222fa5c9cb9306452b06694829319d92a6e54d8b0105262b02682c5751a09346673b832288db11b440a4d058d2e1ed24b1c80721f2258a457d24b04011936327864d115d33f67208fb4810b08e48ef80851fa1117e22f8810877b046431e417d89220ef40be4cd983de41b262cc8f51a39315e66c83d919c92c0e1298b02912f43e444b4ae594f22f541078b7895430cac3188307037e102a4b4cc5715c9085e2b78e9a841b085c57f820d15351f8e55087e305360a5c63a48e191c225a262ac5df0cfa1a246d14a458ade1a3c52244038382100a628cfb107310a0604482808ffb1b9c3fe4c2b8a963582180c55906012f7e0568c2a97b3429c8394af180ca2bc201dc32b007500161ea80048bd313bc2f444038366100a041c08323652efe04491aa97571b8c91e445d88ba22da5d4c3990ebe36925cdc3991b7a3692587caf502ee05d45874b779ec2068a5a6c11b0232005257acbbd1a3205cc5a64aef9b5e34a252ece7d1bb918f6136863c8fc7312c14f8d5487330e6452e87e318a22de23f1c29b05322e221ccc7e30732310c1538b768d971adc3654add9ad61012298c53108592a866d88d1894db47741864a5d853a0a5c14f8bd890df21bc7334839975620e252dc1eb1a95296607e8278901f10dc4074a33a14a209a4dcc4f51c5e38824d2c15b011d254e52e8a5b055229b22a3c5470645239e03b84f511cd222e21383368f6b01dc3da888a925f0954783492985ba095485b47b589ea1ed419b41fb9b7e2a7c0fd48e78af2153c54c8242919738940cf488b91160b9a463ca7317460d6c5cd488b80ee13d413682e3058207bc44585790f0a2632445c2e305820ae4445807709ea17361f685cc91173c1403b43dd99b22e841ee8ce484ef09dc191485d83d23e1240ecf850401206e49680768fdb36e482c47c3a21e1e4a3dac42707491ebe21c878589761bba3bfc3e907211cde1f18e2a8e2700347b8466998aa26e462e84db18b1194620a84130efd17f62fe812f1be11676195827887770c8c1958f08877340dc121419d8fda06721b7c21b00010bfe10d82d680ef01dc000821b00ed0bf63448d5682cf10642184097999e439c55d4077812e01dc17e8ab302ce191413682ff03c20e542128ba9069a25140078011017a25e43c991cd0cae2fcc0b542ff80ee059c55982ff047e35b41b742ff80ee2acc17f823d1ada059c1b7ced11cd50c265df8b3c85ff0bf403b922f05fe0e6c0608a4b06090bfe17e81b900ee059c3198ab30aee0e6c1c6850f0ac5059e03b8ab305fa059c12bc395190d059e03b8ab305fa157416484310832059c12080ad245e0e6c1a48f1707721944114c32b0cd1059e03b82fd02ce08f45598d6d0aba321c0608a4b215216720b3c07702ce0bf491784331bfa0c120b3c2fd00ee1ed4559407780ee025e27687a080ef01dc17e8097048206e453a81670452078479080e90f2602f470481fc8453059c04b807705fa08a412b823d048239a4515425785ba090453a890f037208f473487930fa20e6c10080c1001e004448a827d06460c3c739912b0d8246fa114c23d1ada3b44515416785fa025c120823d00ee1b8c34b8685063a0c847348a2b05ba492c748820111fe24ba08fc3db05bd025e03b82fd012e08fc05680ab01ca03740b387930fa208a41ca82ff084a0d3454b8a2b072a0d343758ef906de1b1c360842704ae047c4948af285ff1bac3e882dd190e09b456c8d5d147e1ebc76383070612058436084b5118d059e17e8097047e01dc114816714563be431f87c282cf08a403b86e302ce07ac31f84b51a9508a604b823f07363b0c515816780ee3b440b3409785fa0bfc04b81e1072a3cac0748793215e407204bc2ff00ee08a4515822904860bf453a90c10f0a3b1c56c863f205e14e4211841100de4034229885d15ba01ac465809685ff01dc11482430a9e0bf453a81b90aee1b8c87c82ff03c23c8407480bb047219645198de70c7e366a17fc07705fa06e4515822d1dcd08a617e82dd04520bfc7908aa085ff08a412182fd05fe3b4456c8ed105ba29d40dc87930fa20e6c7048201018207740088ec704fa0c2c360895685ff0b742a782fd14ea06e4860900b0f0a0954763857915b244241c385392302398421191768453090c2a782fd037215dc3718d6f1fe2059e31f901c812f207440d407785ce0eec11e816704820bf417f820305c636b40f3809d0ed22a8c03b8a97142606e406787af15e631540f2872b0e621cdc380809702da0c8c1748e7304520a4c389913f15c634141ac8cfc8e2705b4256839114b2002c009811d125d059e1dd823d05fa090453a831105fe0b246d68c8722860e540608a4b064639cc389816720e520f66b690388777)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x339a051c2350352028c14080a901b601dc13b82430a9e17342bc40a981ba03946ae818108e602a2140c1a901461ebc11a82dd047a39a4140413387fe01ba051c66903ba028c7e2823505ba35bc1ca84250265028e33481dd035200cc06e8403014611cc51680148cd306a46ae824d0352357411a81a911fe01bc47b82dd048e2d9c8b0892922110bee35b9152846b08740d480db10361f0c12687c30352036c11a806f1b0627941908bf321820c6c17d86ef048e45644f6887e85f706a411a806f0f860c6c8608bf313ca360c123915913da12ec43f42358f86243c53a81a9046a24545f980bb169908d63e182470cd20c4453a81a90592036c47b8235063a0b8c4f681e70582292c8b0869308ae2ec211ac1a90f86091c6ed84f9035223fc1718dad046a0c8c16081ef05f6484c26a466983521f0c53a890f03c2073405e8f21072a0f4410180db048e45645c78c871bc2376c43f86e71b3619a243fc439058238e2334c669019e2a9454b8af30ed2284c0f28ebb0e621cbc57387010f7e19b41d58d631aca24223e1c1a9006603740728d5d08060734051920c8f5f065c6ae47858b3a110a0d4c21d03511d2e358890c8ce7340445f4301899213344c2427789ea01da026c04d027d06a613b81a901b601dc18085cd05c636b40f38a99220a29d40058f888b9b13d45458ee5220a31cc419800b03d621fa180c0db11cd09de0d4823d048229d406d80771cd20a040f784f50572395416082771ade3c140ee85cd06450a0606d8077050200248824281a16e080428687c284ef06a413b81e101b601dc54c91051e0a3f14121800b0a9e08e445286590ff909de0d4839503c2036c120807714ea3f147829185084e036c03b84f5047a0b8c6d681ef0582395419186910d0a15bc6be42339c2a10844d741a9835208cc14086eb05ba02ac0568395190e039406e84b5084e18cc19c84f9060207a40f58a431e2e476c13b80fd088509de11d82768603036c4e488c4850306a41ca8c870e9506a611980a5015606a407280dd0ce60b743198645050214e46bc842301fa0ce46f34281848a02ac07282811d46110a140c24501ca03741808eef0502110a180c0dd01b610e44ab83011f7919ce3c281a9862208cc07280dd059202b405580a5047606a441e8d79216a16e45d841a9846608ec06d839b1d8602b418880e501220b2433982dd03520c8c3d789071e523b941f684c91fba3824417814f1999241e05683230622039406e89071e2e28b40b48bb0920f03f46f341a98c8a18cc16e823b01b60e6c76180a5015602b407280dd063a26444838011145a07c44aa8cf71802035c0d44c01a3b611f43918be90855241e06d8201216e38e42678d751f7919ce17181ed0ce51ebe0568323047612445c98169146a47ba119c23304991e166d6844284cb16641324233846636b4123878501c20c8c7b589130dc624a447c423384661ebc21382330f5e1e144838b67848e02fc11583230dc6035c21184db0959241e53a82c91da22d9c46247af848e036c17181e70582241c3d782330f0a0b2453a8b6786220fdc1f68d8f1761292e4b08053063a248a3d7c2e30582079c12380db0f5e241e0f0839501d22e3c8ac91e48f5f0b8c0f382330f0a091c53a87af013a2b7a3d7c4f905c60b040f781ed120e40bc1a984110f5e101a483c0db073641c483280528f5f1a4c82642338f0a091c11987af1802292c790822b0646006c06d80cf1ac21b8c19891390df6385429c83810c0a10e434991810cae20fc4838b671bf6361a6b0c39b1dfe195c87e4c019b8224a2525c7af1da20b743c2823314ea292c0f08a2d1bf9292e12391d501b62584838839a8f5f1e141198247121e036c17181e705821ebc5c785531ea60e5444747af85c60b040f387851ac2091c06d8a4b063a0bec3d74a4b848e29d419189610d263bc452581e10dce03a48ac8438949720fc3948b8316362a0c5f8892b18011e16123890f14ea036c0ee8a4b23e60c848608bdf017645641f48e41099e250470482c11b3610e2119c4f9048e08cc16e878503d608bc11582551d360c8a3c2d0390e52183a119c24701b60b8c0f382330aa602747a98ab284670b8c16081ef03ce13e41238a750592398427c831d04660bec3c24e6186220c8c4b08e430d26115c21c86e71761396e25a90049ca710545ed4a9d91f22a7421c4a7394e62e623c2c0db21fa0b8c3c283da976322f43b68bb11ca3043c4134cbd83ba35ba5d8c0db104e2ec445f49fb8a6e27842768cbd13f643e42854e4197be3c3266dcca719b51a7e35c86c10d3d38ae1798a589aef13947768f5a95db1964373869e952b39f48bf45078a0e0d4a470c86f04162bb23f3d27d110d113e54a8ec8838718dc315898d0fce23842c7867d1335022e045844f0385291634a8a4499f319647ea4cf78c8a18cc1c890fd011635da263c0890386155c2634abf99ee2afc1ac8cf89bfb396c19b4ccd917a33344134df18a2e188a6f3c443047620f44624bb39766382a6dec8a7044532ce06d85368a2732cc65a8cad0a2632c26d8c68b0cfe070a583cb071ca535e60278014987b348c8bc8bc4841b083461e444f889e0df20ddc4c9037535de2278c7c9aeb195c1be4c739c8620ca51fc6cb083d272607e8a3e89b714e477f44d9939213646bb84e11ae9136626c84db1af1) (ReplayFast.packedGroup 6 0x81c0f2872f0a6e1d042cb82628d470d741ad8d0322723422309c607126518360758cf48bbf191c75f44dd8a72382c41e42f99776137417c8357205a3422261ca991695100e47f803f0012100c0c586d2894f3d6c49a872d098625d21bfc19106fe084a227d1d90a0d0c0e4fe844f060631e20b2cb8517fa0592243c0ed1a720e921dac3b5015a03cc076848707490ed607983b487fb01e450d8f511e890a3e14788a917910b9673587f0832746bc17240f387fa064c3fd83fd01da15d40c98187010601dc2b7857720c600bc71080f308650ff6076857507fa064c0c3808300ee0c840568f63225e29c4522887c87fb00040c9c57501da064c1d240f38dc603cc4fc419381da07740568d6e830f064c25383b509ee0ff40c344ab9cfa341a253c321049a0c848698f2889131a7c90243f593922fca1ceceb31c01020e076808303ba02b44e48d6e8327064c782433d8d6e3642041c08301da0e920ccc68b0cfe25244df4193953226e20c3c0af0679020e06d80ed073a15d4190824d0332020c24485870dca0c841368187094e3a920c3c199010609b40c98187014e161c2ba83210cb219548a283f5039a0e448d789dc87eb032c4ad40838b0e15d437286a906421a9435191a109de390c04185031eee0e420ccc3f5033215d41da43f586421b942ba83f4890f0c8424386cf0b1226142c284ab049a064c0c3926289570c8434f85830b0a201c4c284890b0e162406d8245049a452c11c8193030e329c2e09007044623142558936890f1b9419084870b5e3514862826d091225a47524487864203b490284870912177c75b90c70a423f5431489f68bbf149c2194487a40a1b9419086a50d4613bc8638eb68667431c86841a39d6e16ba076c333034603b425e86e7090e0c8451381a11eaa1206263824486670ccc0d186e7090e0c8476c83f58d4a35144f8437d89ca2baa1bdc4210c250d2e46581a4869313c475b433381da121c19991a0866b0cdc19c84c916a9097e3ff88811182097c45f43338666068c07684bd0dce121c19a86a90642289c05781a10d46020c0df8f610caa0e441a58349100e30d421743358346121c19086a486670e7c0768487230d0bf617181ed05cd07ee34e8bb10caa194c52641c3884e429a0ddc9cd0665068e190848701da068c7568575073d068e0d1848101da12f4373848707260c840d28c3b034206fc0e081590aee02bc7b081bb03860bf42ef860c8387473c0e1804f07221b1c86141bb8aee1fb40dd41a381da12f4243854d1b6a0c840d040ed81da0fd42a681fb097a068c19a837b0016250a0d1c0ed07ea15346da84bd0dce121c1be84d10642068c6a59129206d1e6e13691d886fb03b41c5826d01da0fd42a68db503f612f40e68e53140a360c1be43f581da0fd437386a900a50fd607686e7090e0fd4502832117463d5466a824887eb07ec37384870d520fd474f86530d39092e6608d4318ad08de6548b39046e32720fdc0ed090e10041f88a0503f60c8425e84870d4a353c0d141fba06e065c35241bb9a960d2c1c840ed837615dc2b781fb01da1b9c1de863d04da004407d80f5049506ee0fd80a7030200cc0768d01064212f43738487144e2e8c35286a31eaa10040dd92571292196449c82f50f3628b449e479b8642121c352840103f602b418fc71313e907ee190824d064215dc2b78481090e12f40d1815916de07046db80ed0dce07ec004811b049710bc365841f12fe23720fdcddb0642121c25e81a302b2056c0e08d010dce048c5bb8d7908021ff40218d4b1cbe36cc6b040ed890e1b9c1908d5b0d46195466685e118022e8c5138563097a109c18f863b1ba2360c4f28d010f3607ec7f581eb03de08e412580ad209e2b2c0768ab29ac3293c56541fb92ba0934056803303020bd40fd91f71db20e7a6adcccd0bb61b9c33e8da2999b12f42138487063e0c8468086e71b721a843628ccc9a030c842438d010c7e1a946ed88e69a030c8425e86e7090e34040d180331bb6239c5d186a50d4610047b68659024611cc122825312753406190818102b22924473824c99ef06e40514ce783de0b8a666cd251b4931ce136898c980318ac6d34bb19e961a725b7c6e7090e0fc41fa8d72944b008c8188a2496cf080c000842c941707145054b2384da028a520c1691ce628d40e646bd8d7a1b1435042bb857634522d0c4cd09922c8c520456b8dca13bc33e856b0b423a544df4b459c5a3f747cf4b2182aa3ba24fbc26d16dd0e6e4fb839a81b31b6c8e581ad01b1051e09782cd028d167e0988fa884bf02d42bf825f0b3d2be680c877d8efa3f0243dc1311e491c1605b8e170f1e1c1243bc31b1e1921d643a86e110f521d643a86dd10ed2b9e06e840323dd2a961f8806e94d340cc03b49cd934e273252fc1d91179292e10b90971a9128de2158a2f8c0a380a509c247219a452a4f6cc9d1d76303a4e4c21f000126be64e8c0f194a32ac1ef8eba9323332475d8c20930b1ae492949698b4a129e253925692af036c82d49558a0644da48ac3d3145d241e21c82bd132d145625a89f70a2917a631d85e8809b106402648e78aea01da462c03f0199206e36b88c28f872a7c1c881bf036e071451b91f08cd32be40018a688b9b2c8452f820f16890a064378d5b12d108d66df81fb0ece107a0d4c539072102a66648abb06ba)) (q (ReplayFast.packedGroup 6 0x2fb2108c369171200645f18371180e138c1338c0304221c9c23384eb17ed1c9e101806c89d7099c5c489c9180a00645f18ebb06ae01ac5f68411070e1cea108c371180e2e2400c8be30056272460284e3019e00041018ba703ca3aec7ab85990421099e4e48c0506e2301c02484b5074a0004101826686e300645f1804913162e2401584eb06e2079439587870e8230141ae835715122fb44bd9143190e14e48c08bf70702105c75d807b07a23e2c0358b91074a1c9c285823d213d1d064e48a8909da012400c8be313160d645f685030a5e4264525437197122e9c103820913e1008e1c38a528033008c00c84f11dc60cdc4e48049131614141fb8c03074a0e6c53a890f20960dc43b688bc86e338ec1b844df951224ac5d34023803213c419b8049084e438a00cc0191512008c1b4cb1f01c61fea011c019151202446029033180e1eec0118bf704ce00645448031048e02343898ec484cf2e247ad872f0e82033c5d3859904cd008e00c8a89171240cc60387bb1eb61cbc3df87310e021cac3c38023180a137c1b447bb8032279c544446780f23d6c6298541144a119c6bb446f89be1dd43c387330f7a151428d8e1080332e9c00c8b1f180a2a64603859913462e2200ccc05003203544aa8bf700f2026c38087310c2e2e22108c72f08de316a024c7bb15122e9c0248b1f01aa084460385971712081c3e090aa80932e240248be313c62fdc77187bb12aa2a224f1c7bb15122e9c10382111ad200740f2872f0f7e301c2cb8e1092ab30141ad913917d901263dd8a89174e081c1088d69003a079439787bf180e036c2cb898b1c222fdc1ae8359180a2fb42818955205e38cc0248ec104260912108cba713c6080c3dd8a89042a08446028bc90bbf14142ef49e38b5230143dd8a8913c62c7c1ae8a9917c5278e5c487bb151216a46028597174e03543ac87c18e5e1d0413347bb80861eec5f689f50062036c03447bb939230145c484df174e1eec4fb8b1f17c6008c3ac872b0e621cbc3c387010f7e40cc4f18c068f772e9c16b89eb171227246028bad13ee2f8c54c8c071fd626fc89c839b17ee0e0480a87bd0f821e1c39987bb0a8927de06d89f713d627f45c489c90b2e281460385ab1d760f4410d8539190e317c513c393086528165c489350a8615045c88a01a05e2fda4fec2d7174d27ae4e48c0513d62e224fbd04f163d27d65f189c906ae30124d1c35b13460d745f6854117c644e45fb49f19512272460249eb84122e9a4f3c2030001278e89c836917ed27761428072937f1bb486549bd89da42342978d530f2526e682789df007e01047a449ab84da3b04023804b1e91263e87c8430930b178c62646098c122fa24bac1bf036e067a4b4cb4d0865256e13691d292a314b421943b980a60ee24a7d06d1c1518de279804f0a1e0d4c20b8351207618dc4c684d50b7a17047798593140124f620080a100de03b44f549378b7e394a46ec1c5058e308a465cdc7147d231649f839087b30f645778d3e87b3231469a83d91a4523166d783d51a4122a67728ab290fb14e455948678c7617b2432c4691d751ff6136926a8fe30ffc7ba46c9804a1b222b5c4f30ad6253a3f6cc8b09de16fc75a429599222e6414a8cc88f432194433473f82ba351c183472d964a29841038b388da7028c17346cf95ae1ace1498abc8d47028c11142bb91f20aea33dd123079905464c7808d02a1187e07e86190cf61f1230cc0fd058637e400a460d9d62045a29fc5571c66158c32f8a9d243514f67b487c889872a2c03b44a7884a22e21b6c50516cd0be651587b0850719e4618426589de26aa0a0c3f11d1d01ce0a08d11193209942cc8d1300e60a0c5a580d5158a40cc68180430b2e033c1d283571a12143c1a9842520910a0e64c81411a2209942cc8d130b2e090454c8cfb00ee0a0a132c1411a2230cc64c820904ca340c6d083571a12143c398876100e6033c1b6892105f10db60a08d1104ca340c1ae8ac484cb09946898073193240cc56280d50985099613281411a220db4684835b158a00c4021911700e50db613291391a16129c1b68ac4894f09940278073019e26d2132cc3319320504688820909be340c6d0872f0f7e38441ab8d0b22863422039c1411a2232643518d130c1a2b140218c3313ce278c000821b19ea01cc4e98b4a80e7166410484df00461d647a784a7126a1cc4397861f0c3214f429f87010e821acc04d82650e7e01cc12846a38c1a2b1435190331a051a8e3068ac50282344464c8c33008608246d0873106ae1c043b08d090a1e450c17c89510d9d18360a08d111866185c398870106ba1a8c6818d0b06da344c54c83ab16950db661981411a22326430b872f0f7e40520a0c36d1a0613c44e48ac51b9a2eec0a0860c86db32641b68b4b13922b1406a8c33040e368439887010d9e0d64684804f12a91b3e5a58c330756342a1b6c6d306da1b3c684872d043a39ac7b78e8304763772396c6cf1a12013c282835306da382c11d883c86db0db422146cf86b21b3a369c9c915890db61b68d130b5213b43d08da486db0db4367cee31a050db661984e50a0a326401586cf06da2b1410381e50e5e1efc369821d1bae3c1c2cb80db0022384431e917d1a151b4e1ac8d09009e40e470583528d9f43243678ac5137a3692367d18f049e30cc01584e51932) (ReplayFast.packedGroup 6 0x181c0f682c704e207024c5cf6703ce02ac0008a74861b08ac6ee81e90d821b144cf830c8a7b0c74576430784560c1c0df853c92af09b401a8c268d8b08ac12146bd923e1ed228fccc309c6338a22cc9570749028625a83f9085614541c6820b096a0fe42088419082e0d1c28f900117ca18ec050904b13360e9433f848b08b213cc86840a187f2028480086c5076a25f228fcdb10a3d1226323898b09121af424183a501c611824c5c48905ba1af4241826d13151af616e86bd084e086c4c5c1030749028e2bb80770f6a3fdc05144898aea12224accbcb17a62f441e98eba92ab02b426191f291c716b42d28a16813f150403c8e5d1ea2027a10acbff042a2a0a3d5c7ab1f751e26370815311c51df63be904680d338f47ba83ed0062038c88d8db5136e43440348fb7074918e631c86ee8d171a2c24a848d08662954371869323511a2e1fc87890d1619fc52a84388807100c7ce446789ca119a201c26d080524ae2718e1092531194590432b865648023e7c5a91a4d15ae13687ce88d31b9c2b5432f88d20cba46fc6c71415236616e8000900b0cc44e640c5818a43ca0ecc1d9100923360238b0284ef15cc13b40bd81b602f2428ca5519e50cb6704822280ab0cb402a484b9252088a1cbc32d072d20ce277884a8fdf062c5534531840614c23f1c03318711d9e3b391a48f833b4411147bba0723aaa3a0c26d1ab9182626886088e4f13bc4d646d98b7a1b1435a86bf150e26342798fe28947128c7ae46cb900e43ba350c5e321dd15ae32b907689d702b4190846089873d8c53a446181b6093405e8242878715d41e141998a5215d4195831d229235146b681988787020c3728d16865f076479f42f98066065c61341a787aa2a02081c0a305bd02f608181a7017a078417c823d047e3f1453487d100020c5e0f38b9a85f302f437381e10206069c11e823f1f8a12d452d8000817b040c12a8317047e29d405e82f90aee02fc197854f095a04ec770850b07860f6e5b38852878715dc03b833705ce0fb4211812109b502f62a788a500ee0c5c11f8a75020608ac11e80bd034e0f0c0fa81e711be2d9c6d283991da601bc49c87e31c76118442d43c3820608ac11e81a718a10c5e08181a700020dbc0f3823d0456314217cc103065e069c2a780a309d6088a081c1030a9e3524081854f062e2294000823d05f202f45b388191cd62b6218bc2f9047a02f40d3854f062e0be411e80bd034e0cac1e180df01ce280c1cc43c38206153c6a4822285f3040c2a781c784ee15e2081c23f034e153c0818577047a071c17c8cf700ee0cec00582390cb220cc17342f9838e040c0d3823d0aee02f42a782f90cb20c5a19fc52504450be641982f921c6088a0e3c23d020602f40d3854f13920004819887900ca018c03b8da71266071c18bc23911ee0e620e3cda70cb208c41858a350d4200547b286e720721fba0e0cdab09aa07bc13e41b9961e2bd45a981711789040e081832d0d1e1a0c34d823f017a069c2a785770c1606e425a84c3062d06e6081854f0aee1a3c34183db034e272480f800100ee080c5228b8f013a0e548b183d1214e27b2081c23f020607040e387fd0371040e34d81a702060fec1fb807707310c5e4878dc91cf104ee365898e820715dc2a781030d9643e42174103896a3c1403b850b017a153c246842b086629144fd8a4d0786302478d8316817b03cc11e80bd017e0cbc0ee823f17e608b400085f308e6040a05ec1dd0a9e264c09d80bd0af21e4c6a4827717e6088c428832b24c504ee2a78993047e08f48b940bd847e07742a780bd047a12d474040bd82760cfc4e4823f03ba069c2a78433085602f42b586d9002602ec046823d00ee3a047a58e190fa20e6c6ab83908db304ec7b08001047e07742a7823d0be608e44ac80f9224904ee2a7800b005e2f7c11c40bd83ba003c05e813b1e4515ae11e823f03ba153c2458e80834f153c2798579034e2724279854f0d1215ac26a8c35100e3c2c5c78395086515ae344867d2495069e0d3854f0db219f4344823f0372242c403856a8db323340d3c23d09e6153c11f81b90db2236433e868901e60cdc0d3806f087249941c68e4b1ea51b66279854f18aa15e2261c5770a9e130c81989c900ee27e2261c577047e153c26186c10cae196472183b90472002c05d9105095a01dc838850313f1130e11f81b90a9e15dc87c86e3087220cc261908301463b4c1cc44c38aee130c52245558a9e16a4275c4ed1dc1137e8ca8076894718fc3da43718a9216521b4c0bf14850d9e47b8d0c84cf22fc36c88c28423093490a824684170e1c28a404997120844544801917c601244c58369163e0d74602835917da140c1058bf7070e295c2aa8a1f0945082e1b88c0704222a2400c8be304ce0da458f835d180a082c1ac8bed0a0638cc6d0872f0f7e3aec1e880dd003e262c50d866706ce12d47a4849486cf0dc4603801917c60d9c601436984ce033c1088a89041600645f18371180e138c7a7835917222fb41b48a0084170124105820f1792375c602426784ce2fdc00c8be304222a2400f8371180e01241ae8359180a2fb4281826f18060d9c101820b0a6e14cc6ec8bc886cf150427181e51d761cac39787870f7e286c035846308220d9c1c0834c86d30dc4603821109bd099e1088a8900322f8c02483591376))) (q (q (ReplayFast.packedGroup 6 0x81446140c180ae036c06088bd0ffe096c1e188c30db622040868e231126016413680db0ffe076c8e8852d0dd204c47cd8f2d116a0b242c386491fd625240f78f18821b0f0c8e8852d0dd222dc42681150bae0cbc3d387110f1a051c1f38893074e0b74324842b1446321c31b85871fd5030602b80db0ffe22041c98427116a01d645b835f094d015e44088bf02be22f43708057116a01d445b8dff0f4e1e8c388878d0eee051c1c18f1d11260d8c1a080c11186213418a888511460e9c5118f1b113103060af88bd00ea22dc45f86e100ae37fc3d38711028e224c12d82dd116a22043d187771e3a0d0452f83b5104e1834451831d0cb2478c7cd88b917662e3c318407580ae22d40af88bf117a1b8452f888108463e6c45c4059884622e202bc8bf02be22f43708a2914be22042bf80cf04b6030408b8dff0f4a391416b85110a4a14ac1fa87c7104e1574087834311860c142d38a0702fe05ec086805700b201d437a43438dc6178c69580d7062216c445d42d78dc237fc3d387110182297c16b80510686230c27588270846043c83088b8868709b402886e1140e209c0568f6308c249ac188831b02523f1c76e82a102122624479845b0c9a3e5216bcbf3104e34cc44981b185ba088a08bc8b71452030445f815f117a1b8412d8dff0f4e1e943888e45028e224c16e860705ae06c429583f513923abc413811711460d0c052890f217a0dd44c6434383da09c478b8039002909c6006827105e90b5e16e806f1b0607745f9895f0be506c612d815f117a22dc51488bf0dc237fc3d38711028e224c16e87a30ea2045452f822304da181c16e80c100a2038c073814512be04a42f9891d058e1f5c63084c304d222ec6e18e371145057e51483951452220421288b501720ca445c81311f820d0c3c7877b0ef21e043ef87910f32323420686ab0d5a0e9c0d888c3084e0e9c0f088b70b020ea441388bb015a11ec0af83791b06067a0d8c131116a127c2758427104e22dc0e88929036222ec25a814f1d9e0de212dc25b145508267498674840b116487a40699a620814633402392c21dfa00ec1eb23b900160028bd500462f2c771800517aa008c5e58b11003a406c53c401d96f200945eb801d21562e5a00ecb79003a081c5cb401d80462f2c0028bd509e200745458bd2803b008c5e5800517aa1cbc3df87310f3e00945eb8b7900f6119c5e78eaf07a200742cb83a5095201a4024866d0fc211c489d8b8c80d3008c8ca8bca803b1cbc3df802517ae008c5e59199232a0122002cb79004a2f5c288800515ca0b5c5e9801d1622119c1048bce803b0b5c5e98b79000a29e400e851115ca00945eb84e500462f2c2a2872f0f7e3f9c024866d1bc601a45e742d7804a2f5c16b8511000a2b945bc802517ae08245e7854106ca24d458843658046374c5e54209800a29e40118bcb00d344e41ad8bcc800b0094126826d004a2f5c0118bcb1fee13dc0248209179a13f40188c2917a63dd41f68bd1000a2f3c265851100d10b5e2cc8b968413008c5e5807b1e85008e5bc8b9706ca2f5416b8a79004a2f5c2cc820906ae36845e6872f0a1e008c3df892b179d0d9616b89c914f10bfe2958dba85af2de416b835d17a90b5e0128b97048a081c4c7826d1b421cbc3df807b004a2f5c8178ebb179e0f444958a1b0b2e199c13785e917a60f7c024407b972e009403d905d14f101ee1368461004a091403d8bcb16f200ac5eb82071b421cc439787610f7e0b5c5ea8359179a140c8178bcf1ce2286c1e886670bd238cc02491ef0e6e357c5e942d780f60d745e5407b80f62f542788ee508c101ee0128bd716f2417453c835b0c2e2f3439791390f7e2f3c80a8b96804b0b5c0128bd509da16a4875402584da0b5c8198bcb00f6116c2ae851106ae2f3425a820b014201144bd8bcf0092009406d85ab0aea15b42b9844f0c960bfc5de88970c3a240c484836510250bfe16b903317960d5c5e682ff172d0b5e53c82d717aa01ec1ae8a8f17950b5e136807b0b5226f416b8bcb06b22f3428a862f0c820e3428586a685af16a477182d7095901ee03d8a9909460eac5ea85a9095b11841d243ab80f640cc2568a9916222e5c53c80d522722f3c5bc83ab20121d62256cbcd20660d6c53c44a380f60b5e54c84f5206629e45cb8b79040e2c4406a846104861fdc16b8fe114521554251822285af29e42d4839317aa0d6c256407b972e2f2c03d854d0b520e4c5ea835d06ae29e45e682d70e76080c208895916f1153603d8bcb0b522f542a683571799153603d85a917aa2f2c2a6835d14f1153603d8bcb172e0b5c101857517a62de44618865117912b66438bcc80f72f2c5cb84ad179e1534012807b073e31dc5148a9f03ce07ac815821b084a36ec5de407b817a038c121402587360e941c080cf017a038c5c68b1100f600943ca454d895a2f3c5e58a790a9a0e6c1d28381017a2e3403d87750e660d745ea84ed1302080c6d08b788a9b29e45e5854d072a0d741ac8bd5179a140c8968425136115365cb839f14523b0c2a7835d17aa15542b344ad9796267c53c89ad095a268c1cf44ad8a9a0e548a7891b095926b61cd89a3870e263a4cfcbcb13460e6c1c389c9133d268e2a689a3072a33f24d1cb9718ee28a410181eb04362de41cc911912b1267e5e6835717a9263e1ac8bcc931b) (ReplayFast.packedGroup 6 0x415403481f50076197478c824505ce47aa034c0570b12228c11586ed00b218543d681271a3a09a44d484fb0fba3b648a382e10a3a35040348c3f190613a42da412780ae016430a87ad0b123d0440d851d024e224a01dc1f5133a0b1401d412b8cc639cc71882c51f1902e630a82da80b3214c09587ff017223040958c770a42149c37480570b12144402f8059124a07cc32f8133116a3a1c05b864702ae22e40afc4231765055e775876502621e3a099c26d0a4e14843748589124a197c3038ec31dfe191c29f405980ae04ac63b80b91182148468e822b0a4e08bc5af865f117644348a0864b190a171c112805f026601640ab88bd000205243238acd159e12d421b8ad082af228c0ab81db03a61e8c3a88edb05e104ce02c88c2825704ac25a8132825709b409580b91392015c05f80db17e6230409981e1084a3b8c1aa863b084e2f6c45b923b00d504ce05c89c900ae02fc5f988270256024402c88c302fe22f2095c26d00b2036c46180b91392015c05f8bf3104e3c8445e812b1e261b1c35c86a71acd04ae25888a2821b169c45e4059918202e402b810d01b627240418853117e209c0e882d5021e057c6e188a30256116c0998f21117a1b8430688ab00b222da099c153017e1b8c04881790e321d440998ddd0b2205ea099c225017a08ec8c682f0825709b405c810d01b6020c4138057118227240af88a302a6370c45f812b1f4e39143d281330a0a05ec77c89d9017a08ec352417b8d8216343658807048236e20afcf1304560c7432c85910b1a1be43e480c3100e29d44c580ab05be2ea2095c10d0172036c0418827117e370c45181531f4e1c7438c8e450e221d443cb87a502be22ec21e83a7025604ce4e480571e423bec45e412b821a214c05c8083104e0b540e88057118202ac052812b1d863614517813282bf22fc23c847d117a22dc370860c8257209c087822504763c3c03d88bb08fa01ba086c8c10172015c63b85890a4e14848638b5f23c608bc68e40b9918202e4086800110a605ec095815f00de12540cc8841107611ac08a8214833312540878215080a11ac8d3412b84da02e4086885302f6000402b80bf03c20e542138f21190e48ec79480a5025642ec12a80db00ae093c030860f15462b8c39c84350926043c42188471076146c2318afe82f70004860805682bf214c086800100ae108c0af90810255057e086800110a6015c05f80db01d2073c13388bd09661e9c388842d059204ce43d88b88257015c05f8f111df208ec6e186f0821b214c63b87ff04da015c8b8805f118615b42b98b5f21f215742c486e90002075c21682df03ea3c64696865f0b86252476d88bb147222f421384b5116e3c1443740b98172043437285750b5d043605c88c118ee015c0008ef910a610b408685db0bc21f9416f410d80ae3be47a0842d021a02fc5f9826d1df202f4371863321fa1a4c25a86571046108c26d839a821b09b402b80bf17e608bc05e86e321de2ec40818653122607d426a8b7d026613e205cc8c100ae16342c985890b22472405c857700ee0cdc060c427073502e602b85910b1a472416485890d821b2c5d5845b06220c8425a88bd0ce6209a02bc26d021a030451480571182096c04e8881117e230c0cc80ed0dce209c0e8815f1172108445b8111017204ac0d581af025e224c30884390c96195c32c88bb1146370c232817b0e3a1c643ea8f83059217546f8412b80ae03044608a29110222fc0cc810d1186057c45c80b901da209c21088b70222074419482051176126c0aa90a71f9902e605c812a840b09b412d8057013a03044608a29117e0434461819902be22e4076882703a21b9c440832908f2195c2108439072a22dc3088413116a04446dd8121093e02e40a78fcc82bf145c36e90a702bd066602b80c11452429c52f88bd118222fc36e88810afe043446184eb1fda145c809890d073a209c3d185f90bee174c087873d1c262c542a181ad04a1043606088bf021a22f433380571182429c8b38517073904360608a29072a015c46086d70cce096c44088bf116a15fc28b80b90efa22e40868827015a429c8b386230fb21dac1c28341084222dc2f68627022a012402890d919ee419a086c0c11452220402b88c1072a22d43be88b90842199c02b85ed0219057e506812b872a22d2086c66700ae459c85388c10dae05b474e81d1021e22f4024894b109e01ba060c0db021a030445e86df00ae1ffc0eb8881016a01747eb8d810f461cf40af88270786230c8538fdb1e5a0084095812d068a1ac412883f3201d057e06d810d018222f436f87ff1fae1e9c388805d0932075c44080b50652057c45c813102de05120afc16d01b6043406088bd00ae1ffc02e8fc31126096c04e861100ea169c5ec40c1910203040868393116a1df4427414783ae3e1a08bc5751fbe01d2086c05711810306060810d1186036c02b805d1182220445b91670dae429c2f681150c4e1b347ed80490a221c3445e90d913ca3e743bb839315e6496445a410d8182075c12d8057013a15d437280750b5e066404188271b8601744608881116e228c05a8f310222054c45e8393116a127c3be86711172184444940c181b61ffa03ac26d0aea1b9471a85ae80af015c44080c1117a0e4c45a80db0ffe109c03a40c180ae036c3ff80c1104e096c254805d140e)) (q (ReplayFast.packedGroup 6 0x3e8a0a0c26b0626054c3a687490e3e1d143a98179055a0aac5d782ea814709b413582af0626015c087812f0282028c0a186810bc2176c54a414384da0b240a1836f0205050e17487ff00ba034c48b896b0e2609e2051c03b00de178c0a1826d0aea028a0a1c05700de178c37180d70846136c06041418076001403785e3091104ce05f830c81f309b402b8059017e00ec0ee80f917e615a40328f6324d6164c42e8473026e255426d812b88fe10aa07cc26d01f2109c02b803b00b2049c0ee80bf17e602b40318f63033a0e5421291150a2a2552093c03b03ce015a07cc05700b202fc01d80f9142a079c07688931182230c08dc2cf114503e602c826d00ae02fc01d83b517e601447b1926b0252429c2cd40c7884a22f2034c0cb1485016602b8d9f0076015c0f387ff00d20ed44618067149e01641888057049e22fc44988a304d60ac43a687490ed61d4c8378f990173089439c8ec31dea22d2034c067149e0164188882706461ffc136810f1126228c097826b0876034c460896f13961b8c692406780ae08ac034405980ae1ffc0338059104e043c05c8a65018e0c147a08dc2818f3e7400240b98076015c0f380570b260164413810f0ffe019c02881d7149e22d4449849f016e0c9c097814302a6055445189c71175016606383b50ffe019c01d8057023600bc0938a65017221745ae80f501f201641838ceb12ce228c1358892824f00ec02b86c10eaa228c0f388931f2e28ea08dc0c70ffe019c0028115116e299408d83a4817300ec05c8056818f0ed43ff80670076015c76d822b142a079c39f80c7209e386a033c0571f56013403387b3024e0c44413810f0076015c11588a303ce293c4498f97025e09ac4e580d2824f013401d805700d208ac6e18c9b0173079c52740699f56015a033c04d104e043c01d805703ce293c3ff805d14ed013601d805721820ed403388c3009a07ac0348127116e175c05c4127822a01a445b40b98076015c02485ed044609b46cf883280d3015c8608067074a09b402b90c100ce00ec0f380690ffe293c02681df073e017476180cb14ee38ac3928a9080d301a402b90c100ce00ec0f381e9009a0ed405c811b83be12147538f591d32069205cc26d149e015c37783a120fe3b0c1158edb132e405a034c05700ce109c86083a480b3429c02c404d84da00ec111805700ce430403480b903d6079c0f483b5024e0c6c0c18197031a3e5c0958ddd11d644540e6822f009a429c3ff85ed02350136136803b0446015c0f389d90a562934304839f009a3bfa095c26d0076015c0f582530506091a093c12704a61cfc1228bc118a1049e1368ddd1e22314439385ec823723d431040b98b262e3c2c683b52182088c6a48d671ad60912034c26d0076015c0f381e91d9a2d745a6811b077a28543608593171e056c4d2905508fe11544e18ffb222a3142033c03b00ae1624033806903d22d72034c057076a00ec56982231d5e079c6dd85ed11ea419c5138d8480cf015c1da803b00ce2b4c1118eaf03ce36ec02b803b03d2088c10185ed11ea34a462190671d763ffc5e1406780762b4c02b90c1007601a4210839303ce088c3ff851100ba019a034c05700d202e413680570076156c2c480af10ba05640f480a704a608ec11185290862290c0c98e49078a05343f7406980ae0ed4860803b00d2088c2d4877303ce091c006822b04f21ffc91c91ba80d3015c05c803b044609b402b822d04a600ec2c485a90a52093401c8a430862371c14685ad12b5019e03388ed11f641e44504067917222d444985fb1b1901662f68c5880770004034803b00b21854033885281733b0c1cd40678a6e10b201dc03b073609b406d80b910a600ec45e80570b12016430a81d905b6019c2ba8127155210e2093c05701b622f432b8eff06820d843ff40b990a602e401d812700b102e605c8058824f22f43728067918614742e8839c80770e4c000826d00ae016430a8853024e1bb42c4812b0b5e0d246c287ad01b600ec1748133099213bc68e81411afe019c833820712ca1aca0a0c0590c2a049c170413380ae016430a86ed0b12068c095c12710a6016430a857302563fdc19d800921fe0b844b6412b80b2185409387ad000216a46df82e11595049e000826d0256015c093857510a61bb42c480590c2a0b6c8ff85a90606321c47a9189159504ae13680570b12049c37685730aea00ec17480590c2a3fdc717833b001a47fc4938c871d6e3af2093c05701b6049c37685890b5e361402c861510a60b6c095800d0ee60b9c033c26d00ce3adc6bf88cd09de081c83384bd055211cc53b412b80ae016430a803b05d21bb42c485af05b604ac888910b1b0a214c2cb88590266468c1a480590c2a000473a872d00723adc56a8d7f09de081c5668ac90a2a05042a083d90af904ce02b85890dda1b0c2d7412b84da015c06d8127045a162402c86150dda16bc8888d851cea00ec174885300023b8c11d806105b604ac0998dc313b62a4c53c892705222afa099c26d00ae1bb42c485af01063c7c76d88e30cca479c5498907075d04ae78a86c301063b6c563412784da036c02b8ed7036e071437685890b5e016430a8eb7048a091c17c800109de214c16d806900c22b5c5f58a9080d33ccc02c403b90a6015c376858900b21854451822b1e2204ac0df81b7038a) (q (ReplayFast.packedGroup 6 0x9b4923439d84da1a8a1c2c26d0c3d0e0e13686d286ff09b44dc437b84da0dfa1bbc26d13fd0dd6136844e86cb09b48f4436384da2b9a1b0c26d14810d7e13687ae869309b4483434384da141a15dc26d057508d61368234865f09b43e1432d84da21fa194c26d1c550c9e1368a9c864b09b46de432184da296218cc26d24c5085e1368216810b09b4042431584da1942189c26d184d0676136819c861b09b43f1430784da35f2181c26d1a990be6136876685e309b419642ef84da3492176c26d17b90bae1368c4c85d309b492b42e184da214216bc26d14fd0b561368854859f09b435342b584da1d72158c26d08910abe1368832855b09b48d242ab84da1f12146c26d15c10a2e1368c7c81fb09b407e428384da0a32135c26d17b5084e136821284d309b42a8426384da0dda12dc26d221d09461369288849f09b4901422584da23c210ac26d0d25081e13691f8840b09b450b41d984da47fa0e9c26d114d074613691ee839b09b453d41c784da45fa0d7c26d1d3506ae1368a2c834709b44f4419984da280a0c9c26d0815061e136897882ff09b44ec417b84da27020bcc26d133505be136899682c309b44ca415b84da260a0acc26d12ed055e136896482ab09b4779415384da249a0a3c26d1299050e13685c2828309b44a4413384da2512096c26d1281049e136891c823709b42dc411784da242a086c26d11f103fe13680fe821709b42b140f984da3922069c26d094103461368472819b09b421c40c784da0732061c26d17c102fe136825513b102e61e580a384da39fc2e14095853e012203dcebb16e501d60e28dca80d309b44ff823880cf075c7974059984a218202bc26d13ca03344b9404d8d7e129201dc80b0a2e1d2a00ec01d00b200ec10e804c803b016401d805701462304034801d00ce1ffa00ec0a3118201a4093889300ae016400e807b114609ac16482b10076028c46081271126015c02c801d00f6228c13580951186193c76d8a87117e093c3a687490ed61d4c88180b905d9007605188c100d2025402b801d038e38fc2a580c2803b09b405188c1024e224c097803b00d20b2403a80951186015c06d801d0dd21ffc451899704d6472c45e8427116e480c2eb80728147016401d8057014603e406d87ff03ce239444940a3812a230c02c803b00ae028c26784cb09a608bc52181e7037e224c16788a3063629b46b640a3812a230c02c80570146071c093889300f6046a051c057007602544618059014643443aa88a3059e079c44940a3812a230c01d805703ce224c2d58159023501d605180751181028e04a88c300ae016436087551146193c2c480f90592099c2bd8127112604bc3db88b9084622dc26080c680eb015c01d80590b1203e430a80751b3d025602b803b012a016407688bd01f20b240c380770642049c44980a311821b8c86a86a9116e117476f40a380b203b43a740958b12045a026c21f0099024e19090d280f70c6c115824480eb09b405f8bf300ca3d8c53482e324d61d5c6e2406980b200ec02b815701f1019e05f821b17e501660a1882703a2019c09782af00d2016401d8057149e043c03d902100e901ee461882711460c8c0a08a1100f6109c086407b821e01bc03d407584563c4c36081e9056209a41878c6102c23c5c53a406980b200ec02b83110266370a033c6670146209a02cc82700b2199c051405984da001c09387ff11260c1402c82c9104e0b8c087812f00ce1ad436080690646228c4cb826b139e034a034c6c100ae198c7888a33117602cc24d866a800f00ec02b81e704da001c22d815500ae162401d80690dda024c2ba811700ea431434e925712920dea049c15505c6024c0aa8069072636ec0ad8dc3012a321c191885e812b024c0aa80690726056c2d48d8510e636ec6e189df06463222049c03b02aa01a4068815b01260252068c5290ae626fa04acff71dca088c2d48872812705541714069800e116c02b803b021a09b42c486e50aea045c862869d0a522524034839a800f00ec02b81e70126001c1c9815b104e228c3ff88b511260c940a9849f016e051a049c15b02aa22c4422812702822282003c1551182165c0ad8dc31c0e00ec1018057049e209c45187ff117a098c192815311d2126436f84af0e86391c04980d501a202540858007025a05ba0adc03b00ae08ac0f581e70b123c440df8ec307361bb40ac8ed90a52091c72a89db0b3905662b685730b1208ac78881bf03d6135469685c51ca9055e13691d10a5a2a1c374858902ad055602b803b003a05520abc649129207ac78c401d84da00720aac26d00ae00ec8e885890dd210e436c826d024e1ba402b8589132e00ec87b8323150e14b41018443125a4844037828b07a2108c75d8539152d019e136803b00ae019c2c486e923a210e2033c0a30632199c02c80c3021e019c19180050f6609320a6c26d21f9030e13686bd04ee1ed482c917e8147015c461814d01460c747a080c30d8a16240588059006a01dc39040a38146228a0a6c8c3014600ec0a68056803b16243748a8723a210e42b9801c829b228c18e81328147230c0518143824e224a051c0a3028309ac18981530076080c0e8810f025e0b340a1874902821d4c06986af05dd050e4ea88c0814709ac18981530076080c051857100b2033c0e8810f025e0b340a082b50d5a) (ReplayFast.packedGroup 6 0x3cc2d78e330a4e3ffc32f8107064e232206ac04f0dd225fc01580cd01aa000c29085271d0e191c7fe8e33046a0ebc46440d58dd2013c4bf831f0b5d00ae35f86050685009e0708322803f033432f828a8007080c00182f9004e0ba400f852d003a00ac75d83d109421fb4090402b85d2087400f85290a5a303c5b98287053230346088029092d007e2cb85a9043e009c01580d5003a2a3460f8c21003e4664706810481ab00ac17c801d183500ae0158203004e368439787bf0e621d84001821f0a5a165c06a8ebb2332245400e83d1012e11ac66f40d585f2035400e8ce481ab165c10180271b421cbc3df802b1d76175c2b2402b8b520be4015801d19c500ae10180271b421cc43b0802b020a04242d4802705f214a42968523040633a4024914d1d760f441e984331b2e1bb406a41098406009c17c80030b5235c475d402785f2000c10f85290a46080c2cb8413004e042400e8cc318262ac459e880d1332119c29d854308f2135463f85bb0b7a16fc23180528213000c2d4844c804f007420980031826203401382d1053a3272013c0030826042401385a9198e304c17c82030b2e199c3e7837d0476150c63f42d182124714168444d803a331a06ac0fb01a9104e001801d05d22e6217cc00305f20fec2268413003a2e62209c41300060be41fc844d003a2002226c41305f20fe41e880030b52080c5838a50882712d42d4800305f20fe41f583fb07a214b400e80271826307c5b98c21183239c43ad87831cf628821eec0af00710be625a895082b712fc37e902681ab0be4156815b0ede104c2264019974a33a41548c1e8007373410f85290b52148c10180db0ee63b8c8e39135232a347c06a800300ba0f7400c801d102a337c3368cdc8033036c123846d1bda006440784b118d20aa45fa4019803205cc255801d19d111b606d8de100a60e4c32f846c895700746ef8c2087bb080c2d4821f1b9a1dcc77191c7232a0354001805d0b4a16b489a8d1f003614a429183dd09562dc21eec3dd09662cca260cb19165a0aa45b544ab8b52347c77184ab0967036c258c66d10290f7615483dc8007254c001801d15690f762cb8b1d0cda0df4149853b07ba2c32255c01d169103568e39135232a1dcc771821f0cd216a406d8d1f1b9a14b406a801d102620542e88ce481ab34dc79c82a9165e035460d446d88be26dc3f9846d102101d620f838f00e90ff601f821287bb043426a4095853a025203dc07b17310d2651182e285d3373429685291f26080c174834908660f44131434985d2373429685291f26087c1c98c87003a23ba174c52d214d0b6606d87b2857b060c0c681ab12d1098e00e89ec82430ba42f6410589ce29aa014c34909821704712802905860742014d195003a0d242758def019e13042e08e250d321a3434b8667005204141fe81210942014c25583dd0bce178c25984b1108a0b6411b82bd095e1c8c13144b380a62d1c59e8b3709c639c42a18e0e896305cc28f8c8116c2338a255c029174a2e2c5858b9909c62d821fec31d0fd504162e08e250d323bc41fe83ef02090ff618e8699069213ac6f785c11c4a3bc434b84050bc6130433383fd057a17042f384af04fe004c2558697048d0d2626086990d1a1a5c34085c101e612c4259831d12ba1fac13f8a3d0026139415e83490516007420285e70956091a202c4a10809139634b831d0d3228f43f5895d096612c407986810cce091c029801d09420ff4350840487fb00748538b95193a2ce46548ca1021e0ff2260c31d202112de25e81e28967170418e827f001a48ca258c31d0b8203cc6a841fda49607f20abc2c50a1a07fc00881568087088c02188ae895f1a3434080cc890f088c0e38e8a804f009c90e8c12804f00ac0138b9881e703cc04184eb090d12b6490822283f71b8c0fd44a795be0ae460b44a59742306c1548ce489471fac3c544a19dee1c3c86d449f94aa085224dcf5f213512661c780c689270fbc48c431f863e13cc772831f0c7e124c000823f119216a446a8aca892716a418f80db0c7e200a244c8d1073506a621181a8890b0aec56f447b85ba167218fc0db0ae615b412086e90b4616a456d847b0736109c242871311b20c7c3c244858b5211ec1cd8425048214e454c901c88f716a411f8ec308f627143e08e6a88f715cc2b686e90b522b6c00e836f115111e600e8cbe88e713bc0a084d486f706141bd446b882210ba232c0c5136507361c380450399118e36a845488bb1e6c197c4450cbe1104287832e839b0e6c86b84b703990cbe511832e889f06946db8e9f147d051602e80671e4e0512224c14912ce0b6a0e9c9c91f8a074a21ec0db1532090405680ab00ee141487d863b17510e2e4af81ed1e2d0de6229838b06f110ee3608a571e010d3600e8c16830f20dc82b83c88267061c1a6813302ba398a21cc6c9199110d654f8022830f061c1a7440d80ee0932205c1871d0d10161ee8e1c833b07747b180e303390fd607e801487e70b8c31f810287bb043c41d43d581b62724591853685d31b94174426d87ba09b45cf83d500910f9e02189b487af31b40b98b808523298c1eb8049052201ca1ebc2932385069e7328049034e2a0a136c3dd07ae0f8c66f410384da040a1e5c26d0d150f0e1368936875f09b429f412584da04921d5c26d13090ea61368618874f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca419b83390df6385486c8eaf00361324004838106a6104404f81d5013203c45ac8b6914ce2d043379139041e16641be854116c903c686c8f2900361bec04c8e150702027c0789139003a33420ead19500f23ca437d8eaf1c2a0e0419b84c9067200241a98411013e105c71984d7041a2cb489c838f071a318c0ea8c6d0cda2862106d19500f23ca437d8eaf1c2a0e0419b84c9067200241a98411013e436400d9139098203c460541d5896a085418140f1988211bc1548bfa813f31c46ca8b6b15fa185c89c872b0c36362204ccb2d18e22e046249139013e318a03cd195013201e400e8c2080f30fdc04c80f107fe2e0c03c82a7189501e6119838f062601e477284c91c6646540ea40f1a27201e477284c91c6603c4189919504660dec1c781b281e30fb403c8099041a3b9426b83ff07a20d04119838101e22dfc1538c46841b007460c409980f23b942648e3306264654119838f013207561bd81b383aa06cc4ab823b073a23220eace3306f6056e0e884b7018d02668ca83ff0132012400e82a3197503be04c80490546355204cc2a50552001203cc07907fe006c18983f707a2465489c8233070202640ea820d009203bc0b9815b003a335a106c01d07a20d0427080f1173907562ae83411662075459580f11669075600e8b490aba2cc41a080f105520eba078c66d0b66150421b8af70ee21e1c3dc86f70f3a1ef42ec83b3075a11c423a855f0bf603c40ea840e8133026458d8b6d05522cba04cc099170631d463280ef0b6631043b886f70762102429c409981322c046c58d991882381430b409981323d6c1548293040608347268bb481331cac3c38c4106fd01e61fb83ff07da465403c8bf91b260aa46364079a32a0fb41ff80792272318c6c482a917dd01e68ca83d107da0ffc1fb8313065e130403c85410aba343c00d83b718e20f5c336823307020dac3ba87710f0e1c0c3ce87bd013211dc06784a9074a165c2af423384660e6a1dbc01d08ce083c55a43afa2722c5a1bfc37f055244e45f8437fa27231921b8cff7099240aa1a5c01d10d90cbe6378bfb05523652189c4f10a061dcc178800908463ff2180c29f13b90be609a883085e314d4001852e85d300746e18cb485c300d40588a9922950b661548c4e85a319844b8428d851a07fa145c2d11d720a2a16ac28b05a307f4154801d181d0ab60d288268517007465542658d120332104c265000622420fec01d172905ee1e8817b00d5073e314826908e507260e480951829072654889a114dd05ee7ff841100220ab432084288087429c0e482c905161ba426684d315b605ec02141c980861ba414580f30592168c16884c9099e180c56d80cd03920fe402b41c9859207f437480430516168c1688603019a192c26484cf15b6173c079920903920c7c2ae81a5033e0c4424d81cf03de274410482cd113908268c586db04110b4678c804283930b2414581c903f90ace25a897c8393036c25640438dd20a2c164926903923b642d7802b0b0644cc0218d830de5010e164828b03fa010c0f6926903921ba42d785832266161c01590d10a2a06944c4831b12ce1fac2e0834b03be0b82021c28b05921ba476c90d1008607f2157c01d156507f614582db0dd20abc8688ed90b5e00ac2c181fd001e1bca157c2db0dd20004164828b01e615cc2b68adb232a18dc12784010c1e0a7454b428b8006235211ac13103ae01743824109817a3be204bc01d02120a2c04b8235015a1d0432383b6851708d408482c90f6206c61af8c16812f08d484c81b113920f544778097053e4892093d0a711dd0426092839b1392243c53a8127039e0074092857b0a22036c08488bc8363036c7e989c901b641a45918dcd0699049606d81b1072a321c11a89c9003a049459182ae824b0a2c05580dd015a08d406d8537084e0492157c01d096a0a2c05580dd015a08d41ca89c9055e079c09284271b7623ba092c1e1024a20d2157c01d01b602ac85680ad03c21b0473f90bf084e1094092826b20821012145c1e1072a13fc4e480db1f8a0dc42ca8553048d08d606d8fd2836f22dc135824a836331ac278888a830f0e241cd41098f9622fa082d0010225015e25a851520460cbc245402b80ae00ac4e9800303620482015c31f00ae000c06d80111d823fac2c390ad01e6042401580c1008200fc1cd837f084e12f421d81051eea1f4c0404105884e10ec1e44081803a3b6c289402b80ae000c18f8a8701b63b047f58585030e161c2c18011001e00240158223048a23340f6804b135618f431f8d07132602043e983011c5a077c7728104830f06440c282f082430c7c54390b71fd50306760804107f902be750813f03c60c4a02bc0c107b6030418f917124d2036c02b8ec11c3d015e18f86e9018216bc2c3805708760e6a02bc0010c7e0c7c0608109015e029c37485af0b0e45c401580db19fe109c25e8f2900ae061c7c582b3156503060db8121018106de2d285270a420c7c37482af0c8e25c431783330cbe06dc12281cb86be0d320dbc23b064e3692090c02b0b4a2344293831f24d21ba44b8862f0cbe007c77f8391037e06dc16a41098dd2036c2128cfe820b28bc0e540d58006088a015c02b01aa062c0c08539190e106424c40d585b200ae7bc831f01b6035400889db12fe3fac3748011005603340068f6124d2) (ReplayFast.packedGroup 6 0xdc00580090c8a191c319819122c22a6c06641918066093400b8191111a06340c18647048e06bc29c8419033906be00e802f006e2aca0c8c0170066091c09f8037001603cc0c8822f1da6376432181af03ea07ac16f4191849a0c7412391611a0e053209fc93d002f04fc00d8033002e003400580e104f22d440f38190827f00bc00d82230a0a03540198017048e0934005813f0aa609542ca887700de0754295913307e224fa09fc02f0036088c28282030066005c126820d03ce083c09f801d006e36ec7bf89ae841f00bc00d8033002e091c111801d02fe0682106c02f0036088c0198017049a091c005916112e20756017801b0446141400e813f034104862828209013300740d0401b8036005c00e802f006e00cc0068f3b156602648fd8148813307045a885c1053e02a200dc033002e091c004892f0066005c00e800d00363ecc73a8b510341006e00e800d0c76190431787b10036068200bc017013213b42d489808133005c01784ed01aa438c33c812101e61b8c04c8e970749048601780d5002e19e427690e320b225c200bc037005e007479d842d044600dc017801d002e07545584017802e00dc00e8c45005e07040f287310ec200cc184820d143a0f4414f8285052e02a40908aaa841b00dc017801d03ab2acc0da87f4824348bc27981208383304c546835d183906d605e88c8836705044f74117848e0c6c079887722c225842698fe508ae045c45b41a1a3820c044048c20833b094c0634197857e031a0c8c4d30ac1061637186810bc2258a0aec2431366153c0ae91dd03820c2a0bbc6bf23d60bbc16341758712007a0b8c06f03ba250a010c9a7165200845bd416181b601dc083415b81e6209a074c6e307550346068856b0be603a20a3ca8f034904fe27782f0825b058c6ea41218b8200a42f8411787a2401474f824a821b19f413241078d061a3c04c869b0d2a12d40839162813313b404b8098820f0fec1cc40f580de1ca40fe40f183ce2202075cf6301be038c8b9819c81af394400240c185360a6402440b1987a45e4676404b8162087c001804b1bd207140da81bd0a0a030416180fd04fa09e4192813f099a08ac76180d70a5e10941d040d79e2e3f12060c505041202c410f8de90a0a030414880f5149238cc6bf40c19bd202c410f80c1052203d428280d7149238cc5e383591a5d035e6f480b1043e0304282829301ae38cc67740d785220d646e68ac081831b3c54840bf8a0a0822058c0bf0a0a012c0ff82c31bd202c4060801d191d030603780f310cd02c628280bf009607fc1618de901620a4205fc505009607fc1618de9017e030414840bf80963c1c0e284ef1d6e13bc05f40c18162141402581ff058637a406040bf817e177452e40c1803a10048e040b18a0a012c0ff82c31bd201bc079801d10ce4702057c183031a031a04fc4cf09960bc203ec4f11c5e01f48ca834c813325c408b82f080ff1b8c06b407d89e203aa020c647007f000c173403592e20bc2012c02501c600fc0128035206900fe012803f01b61fea01fc02501c6009477284cb1eea0fb482f90330fe23b8c00c89b5007e0104060824500fe077c78f87d31c7a10d41cf4025804a3b8c03cc42d0446214a034cbe705b500966e98069006a48cc0128b231dc600646ed8ee51e520fb47ee87e91d7901a601a9233004a2c8c034807905cd01a654c80352466009459180db1dc600646ed8ee51ba6132c71e8fbd0c8601a400e84a480d31e842d08b7c804b3ca41ff83ed006a01f454c80b101323b8c0128dd300d2006477284cd00fe06140c8831b0356244c00a8ab9086204841d2407f848a3ddc1d290d108b20e6c4db8fee80fb0264034800f002601f401a80ae80fb3b8c012809900fa01fc0da801300d200d491982b903c6292410984428133006479483ed08460d22034c03500f230a4034407f828e42d48b44079884e3ca2034c025006a3b8c03489db01623b0403f807d1e5210840ad90b5027d01a60348f291dc600940c881850356065c01a83ed1dca132403c90b503ce0ae410981071bca058203cc191030a3fd4096406985c2077c01a8ddb03420bf47b040259e52462479483ed1532374c01a8ee30032009403480b1074a33fc35c848880d33b9426584c915320e940c8818521a226dc1cd8e3d153e0c62012ca991ba6376c771801905c230ec1d28fdf19fe1ba4447401b819a0bdc0a9401980323b942648e33153202646ed801b232a2714119838f00d206cc012406986f600960348025054a0a9c5c3406998f601241518d58804b0b640024019803601a400c83f70df63c1400e8cdc8033006427a833b0012009403c86910d0a0d0c20b897f04b501e629c801909ea0cec0048079013e376c8ca80f1068e08ca078c3511e32161c08680ef803a2b7a04fc7930af20d4c20b8c7280f3006427a833b00123c142d5879306a6108421186ee804b376c8ca80ef013e03c48ca8ddb003203bc04f81a5004a0aa403c8b5a813f069404f8b27104d027e04f8b0902ee209a077c1a501de2cbc6258b8302e2209a078c2a3054a012204fc175104d00666ed801881330c4c75740198036465400e801880f305cc413406988220fb419a401b80363fdc0008f751e860dc420c87fd18c2039c8ca855d0fe2132c21189c5048e01a40f3836f1b760b5200dd19500f2)) (q (ReplayFast.packedGroup 6 0x50c2138f5d0015050e062821b00ee0e6c2d185ab031215d413b80db018a000c10391d1084618fc0a681e3028605f40c78663056a1244417838f000e23f20c7c0770aea03140018323031d050e03b80c5040e18fc16e85a30b56000c8828019001a0352005c077040e0e4c2d185ab01b612f400582bb20ae0ae42ce400b80ee168c2d5856d04ee3efc10384bd0312108425a80770b5615d42d181d9018a000c10d800b1532090411f8407032a09a2005c207096a01dc2d585750b4607640c48143080e002c00691048287031403b85ab0b46050c0fb400b818a086c35f8207097a062425a807700060e4c2d585750b46076413b80db080e441400590b105c60e5c0f790b507762efc121420780ee16ac2ba85a303b206240628003040e40cc882800d003209f406a420780ee16ac2ba85a303b206242b68277018a04ec0be81f799ce3c620bec0cd0b9205f44ad419595423b1a0c7cec704d1062645b80770aea093c782900d000e36720aec81f15e6183c1f283e317722bcc90b860e8257086c062c285018a1ed426f80c580820004062839305ce321c2138f05055d031606282850749047e0228342818b007c142806d0b560e6c22c856d04ee177c0ae811f0d7e0b7c173831f018a0d2c0c48e310cbe04ac0fa850f08c906262ef82b90aea122c1fd83f916f9031614282df057201b42ba80c508be0174737801d1f41031614282e7063e0e6c16f845904ee16ac2b685df02ba047c35f85751c62197c0fa850f03ee03144d9832305be0ae4173806d1cde2df400b8b4d1e9a28da0aec2850aea05740c4806d0bbe0b7c15c8e6f0bdd0576036886307a200743fa815c831316ac142839b08b215b42ba82770bbe063c11e811f1d8604ac24882e70636066c0c481951856398c15890e905be4924103889a82570a1413b84590ada16ac08f8441088a0e6c22e85750256151a0c7c5ab050a0e6c22c856d04ee0a1c0c7847f03531174215418f850a0a1c173831f04860b7c1cd84590aea0ee424582890462063c70d81a8831f005c0c781191bca48b2144c277050a15b416f860b0aea16ac22c82e7063e090c193848b05620fec2214287850a01b42ba85df103209a2142c0db00ef007c03b427d886200646bd42798caa194c5268f4a84e70c7474642718c7e2c8a030c06100ba1fe2134c01d245d09960df8f4684672abc65b922f06b60064657422f98c20cac112422b818e03fc33d422781b6233a10fc0db158502be05788fe842f40cc1ce42139f1e3ee20c5c2d30bf901ce0d68e5880930a44024829f00e506061098838814f19fc24740758ffa10548114033877a00cc7bd8077063e10ba019c0331e9a029c0198425031606048d78075018d029e053821708460c3493082e2842f02b4201818b030246bc06380a7006610cc3238a2f1ede0b743e08253107901d61718f4d05ce18440f7807482af1adc0ab400781b6001a026c6b50099084e060828e811709a40454021900a008203fc5e300fd083e0098270833b0fbc0ce420d899a18220bec4d102f907ae1c28d1483ab0e5c17a41c581b63ef20ddc3310375021e04383a683831b8c5d841af8aee085a061c315018506760e283c2832300cc1b14173999e0a24649407385120a845ba4049809201cc1438290827f23fc00b8366825b079c6dd4117a32a376c1a640d58b3a3af200fc07d206613d400e8025125a2a2c19b833b232a0fb408b8aad025a0e6c06a8ec3047a007a06ad03309ea0cdc19d9195022e00741f68025155a036c3fa9033125a13d419d9195022e00742d585a3001a002406a832d0d7e04fc23d8ade827f01f408b903309ea0cdc496833b232a00741f68025155a04b42d585a30032223c85a871515bd04b62d585a301b6007425e8393084e1fd406a8ff52162121208bd19509ea2a2c4968019004a01f48198117073a29d48f98827003a214c46388fd02e6173208bc92d09ea2a2c0128037003a0cec19b83ed20664654556800900fa0e941cf84bb0fea088c11e8ec31a0a229482c854b065900fe00e80f30d2e12744134037803a007e24e82ac802f007401780370066005c09f801f007e09347bf812d022e1b446ce8991032236b413941919d760702096c017043a04b20aecab11d762a32096c6c3002d045e00b803f003e3b5408b403f803e005c017803700660034005800900ee09dc06d803f05ce0b8c0208ff503de05740c1818d072e0e4c15e403f806e005c03b88e704ee007c037801d005e00dc004812d084200fc0ce412d87f60fc400e802f006e002c218839b0b523384559882f22da0d1c6f6401f827e005c00e802f006e002c0c888e70c8e007c769806f154a109c0548ce115660704417916d052604b47d0924106ba325a00fc017032200dc03b8647003a00bc004801f084a06761c9834f1565007e0058009169a00bc0198037002e064409f8647003a007c0ce823d035e232455941af8f822aca0cec077003e10ac323856d04ee43e437482431366067416e884b0f821eec7188227089d067606d819d19b6089c4388eb4833b1fd45588abb156e0f7c45b401f80ee15b413b90f90dd2239c2c48b5f00ae0e6c76180cb047a08ac0ce82df0fca07d400f419d948607ac00fc1430cb6007c04041178066093400e8037001600245a681830336045a0c8c01700660934123801d005e) (ReplayFast.packedGroup 6 0x2d5a041c0831d760a84592408385422d3a03ac0210e061c043b187310376079462e8b7b054230da039c3eb00e9013e01f89c90d7e0dbc504403f86de00fc02785ed07a23ae4000820300e5013e027800100ca037c07380c912863ae44e4801d116e028408a8904809f000403280df01ce03244a1803f1d72018c07188d7009e007401b88b70646128477e8082809f000403280df01ce03244a180e300c6235c01f804f01aa0c8c63087fd033a3f7405840d581c600da064c40101c60004031806507f2235c21385dd0bca013c01f839b006e1c8c19186ff02f1031600080df01ce1454811837304a102c60298246815f036c81e90848153007411b404f809e036c01f891e809f036c01f84f30af241642a58178807f013c2ed80a901be039c2f189f3007d02a607380df01c60004032806301e6066402785e30bc2176c79a80f314861184123831d0d021a644b091b7003a1014041c0ff1111013e00080df01ce03cc0cc80650406013c1e885e70676007403dce5100f501ce853826280c336ec145403f81e60664071803e809f03cc853836f01e9012e25088b6808f005c7fc4041800e088a01ac01701a500ae05881fc8023141400882f0801f14140088e4301063c1c007801301b615d47608211048e154c01a40138a0a14cc008c011043a004c29382e68027375c008c04f099a004400981e704f60262009c34d0026012c020804f09da1334282893900563aa41638201008e02ba015cf7f0081004602b8013008213c427680830a6e02a4008823b1d86145476185370c863be401583a28023010429b86e30026013c27884ed0106018432190ef0cae012c008817712ce29f43f58072802343fc00888ff14fa0bac45b4061808214dc34380610103025c4b84061874a010429b80a9002613c427684cd010611a44e484251e4200ac24183c7109207245e180608057109423490ef084e24040378bc3116d004e0158081018a079c27684cd099608440098b5101310316064808109da00ac1238041009e13c404186e3139202a4303825504a608b40f98215019a195c062806f007203547c282f5097a03f206ac06f0856057c0bd88b6818b1b8c30380cd0cae085406281351b8a005c07440c5889205dc7d7402b8056020617f8148805700ac06e8041099a013c07282ab014a02ac11d84ed05ea181c75484dd126100ae040802b03ce14ac00184f109da1334265808304de03147548e0b058e10bc218813508d2421c7c8402b808208ec064802b1f5602a2064c0570a6d020602b8041047614140418ec1073e3b0c100404189da010412684cd043a132c0278245062e24ea020c4ed048a132c027824d1276094c8a586a5067a133428280830082020407280ab05560bd4146865708d20322040c4ed0d4a015c137404189da0934352824501061314265804f1276094c8a58505010207fc06a89db01ee12e402083a481ef065c0b5865708d248ac1d240d589da09341228083098a191c1c140c988fa2eac219408183e6040c4d5404f8a0a1334040831d1b5213b435284cb0d3e14f48a48f3d049a0e9407280dd01563fa42238b05009e4212062c1ed05860b14062831d01c2083c3528f1704dd031613f87eb1272004c080821103a209bc03b40a9899a1414371852b1e0e3a14488801104fe020632c831d0b6d015e74480030a0a082403e85a50b52452402b824d01020b9c09040818dca055c17787eb042a01de0358073880e22da02bc5050412452400180f30b52169437280db1d82276c0ff8f0702a601047058057047646a435284db0a29015e6ee8ec311ba145475440559bb640940d3403383b637fc0398edc801312bc191400780ee001c0628003003e0dbc64382ae800f007400380770012090418f803300ee161c00380f30b5607640b24009800e0154004892d028d002603b85ab00aa00241c98587000e15b413b80f301b6015c0408f9d04860694662813b064e0fe456f408180ee16ac2c3800904ee15b4062800315660dd41c7838700aa08cc0038057072603cc76d804d217a0d1c5a6803d14e6400c15380a880af015403b80070ada09dc2d583930b0e00240798057034a36dc00b8f4d1b063d84215813b147e45b467884531a5a020202bc1a90915015603b80070ada09dc2d580c50726161c00480f3047a0c6c7618055019210cc16e814d0856015c4c48975043647442c380030f8208041c8841f0896398a064c0c5043601dc2c38009047a3b0c2d580c5065a001c18d8e9104ee15b402a8003072603cc06a8f610676032407b82e3216a466a07bc2dd1c3e398c23f83bf2006101a06ac077001208f42d580c5000e15b402a801f07b90326196833b1bca00544d2914306e61994731895b0402387c8ba40559d860c6c1c9858701e6005c0cd8183031a0cb40648119169a37944d2805506e6398c40e40c98246360c7fc894306f20e3c3328e63078a00f4100400980ee168c03b80c501ee013c13b82e323a21ba400480c90265002600480c500ee000c095804f002203dc17186e920060e6c213812301a904ce00780c5072207c40ba40f783da0312005ca0f0265001e03b8277018a000c0058e2f01ee005c06d81e301a60e6c1c79211000e2aca07bc0c500ee09dc2b6800b002e0e4c06d806f084e12f43af88f7023a0b8c07b860b03ce0752005c0c50312))) (q (q (ReplayFast.packedGroup 6 0x24f48ca80bf0406001c00480cf001a108444188b704ae183c3b48a9702223d5a006c01500162c8c8ca801d017e21f2005c2e70dd6008c1ca80db096a1094213863f0016376c19c800d0172007413688b680170b9c31f8427096a008c1ca80150016009400e8834804b191c31f8427084a1bac0f080db00de060c1b2802b050222da005c2e7084e109425a86eb004600240f08395002a036c012800b005703ec05c400b884e22dc003863f0d4a191c21286eb1d2e002c1404025801200da011c00903c200547e2401191c20f62004c01d0022002406d8bb7002a095c0128ab280230e5400a801d0022045c9144011803a004400480dd03c2036c1aa807d096a109405f8427036d004606d80090a6e0e5400a801d004a48a2004c395190e02ac008801516463f9c05f8007014a02b413882e305fa3fd46e282c11e2e074411484bb156602740048480802312ec25a80150ab602b406e81e1072a036c01a8033004607f401580ff1e2e004445b80c3150a07a444f4011805600cc00a83ef007a0044111403d884203740f0802b01fe3c5c25d80ad072a036c01e8323047607a41b080a3079d00f601583ef01ba078407f8f1703da38b40568035030100ae00a855b096a02b406e81e1006a008c01588b7080e02fc2108539159500ce21380ad01ea008e0f080dd0592429c1c58a4e804301740194015802a038c0118021002a00fc000806300ca038c06f80e7007a250c0d18199169a108c4d291690752026201ec03f1392000400a80e3007a085c123403d81be005401f89c90002018c03280e301ce036c03983d1007a05b40798f6301d6235c18d805101fa0aac2f98af10fa201c40e680a909b200744828b3f054210e201ec021007e2724039842301be00547a5800101ce00f43718613023e08bc190801d20a20a541f0835702e500f601f89c9084601847a5800100c6019406f80e700a203f42f9803d010e01d4203804f0fd501d61f58075092100f601f89c91e9600f4191839880eb09641b9839a80e70084030803f1392458c3718073092a10ac52a80150002018c03280e301be039c7b180eb050603e40478419018a122a039c02100c200fc215800100c6019406f80e700a2044c20a85cb0455018606f803f13923864000806501ce261c21386eb096a05c40618112809f00044e4803f1e960054630830f05861ff201ec0150002038c06f80e718c20cac5784021802a038c0108023800e091a010c001139200f4079801d002a00fc03180650406038c06f80e7019e118412386850d22085c0b085770ade034c9258df71b3a1354011827500e2008201ec001003a00fc0718015048e0dbc06d806301ce037c03287d103d60682011c20304023b0c1cd8023116e05c472d402387a236ec4f64015807e000403180df01ce00541ca84b5007a008c0688ddb06ee0074094824b116e109c210804f1182220445c8af91169013e000806301ce037c01e8023045a034201ec0e701be00040328015072a378425d84b5007e018c4e480db01fe17cc1bb8415214600f41e7822d014500f605e91b70d82155c2e380c307da13e40f784d4804700fc00a800100ca008c19c80948047005425a800100ca018c07188d7007e101c00080650676132c2648023017a038c06f80e7111a284c43c8fe8802b0004031806501be039c01e808d00a630242ac8ccb002a046c09b8431009e11140a6800100c6039c06f806502a202340688051807e0122027c0df00020194031801501ce046c09b80ff08aa1ad4027403d8736008c01f800100c6019407180df01ce018401e81bd098631848918089086a1244068801900ed00f6030839b004600fc000806300ca038c06f80e71392036c3fe8073153e4214360825900a2020c2188e19007a11840ac8deb00ea20bc00e8c9481071ff409e800100c60e6c06d8073210a163c54f820080a3036c03990850d820e6c54f87fd0252018401180e300a2414c159917300ea108c09e82671b761aea03ac39b0b1600fc00080e7139210c470c803d06360212039ce4f0ff9018601f800100c6019406f80e71392036c07f85f301120ddc0398415044a10c401e8e191e9642148db8074804702f401f800101be039c06d808300c2258401180ff0be602241bb8073082a190c778819300ea1b9c84240238106018406f80e701e600040cc803f00ca008c19c809514aa251c4b081051bea131a04acf8b116d008e041806112c2037c07380f30002038c05e8199007e272406d809509f2101c25a85150046108c371809b11be24cc206803d0d0e0ca408f88c48137020c03089610002018c03280e70ffa0fa471480ae804700fc06f80e701e6000405e8199012a101c28a84b5139213e4041806112c210c404d87fd07d20ddc0118fcf082e433c10a82e30301026e2188167027a0c8446240958106037c073800100ca0cec26682ab01be039c0798199007e03ba030c0df01ce03cc00080bd033200fc0318065139208b400a80fd01fe025404d905f03ce0dbc0e08060813713e42038a4308fa145417d83c10ca6055426d409581ce037c000806500c608b400a80ff01fa03cc05e8199007e272419c88b709f23e2c0358a43091a083421540838002018c03280df01ce3184139823107e901d6876841d115900860108075013602540418b131d762c2204acb35012a) (ReplayFast.packedGroup 6 0x1eac42d4017800a1afc35b801503ba02b48608a7505ad004e019800b09f20014363800f002a004c30381030292006c87c8ba9148e0c8c7898016802700248548033001613e400286c70bea003c00a80db05ce0b6c298801310d221ac789801701c20684443834500b1005e00d8ba906be06c411381fc8027003c7638323002a0e0c16d804e801b1b1c35f862d090e0b9a002c015002600f4002800f0016002400a80db001a061c248820b088a0334377801d12e22aca006c0050026003c019800b0012033c0068005001e002424a400d87a20fac00e83050a8e32b465c8b3b13ae32c2002c013001e00cc0058009019e00ac002801d001a006400b806f023a0f440b1882f19a6330c67189d716850066413800f003a002400c8efd00690036019801500190016015803300260054002800d97e6430405d86f2800b001400680250026003c019800b08c2091c446802309f245840408cb2804b004c00780330016002406d84f908c2091c29580970646248c029400d800a00ac009800f0066002400a80db09de1184123888d00460c8c8b08053001a088c31c80291c6100360098033000a091c029800f08c20c8c7ee8023111a458427780db001a0b9c0e38389171d0036019800f08c2009c4468015121e002c00480db16ce006c22488691ff600340fe8add044e0f444f64005801e00e4268803b011a014c00285f1006e00fc0128149008d013e9288852808f0f44005836d04c50096268800f0bd600ac00a8013121e00cc90d813f004900fe00784d1232d00de268800f0bd600ac00a8369017e08e433182230a12071a002c03b00a6023401c84d100560054007800901b600141b48b2304721424718833f0ddd001601d8053011a00e40158015001e002406d800502060e0c0fa82390cc600da002c013000a2d14019800f111a07e447f8048800b00ac00a8013121e036c90d813f03ea08e4179925f04ba089c0dc80c1000900ee0098033048d00e601580330026005453a800f09aa00e42df822100a634641244039805600cc00984d5002a29d4007800b007238ec02982490646395483e813f080d00e601580150026003c019800901b601bc2308247004e2234011916100920e0c01bce27029a00a61c483068033003c00a8019005100d64178ca28057004c00780330012005465e8a4680530c8c01b4013802608ec00780ad064603740728009005212445c9816901fa06ac78b4029805200ac00a83f28057003c056800900260c8c11d802b105e0c4405280ab0122005406d8dc503a208a40a78b051af207cc0f682fd0c8e0d2c3f388fc805700540b48e7303a201845a240298026072c00a80bf00f1004e00980dd015a039401a80d6802702b4182800f8052002421980130052003c49e82e701e6080c00e800b07a201ea014c00f0c7e004e0148013001e00fc16d802b080207f2015c3b51ca100a61da800f0bc603d400785db0bc200ac73e80130066036c01c802922262e3c122403982921b1c28490948057003c31583b5001e178c03785db0bc21b8c0098033001212bc06682450caa195c32c80a700561f940bf8149007100ae49d80368027003c05f804e801f003c853803a801f00ec1648047002600ac8f1827900120e6c3098423006601fc26d800e808f293c01d40138066004c0798046802700ec079806f059200cc0058015063a004c6dd82cb00c201447548c2f00d5014601d80131b760b2416d81e7002a0184165831d01e601bc0058009249a0854163809d0945004e009803b05920024015849e802700ec164803301b607040fd8012807700cc004801500c600ec079805106220c7407a838300ca43bc32b883f00e1019618e831108b601c2028c0f3007600cc023c0090d4a1a7c1e5403b8066024c031803300120054854803b063a0144352838307f607f410f801d008d00ee00490a900c600cc06d801d104e370c45f80650076116c3b690f1118101c606d882700cb22fc3c488a280c7002445e406182720be2028c31d19f1011e01d88c0807324cc2f180f301e9006e0058015003600e2019c051008e13b404b80db21c610f42308525006606bc168832280a3011c27680db1301011e02380ab048200540038223015a037407280d3001606d49324047808e001c0058015121e014403082db029211240318033027e06d43078227021238fc0fa8c2c80c73de45594061802a001c00e800b1e75011e01f800901b629540238641059e00fc0048a55008e025c4b88007020e0ed412d86570cb220fc17440478012295401f8007008e24cc2bb85db021a1c8c1cd4047807e001c03080470d6a06cc7a54061807e001c06d85491165011e028803f02f20424004842b000e002c00a8b6700c20b947358a23008e2f7c806815d10ad0186003800b002a05240da8aca80a3001c027c015044500fe0048432807302ac01c403d83ba00246b7403383ba002400a8d6e8057025c70c4025921e0064126802712cd008e0528a12803307745f980ad037e067a006cd3b194a166469e400b822e46546ed801900fa005459182df05723af2004c00d0046049400484250a561494375807d003a12d405f8971084e197c45b82ed04950026004801514ea07841ca8023081601f4005801d024d008e00a800d0016088a006c8d50016005400e882510a5002e00a800b1646)) (q (ReplayFast.packedGroup 5 0x4bc088803880170024006800b117e224c01280131be62302009c4250011002e376800a801f1084004400d91260524097802503ae49cc0a5870d0e8e00242128fcb11810026007800d0736161c00c8008801b009445e88c1207e1ea438481db003a002402e801500ce36ec05a80f08013009445e81db003a49cc00488c105b60052004c025117a007400188c311aa00da003c5170dba001c3e687db0c49001e385871700ce06b47d44003803a03cc00186e300121094213802f096a001c4168235026220a4415806f0e5200e405980b51042164c061826c800f00240798427084a0074001810f00de001c166800d007204c42538894801b02d4440889303ce2352003c00901e6109c25a84250056000c07a800708d243bc32c88a3116e22e422888ba801322f400e84a9117a01740ad80f3215200cc001800900ae00341648013003d003602b800d0035007e164806880371c6c05a8880801300241888f31021e008437088b7084601fc46988db02623c0c2d84009803a000c0798009084e01bc0b24009800600cc7ea8009001d000e05f80030c7e01e2001c63f0006006c01380f3007605e432a86570cb21784315810b021a18fc05f85db0bc600b40148cf122ca0f3400f88ca8077176c2f087231d6a009e00d802680130024199400b8012002a01cc1d7028900de02e80d8806b18d40e740338012003a00bc3231d8e005a002c00504bd00c600284ac805f001425b402d800a1c4a015c0051c0d00a60028b62804f00141d04025800a1ffa011c115116d006e00284250e26124c21384b5003600c4017801d0095007e016824d1f920614446401b800a418a00cc0091fd5005e00e8aae802b38043d487090425004e0048676801f00141d2400d801245c2001c9c90006002468d4003801a1bb406d806d0006003c00e80090b5e25ec64f400f81b601b4001800d0dda00242d784ad008625ec00e8827038622dc0888904801b036c1f3400b80063b62004c01f001600740048afa801716a400390330012036c00e9221193e248414e89048013321c2c3800b0b5600342878e330002036c0228f9d000e15cc0048f19009a05bc0a08048801b033420b811e8017002c00180408017161c0038539068e36fc2d58573129d0026003856d0ae6336490d4005800a00343178005001a140436386b7001e00cc0058009002a0814218809f0c22105c0098a7508c2074c0ee888d004e48d410040138012106c363800b032207440e2844723ad003600286c70d7e005400684870739003600286c70d7e005c0098179002e00540028013001a2d9c06d88690012173c2fa82db10d621d46e787d9102e) (q (ReplayFast.packedGroup 4 0x1f41aa89e1001a077c2138265018e09ac45b80010a0a37a401a902300210036002800f004a007400588b9046a22d40eb88bf10a6001c460800304ce0984440859300121bac009800d0c0e38c426d400d801622e40988005004a224c0a485ff0019004e002802510a6016c00080071182000c00b400d856e167a003c025003a002c45c8235116a001442980090a320e4c45f4005801a230400788bf004a0074002812d000d003e00588b90012009400e8393046a22d2006c025003a0034449800f110202d403387070e22293c518400f801a0024012801d001622e411a88b5001e14e454f86eb0b261afc04581e90196007472b844b088a109c25e88b702b209b481284a0801f009400e800b117208d445a8539153e164c06580090dd603343008e57148614ac00e8427029a05e401888b7022e10fa006c0f1004a002400e800b117204c405a8039084e008a005c009084a002c00788bf0026230416d800c801f00242128009004a214c460800f072622d2007c51d05b6017c00e80b700ce1c1c39a82188017003c00581e70009003e004800f116e230401281d7003a0e4c45a805d1c2e1c1c38886cc801b009400e80068017002421280250012002c02e81d701da230c44988c10dae459c0c5400b801e22dc41380250016220405a8893003a) (ReplayFast.packedGroup 2 0x2c29c8025003a002c45c8235116a075c00788bf000a214c00388c10006099c13088810b26032c28d80090dd6000402d800d084e12d425e80c3116e0154574400d804a007400588b9046a22d40eb800f117e001442980071182000c13382611102164c0658a9f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31768 : (runProg 6 (evenMask 217) (s31768,get4 s31768 0) p31768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s31768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4852 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 (R Z969 u81 81) 83),Z6492,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u108 Z2178 108),Z7168,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1287 u81 81),Z6742,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2384,(R Z7407 u88 88),Z2384,Z2384⟩,Z3210⟩,⟨⟨(R u65 Z449 65),(R (R Z5811 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z6880,Z1491,Z1491⟩,⟨(R u113 Z2622 113),Z7594,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3378⟩,⟨⟨Z702,Z6148,Z702,Z702⟩,⟨Z1977,(R Z7047 u82 82),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z7794,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5091 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z6568,Z1016,Z1016⟩,⟨(R u108 Z2269 108),(R (R Z7214 u82 82) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5623 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1304 26),(R Z6763 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7504 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3226⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5978,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u86 Z1546 86),(R (R Z6903 u82 82) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2678,Z7646,Z2678,Z2678⟩,Z3458⟩,⟨⟨Z720,(R Z6202 u82 82),Z720,Z720⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7091 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z2886,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5161 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1122 86),Z6662,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2327,(R Z7236 u82 82),Z2327,Z2327⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u83 Z1376 83),Z6814,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u49 Z2511 49),(R Z7525 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u12 Z579 12),Z6026,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1765,(R Z6953 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7686,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3547⟩,⟨⟨(R u79 Z749 79),(R Z6356 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2119,Z7109,Z2119,Z2119⟩,(R u113 Z2947 113),Z3817⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z5267 u32 32) u96 96),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1201,Z6719,Z1201,Z1201⟩,⟨Z2352,(R Z7264 u82 82),Z2352,Z2352⟩,(R u127 Z3165 127)⟩,⟨⟨Z390,(R (R Z5748 u32 32) u96 96),Z390,Z390⟩,⟨(R (R Z1442 u90 90) u96 96),Z6838,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7561 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z656 79),(R Z6102 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z7006,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2775 u22 22),Z7740,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3639⟩,⟨⟨(R u79 Z793 79),Z6440,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2154,Z7134,Z2154,Z2154⟩,Z3002,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4857 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z6524,Z983,Z983⟩,⟨Z2189,(R Z7190 u82 82),Z2189,Z2189⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5461 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1292 26),Z6747,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2393,Z7458,Z2393,Z2393⟩,Z3214⟩,⟨⟨Z459,(R (R Z5816 u38 38) u102 102),Z459,Z459⟩,⟨Z1495,(R Z6884 u82 82),Z1495,Z1495⟩,⟨(R u113 (R u83 Z2633 83) 113),Z7604,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3395⟩,⟨⟨Z707,Z6164,Z707,Z707⟩,⟨(R u104 Z2006 104),(R Z7052 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z7807,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5140 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6586,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7218 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3099⟩,⟨⟨Z284,(R (R Z5660 u32 32) u96 96),Z284,Z284⟩,⟨(R u26 Z1308 26),Z6792,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2454,(R Z7510 u88 88),Z2454,Z2454⟩,(R u63 Z3232 63)⟩,⟨⟨Z512,Z5990,Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2686,Z7651,Z2686,Z2686⟩,Z3467⟩,⟨⟨(R u15 Z727 15),(R Z6224 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2084,Z7095,Z2084,Z2084⟩,(R u104 Z2897 104),Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5166,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6690,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2331,(R Z7242 u82 82),Z2331,Z2331⟩,Z3119⟩,⟨⟨(R u79 Z344 79),(R (R Z5734 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z6819,Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z7530 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z6036 u82 82),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1809,(R Z6958 u88 88),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z7694,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3574⟩,⟨⟨(R u79 Z754 79),(R Z6388 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2131 u97 97),Z7117,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u113 Z2956 113),Z3830⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5282 u38 38) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,Z6727,Z1235,Z1235⟩,⟨Z2360,(R Z7270 u82 82),Z2360,Z2360⟩,Z3185⟩,⟨⟨(R Z400 u88 88),(R (R Z5752 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,Z6845,Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z7566 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),Z6118,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z7024,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7755,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3656⟩,⟨⟨(R u83 Z949 83),Z6448,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R Z2160 u44 44),Z7142,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3012,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4872 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z6540,Z987,Z987⟩,⟨(R u108 Z2217 108),(R (R Z7204 u82 82) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3063 127)⟩,⟨⟨Z247,(R (R Z5589 u38 38) u102 102),Z247,Z247⟩,⟨(R u26 Z1296 26),(R Z6752 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2398 u102 102),(R Z7491 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3218⟩,⟨⟨(R u12 Z472 12),Z5871,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1500,Z6890,Z1500,Z1500⟩,⟨Z2647,Z7631,Z2647,Z2647⟩,Z3434⟩,⟨⟨Z711,(R Z6182 u82 82),Z711,Z711⟩,⟨Z2029,Z7081,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z7838,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5144 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),Z6598,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7225 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3106⟩,⟨⟨(R Z295 u102 102),(R (R Z5678 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1362 u19 19),(R Z6796 u88 88),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨(R Z2478 u40 40),(R Z7514 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6000,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1712,(R Z6914 u82 82),Z1712,Z1712⟩,⟨Z2695,Z7664,Z2695,Z2695⟩,Z3495⟩,⟨⟨(R u15 Z741 15),Z6302,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2107 u33 33),Z7099,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2912,Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z5247 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1155 u19 19),Z6702,(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2342,(R Z7247 u82 82),Z2342,Z2342⟩,(R u63 Z3140 63)⟩,⟨⟨Z356,(R (R Z5739 u32 32) u96 96),Z356,Z356⟩,⟨(R u12 Z1402 12),Z6825,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2531 113),(R Z7540 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z619 15),Z6062,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6973,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),Z7704,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6408,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2136,Z7122,Z2136,Z2136⟩,(R u26 Z2978 26),Z3854⟩⟩,⟨⟨⟨Z194,Z5297,Z194,Z194⟩,⟨Z1273,Z6733,Z1273,Z1273⟩,⟨(R Z2369 u38 38),(R Z7282 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3196⟩,⟨⟨(R u1 Z421 1),(R (R Z5798 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1471,Z6854,Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z7574,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3317⟩,⟨⟨Z688,Z6124,Z688,Z688⟩,⟨Z1911,Z7036,Z1911,Z1911⟩,⟨Z2790,Z7764,Z2790,Z2790⟩,Z3666⟩,⟨⟨(R u83 Z953 83),Z6456,(R u83 Z953 83),(R u83 Z953 83)⟩,⟨(R u108 Z2166 108),Z7148,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3016 u90 90),(R (R Z4757 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5064 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u19 19),Z6558,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨(R u108 Z2224 108),(R (R Z7209 u82 82) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3080⟩,⟨⟨(R Z269 u38 38),(R (R Z5605 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1300 26),(R Z6756 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7500 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3222⟩,⟨⟨Z492,(R Z5962 u82 82),Z492,Z492⟩,⟨(R u26 Z1519 26),Z6895,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2665,Z7639,Z2665,Z2665⟩,Z3451⟩,⟨⟨Z715,(R Z6194 u82 82),Z715,Z715⟩,⟨(R u104 Z2076 104),(R Z7085 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2872,Z7850,Z2872,Z2872⟩,Z3735⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5157 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1075 u81 81),Z6620,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2303,(R Z7229 u82 82),Z2303,Z2303⟩,Z3110⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u83 Z1369 83),(R Z6803 u88 88),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u104 Z2495 104),(R Z7520 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z555 79),Z6020,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6947 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R Z2699 u100 100),Z7677,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3524⟩,⟨⟨(R u79 Z745 79),Z6336,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2112,Z7105,Z2112,Z2112⟩,(R u49 Z2932 49),Z3774⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z5262 u32 32) u96 96),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z1179 u88 88),Z6710,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z7254 u82 82),Z2347,Z2347⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z378 u40 40),(R (R Z5743 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6829,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R u49 Z2542 49),(R Z7553 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),Z6088,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1822 36),Z6986,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),Z7732,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6416,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2144,Z7127,Z2144,Z2144⟩,Z2986,Z3863⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5309,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6737,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2377,(R Z7291 u82 82),Z2377,Z2377⟩,Z3201⟩,⟨⟨(R u65 Z440 65),(R (R Z5802 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,Z6870,Z1481,Z1481⟩,⟨(R Z2593 u82 82),Z7579,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3325⟩,⟨⟨Z692,Z6134,Z692,Z692⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7042 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2800 u102 102),Z7768,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3682⟩,⟨⟨(R u83 (R Z964 u81 81) 83),Z6482,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u108 Z2174 108),Z7159,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3023 63),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4853 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z6494,Z970,Z970⟩,⟨Z2181,Z7169,Z2181,Z2181⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5457 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1289 26),Z6744,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2386,Z7431,Z2386,Z2386⟩,Z3211⟩,⟨⟨(R u65 Z450 65),(R (R Z5812 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,Z6881,Z1492,Z1492⟩,⟨(R u113 Z2623 113),Z7596,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3380⟩,⟨⟨Z703,Z6156,Z703,Z703⟩,⟨(R Z2001 u40 40),(R Z7049 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z7795,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5116 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6570,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 Z2271 108),(R Z7215 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3095 u44 44)⟩,⟨⟨Z275,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z275,Z275⟩,⟨(R u26 Z1305 26),Z6783,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7506 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3227⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5982,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6904 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2680,Z7648,Z2680,Z2680⟩,Z3460⟩,⟨⟨Z721,(R Z6212 u82 82),Z721,Z721⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7092 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u104 Z2888 104),Z3758⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R (R Z5162 u38 38) u102 102),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6664,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2328,(R Z7237 u82 82),Z2328,Z2328⟩,Z3115⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u83 Z1381 83),Z6815,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u49 Z2514 49),(R Z7527 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u12 Z586 12),Z6027,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u36 Z1770 36),(R Z6955 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z7687,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3550⟩,⟨⟨(R u79 Z750 79),(R Z6364 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2121,Z7112,Z2121,Z2121⟩,(R u113 Z2952 113),Z3823⟩⟩,⟨⟨⟨Z173,(R (R Z5278 u38 38) u102 102),Z173,Z173⟩,⟨(R (R Z1204 u22 22) u32 32),Z6721,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2354,(R Z7266 u82 82),Z2354,Z2354⟩,(R u127 Z3166 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z5749 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6840,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7562 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z657 79),(R Z6104 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z7008,Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z7744,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3641⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6445,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2155,Z7136,Z2155,Z2155⟩,Z3003,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z6532,Z984,Z984⟩,⟨(R Z2210 u44 44),(R Z7201 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5462 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1293 26),(R Z6749 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2395 u102 102),Z7460,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3215⟩,⟨⟨(R u12 Z460 12),Z5824,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1496,(R Z6887 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2634 113),Z7611,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3399⟩,⟨⟨Z708,Z6166,Z708,Z708⟩,⟨(R u104 Z2007 104),(R Z7068 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z7814,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5141 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1051 86),Z6588,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7219 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u86 Z285 86),(R (R Z5661 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1309 26),(R Z6793 u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7511 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5992,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6909 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2688,Z7657,Z2688,Z2688⟩,Z3488⟩,⟨⟨(R u15 Z731 15),(R Z6230 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2102,Z7096,Z2102,Z2102⟩,(R u104 Z2899 104),Z3762⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z5188,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6692,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2338,(R Z7244 u82 82),Z2338,Z2338⟩,Z3124⟩,⟨⟨(R u79 Z346 79),(R (R Z5735 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1396 26),Z6820,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2526 113),(R Z7535 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z6054,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1810,Z6970,Z1810,Z1810⟩,⟨(R u113 Z2731 113),Z7696,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩,⟨⟨(R u79 Z755 79),Z6403,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2133 u97 97),Z7118,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2958 113),Z3831⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5283 u38 38) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1236 26),Z6728,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2361,(R Z7271 u82 82),Z2361,Z2361⟩,Z3189⟩,⟨⟨Z406,(R (R Z5791 u38 38) u102 102),Z406,Z406⟩,⟨Z1468,Z6846,Z1468,Z1468⟩,⟨(R u49 Z2551 49),Z7567,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z669,Z6119,Z669,Z669⟩,⟨(R (R Z1894 u33 33) u38 38),Z7026,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2781,Z7756,Z2781,Z2781⟩,Z3658⟩,⟨⟨(R u83 Z950 83),Z6450,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R u108 Z2163 108),Z7143,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3013 u90 90),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z6546,Z988,Z988⟩,⟨(R u108 Z2218 108),(R (R Z7205 u82 82) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3068⟩,⟨⟨Z249,(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),Z249,Z249⟩,⟨(R u26 Z1297 26),(R Z6753 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2399 u102 102),(R Z7492 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3219⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z5882,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R u26 Z1506 26),Z6891,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u36 Z2653 36),Z7632,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3436⟩,⟨⟨Z712,(R Z6184 u82 82),Z712,Z712⟩,⟨(R u104 Z2064 104),(R Z7082 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z7839,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5145 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),Z6600,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7226 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z300,Z5703,Z300,Z300⟩,⟨(R Z1363 u19 19),(R Z6797 u88 88),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7516 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),Z6008,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6915 u82 82),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2696 u100 100),Z7666,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z6310,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2108 u33 33),Z7101,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u49 Z2920 49),Z3769⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u83 Z1167 83),Z6704,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2343,(R Z7248 u82 82),Z2343,Z2343⟩,(R u127 Z3151 127)⟩,⟨⟨Z359,(R (R Z5740 u32 32) u96 96),Z359,Z359⟩,⟨(R u12 Z1404 12),Z6826,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 Z2534 113),(R Z7542 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z621 15),Z6064,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6978,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2739 113),Z7727,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),Z6410,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2141,Z7124,Z2141,Z2141⟩,(R u26 Z2980 26),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5303,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1274,(R Z6734 u88 88),Z1274,Z1274⟩,⟨(R Z2370 u38 38),(R Z7287 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3198⟩,⟨⟨(R u1 Z426 1),(R (R Z5799 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,Z6855,Z1478,Z1478⟩,⟨(R u113 Z2572 113),Z7575,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩,⟨⟨Z689,Z6128,Z689,Z689⟩,⟨Z1912,(R (R Z7039 u82 82) u88 88),Z1912,Z1912⟩,⟨(R u86 Z2792 86),Z7765,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3668⟩,⟨⟨(R u83 Z960 83),Z6458,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2170,Z7149,Z2170,Z2170⟩,(R Z3017 u90 90),(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1004 83),Z6560,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u108 Z2225 108),(R (R Z7211 u82 82) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3082⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5606 u32 32) u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1301 26),(R Z6760 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7501 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3223⟩,⟨⟨Z503,Z5970,Z503,Z503⟩,⟨(R u86 Z1534 86),Z6897,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u36 Z2666 36),Z7640,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3452⟩,⟨⟨Z716,(R Z6196 u82 82),Z716,Z716⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7086 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2880 u40 40),Z7851,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3745⟩⟩,⟨⟨⟨Z88,(R (R Z5158 u38 38) u102 102),Z88,Z88⟩,⟨(R u86 Z1110 86),Z6626,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2312,(R Z7232 u82 82),Z2312,Z2312⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z6805 u88 88),Z1370,Z1370⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7521 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z556 79),Z6022,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6948 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2700,Z7682,Z2700,Z2700⟩,Z3525⟩,⟨⟨(R u79 Z746 79),Z6338,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2113,Z7106,Z2113,Z2113⟩,(R u113 Z2940 113),Z3794⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5264 u32 32) u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1188,Z6713,Z1188,Z1188⟩,⟨Z2348,(R Z7255 u82 82),Z2348,Z2348⟩,(R u127 Z3162 127)⟩,⟨⟨Z380,(R (R Z5744 u32 32) u96 96),Z380,Z380⟩,⟨(R u12 Z1414 12),Z6830,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2543 49),(R Z7554 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z646 79),Z6090,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1828 36),Z6991,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,Z7735,Z2750,Z2750⟩,Z3632⟩,⟨⟨(R u15 Z767 15),Z6418,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2145,Z7128,Z2145,Z2145⟩,Z2992,Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5310,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6738,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2378,(R Z7292 u82 82),Z2378,Z2378⟩,Z3203⟩,⟨⟨(R u65 Z441 65),(R (R Z5805 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,Z6871,Z1482,Z1482⟩,⟨Z2594,Z7587,Z2594,Z2594⟩,Z3326⟩,⟨⟨Z694,Z6136,Z694,Z694⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7043 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2806,Z7775,Z2806,Z2806⟩,Z3683⟩,⟨⟨(R u83 (R Z965 u81 81) 83),Z6484,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u108 Z2175 108),Z7160,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3024 63),(R (R Z4802 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4855 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,Z6496,Z981,Z981⟩,⟨Z2182,Z7171,Z2182,Z2182⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5458 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1290 26),Z6745,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2387,Z7444,Z2387,Z2387⟩,Z3212⟩,⟨⟨(R u65 Z452 65),(R (R Z5813 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,Z6882,Z1493,Z1493⟩,⟨(R u113 (R u83 Z2624 83) 113),Z7597,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3392⟩,⟨⟨Z705,Z6158,Z705,Z705⟩,⟨(R Z2002 u40 40),(R Z7050 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z7796,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5127 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z6572,Z1023,Z1023⟩,⟨(R u108 Z2274 108),(R Z7216 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u86 Z276 86),(R (R Z5655 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1306 26),Z6784,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7508 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3228⟩,⟨⟨(R Z510 u90 90),Z5984,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6905 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,Z7649,Z2682,Z2682⟩,Z3462⟩,⟨⟨Z722,(R Z6220 u82 82),Z722,Z722⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7093 u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,(R u104 Z2891 104),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5163 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6670,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2329,(R Z7238 u82 82),Z2329,Z2329⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z341 79),(R (R Z5728 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u83 Z1382 83),Z6817,(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u49 Z2518 49),(R Z7528 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z6028,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R u36 Z1774 36),(R Z6956 u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2712 49),Z7688,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3564⟩,⟨⟨(R u79 Z751 79),(R Z6366 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2125,Z7114,Z2125,Z2125⟩,(R u113 Z2953 113),Z3828⟩⟩,⟨⟨⟨Z179,(R (R Z5280 u38 38) u102 102),Z179,Z179⟩,⟨(R Z1205 u22 22),Z6722,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2355,(R Z7268 u82 82),Z2355,Z2355⟩,Z3175⟩,⟨⟨(R u104 Z394 104),(R (R Z5750 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6842,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),(R Z7563 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z658 79),Z6112,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,Z7010,Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),Z7745,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3652⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6446,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2156,Z7137,Z2156,Z2156⟩,Z3005,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4870 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z6534,Z985,Z985⟩,⟨(R Z2211 u44 44),(R (R Z7202 u82 82) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5463 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1294 26),(R (R Z6750 u82 82) u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2396 u102 102),Z7467,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3216⟩,⟨⟨(R u26 Z465 26),Z5843,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1497,Z6888,Z1497,Z1497⟩,⟨(R u113 (R u83 Z2635 83) 113),Z7622,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3432⟩,⟨⟨Z709,Z6168,Z709,Z709⟩,⟨(R u104 Z2009 104),Z7071,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z7817,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5142 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1052 86),Z6590,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7223 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3101⟩,⟨⟨(R u86 Z287 86),(R (R Z5662 u32 32) u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1311 26),(R Z6794 u88 88),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7512 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5994,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6911 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2691,Z7658,Z2691,Z2691⟩,Z3489⟩,⟨⟨(R u15 Z735 15),(R Z6232 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2104 u33 33),Z7097,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u104 Z2902 104),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5211 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6696,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2340,(R Z7245 u82 82),Z2340,Z2340⟩,(R u63 Z3127 63)⟩,⟨⟨Z349,(R (R Z5736 u32 32) u96 96),Z349,Z349⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6821,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R u113 Z2527 113),(R Z7536 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z6056,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6971,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),Z7701,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3578⟩,⟨⟨(R u79 Z757 79),Z6404,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2134 u97 97),Z7119,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z2961,Z3832⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5284 u38 38) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1239 26),Z6730,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2364,(R Z7279 u82 82),Z2364,Z2364⟩,Z3194⟩,⟨⟨(R u1 Z414 1),(R (R Z5794 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1469,Z6847,Z1469,Z1469⟩,⟨(R u113 Z2568 113),Z7568,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z671,Z6120,Z671,Z671⟩,⟨(R (R Z1896 u33 33) u38 38),Z7033,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u86 Z2783 86),Z7758,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3661⟩,⟨⟨(R u83 Z951 83),Z6452,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u108 Z2164 108),Z7144,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3014 u90 90),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4875 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z989,Z6548,Z989,Z989⟩,⟨(R u108 Z2219 108),(R (R Z7206 u82 82) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3071⟩,⟨⟨Z258,(R (R Z5602 u32 32) u96 96),Z258,Z258⟩,⟨(R u26 Z1298 26),(R Z6754 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2400 u102 102),(R Z7497 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3220⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z5958,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1507 26),Z6892,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u36 Z2655 36),Z7633,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3437⟩,⟨⟨Z713,(R Z6188 u82 82),Z713,Z713⟩,⟨(R u104 Z2065 104),(R Z7083 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z7841,Z2855,Z2855⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5146 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1059 86),Z6608,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2295,(R Z7227 u82 82),Z2295,Z2295⟩,Z3108⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z6800 u88 88),Z1364,Z1364⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7518 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z550 79),Z6016,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1758,(R Z6916 u82 82),Z1758,Z1758⟩,⟨(R Z2697 u100 100),Z7674,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3510⟩,⟨⟨(R u79 Z743 79),Z6312,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2109 u33 33),Z7103,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u49 Z2921 49),Z3771⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z5260 u32 32) u96 96),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u83 Z1168 83),Z6706,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2344,(R Z7251 u82 82),Z2344,Z2344⟩,(R u127 Z3152 127)⟩,⟨⟨Z365,(R (R Z5741 u32 32) u96 96),Z365,Z365⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6827,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7543 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3264⟩,⟨⟨(R u15 Z622 15),Z6066,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),Z6979,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2743 113),Z7729,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩,⟨⟨(R u15 Z762 15),Z6412,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2142,Z7125,Z2142,Z2142⟩,(R u26 Z2981 26),Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5307,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1277,Z6735,Z1277,Z1277⟩,⟨(R Z2373 u38 38),(R Z7289 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3199⟩,⟨⟨(R u65 Z434 65),(R (R Z5800 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,Z6860,Z1479,Z1479⟩,⟨(R u113 Z2573 113),Z7577,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3321⟩,⟨⟨Z690,Z6130,Z690,Z690⟩,⟨Z1913,(R Z7040 u82 82),Z1913,Z1913⟩,⟨(R u86 Z2794 86),Z7766,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3670⟩,⟨⟨(R u83 Z961 83),Z6460,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2172,Z7150,Z2172,Z2172⟩,Z3018,(R (R Z4773 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1005 83),Z6564,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2230,(R (R Z7212 u82 82) u88 88),Z2230,Z2230⟩,Z3086⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5607 u32 32) u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1302 26),(R Z6761 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7502 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3224⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5972,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u86 Z1535 86),Z6899,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u36 Z2667 36),Z7642,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3454⟩,⟨⟨Z718,(R Z6198 u82 82),Z718,Z718⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7087 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2883 u40 40),Z7852,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5159 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1111 86),Z6628,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2318,(R Z7234 u82 82),Z2318,Z2318⟩,Z3112⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z6806,Z1371,Z1371⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7522 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z557 79),Z6024,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6949 u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2701 49),Z7683,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3536⟩,⟨⟨(R u79 Z747 79),Z6340,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2115,Z7107,Z2115,Z2115⟩,(R u113 Z2943 113),Z3810⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5265 u32 32) u96 96),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1189,(R Z6714 u82 82),Z1189,Z1189⟩,⟨Z2349,(R Z7256 u82 82),Z2349,Z2349⟩,(R u127 Z3163 127)⟩,⟨⟨(R u104 Z383 104),(R (R Z5745 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1429,Z6835,Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7555 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),Z6092,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1834 36),Z6992,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2753,Z7737,Z2753,Z2753⟩,Z3635⟩,⟨⟨(R u79 Z786 79),Z6436,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2146,Z7131,Z2146,Z2146⟩,Z2994,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5432 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6739,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2380,(R Z7399 u88 88),Z2380,Z2380⟩,Z3208⟩,⟨⟨(R u65 Z446 65),(R (R Z5807 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1483,Z6873,Z1483,Z1483⟩,⟨(R u49 Z2597 49),Z7589,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3372⟩,⟨⟨Z695,Z6138,Z695,Z695⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7044 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),Z7791,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨(R u83 (R Z966 u81 81) 83),Z6486,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u108 Z2176 108),Z7162,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 Z3025 63),(R (R Z4827 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4856 u32 32) u96 96),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z982,Z6500,Z982,Z982⟩,⟨Z2187,Z7172,Z2187,Z2187⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5460 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1291 26),Z6746,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2390,Z7450,Z2390,Z2390⟩,Z3213⟩,⟨⟨Z455,(R (R Z5814 u38 38) u102 102),Z455,Z455⟩,⟨Z1494,Z6883,Z1494,Z1494⟩,⟨(R u113 Z2632 113),Z7602,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3394⟩,⟨⟨Z706,Z6160,Z706,Z706⟩,⟨(R u104 Z2004 104),(R Z7051 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z7804,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6578,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 Z2280 108),(R Z7217 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u86 Z281 86),(R (R Z5659 u32 32) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1307 26),Z6790,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7509 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3229⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5988,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6906 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z7650,Z2684,Z2684⟩,Z3463⟩,⟨⟨Z723,(R Z6222 u82 82),Z723,Z723⟩,⟨Z2083,(R Z7094 u88 88),Z2083,Z2083⟩,Z2896,Z3760⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z5164 u38 38) u102 102),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6672,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2330,(R Z7240 u82 82),Z2330,Z2330⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z343 79),(R (R Z5731 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z6818,Z1390,Z1390⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7529 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z6032,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1808,(R Z6957 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z7693,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3572⟩,⟨⟨(R u79 Z752 79),(R Z6368 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2130 u97 97),Z7115,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u113 Z2955 113),Z3829⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5281 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6725,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2358,(R Z7269 u82 82),Z2358,Z2358⟩,Z3177⟩,⟨⟨(R u104 Z397 104),(R (R Z5751 u32 32) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6844,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z7565 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z659 79),(R Z6116 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7023,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7747,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3654⟩,⟨⟨(R u83 Z948 83),Z6447,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R Z2159 u44 44),Z7141,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3008,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4871 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z6536,Z986,Z986⟩,⟨(R Z2214 u44 44),(R (R Z7203 u82 82) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3062 127)⟩,⟨⟨Z244,Z5484,Z244,Z244⟩,⟨(R u26 Z1295 26),(R Z6751 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2397,(R Z7489 u88 88),Z2397,Z2397⟩,Z3217⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z5854,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1499,Z6889,Z1499,Z1499⟩,⟨(R u113 (R u83 Z2636 83) 113),Z7627,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3433⟩,⟨⟨Z710,(R Z6174 u82 82),Z710,Z710⟩,⟨(R u104 Z2010 104),Z7080,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z7837,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5143 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1053 86),Z6592,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7224 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u86 Z290 86),(R (R Z5675 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1341,(R Z6795 u88 88),Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R Z7513 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5996,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6913 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2694 u100 100),Z7659,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3491⟩,⟨⟨(R u15 Z737 15),Z6298,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2105 u33 33),Z7098,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R Z2907 u88 88),Z3764⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z5236 u32 32) u96 96),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1129,Z6700,Z1129,Z1129⟩,⟨Z2341,(R Z7246 u82 82),Z2341,Z2341⟩,(R u63 Z3128 63)⟩,⟨⟨Z353,(R (R Z5737 u32 32) u96 96),Z353,Z353⟩,⟨(R u26 Z1398 26),Z6823,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2530 113),(R Z7538 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z618,Z6060,Z618,Z618⟩,⟨(R (R Z1813 u97 97) u100 100),Z6972,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2733 113),Z7702,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3579⟩,⟨⟨Z758,Z6407,Z758,Z758⟩,⟨(R Z2135 u97 97),Z7120,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z2965,Z3847⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5294,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1242 26),(R Z6731 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2367,(R Z7280 u82 82),Z2367,Z2367⟩,Z3195⟩,⟨⟨(R u1 Z415 1),(R (R Z5797 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z6848,Z1470,Z1470⟩,⟨(R u113 Z2569 113),Z7569,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R Z3316 u96 96)⟩,⟨⟨Z676,Z6123,Z676,Z676⟩,⟨(R Z1897 u33 33),Z7034,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u86 Z2788 86),Z7763,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3665⟩,⟨⟨(R u83 Z952 83),Z6454,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u108 Z2165 108),Z7146,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3015 u90 90),Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5062 u32 32) u96 96),Z35,Z35⟩,⟨Z990,Z6556,Z990,Z990⟩,⟨(R u108 Z2223 108),(R (R Z7207 u82 82) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3073⟩,⟨⟨(R Z268 u22 22),(R (R Z5604 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1299 26),(R Z6755 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2401,(R Z7498 u88 88),Z2401,Z2401⟩,Z3221⟩,⟨⟨(R u26 Z478 26),Z5959,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1510,Z6893,Z1510,Z1510⟩,⟨(R u36 Z2664 36),Z7634,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3439⟩,⟨⟨Z714,(R Z6192 u82 82),Z714,Z714⟩,⟨(R u104 Z2066 104),(R Z7084 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z7842,Z2859,Z2859⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5147 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,Z6616,Z1063,Z1063⟩,⟨Z2300,(R Z7228 u82 82),Z2300,Z2300⟩,(R u108 Z3109 108)⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1366 u19 19),(R Z6802 u88 88),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R u104 Z2494 104),(R Z7519 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z551 79),Z6018,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6932 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2698 u100 100),Z7675,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3517⟩,⟨⟨(R u79 Z744 79),Z6316,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2110,Z7104,Z2110,Z2110⟩,(R u49 Z2926 49),Z3773⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z5261 u32 32) u96 96),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u83 Z1174 83),Z6708,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2345,(R Z7253 u82 82),Z2345,Z2345⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z375 u40 40),(R (R Z5742 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1409 26),Z6828,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2541,(R Z7545 u88 88),Z2541,Z2541⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z634 15),Z6068,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1821 36),Z6981,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),Z7731,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6414,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2143,Z7126,Z2143,Z2143⟩,(R u26 Z2984 26),Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5308,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z6736,Z1280,Z1280⟩,⟨(R Z2374 u38 38),(R Z7290 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3200⟩,⟨⟨(R u65 Z437 65),(R (R Z5801 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,Z6862,Z1480,Z1480⟩,⟨(R u113 Z2575 113),Z7578,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3324⟩,⟨⟨Z691,Z6132,Z691,Z691⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7041 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u86 Z2797 86),Z7767,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3680⟩,⟨⟨(R u83 Z963 83),Z6464,(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u108 Z2173 108),Z7151,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3019 63),(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5069,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1006 83),Z6566,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2241,(R (R Z7213 u82 82) u88 88),Z2241,Z2241⟩,Z3089⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5621 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1303 26),(R Z6762 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7503 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3225⟩,⟨⟨(R Z507 u76 76),(R Z5974 u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1536,Z6900,Z1536,Z1536⟩,⟨Z2669,Z7643,Z2669,Z2669⟩,Z3456⟩,⟨⟨Z719,(R Z6200 u82 82),Z719,Z719⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7089 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R Z2884 u40 40),Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5160 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),Z6660,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2326,(R Z7235 u82 82),Z2326,Z2326⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u83 Z1375 83),Z6807,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u49 Z2510 49),(R Z7523 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z562 u76 76),Z6025,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6950 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2705 49),Z7684,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3540⟩,⟨⟨(R u79 Z748 79),Z6346,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2116,Z7108,Z2116,Z2116⟩,(R u113 Z2946 113),Z3813⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5266 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1192,(R Z6717 u88 88),Z1192,Z1192⟩,⟨Z2351,(R Z7262 u82 82),Z2351,Z2351⟩,(R u127 Z3164 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z5747 u32 32) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6836,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z7556 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z648 79),Z6100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6998,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2774 u38 38),Z7739,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩,⟨⟨(R u79 Z788 79),Z6438,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2153,Z7133,Z2153,Z2153⟩,Z2997,Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5443 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6740,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2381,(R Z7401 u88 88),Z2381,Z2381⟩,Z3209⟩,⟨⟨(R u65 Z447 65),(R (R Z5810 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,Z6878,Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z7593,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3375⟩,⟨⟨Z697,Z6140,Z697,Z697⟩,⟨(R Z1923 u97 97),(R Z7045 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2815 63),Z7793,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨(R u83 (R Z967 u81 81) 83),Z6488,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u108 Z2177 108),Z7167,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3037 63),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31768 ok31768)
