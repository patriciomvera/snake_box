import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 8265096187314162008080) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 1008919572671742004) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 9002893903664964468772) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 22541666230281) (lf 981874338628845584) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 123151745286168) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 136347764326464) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 103366441533496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512712200) (lf 4295393315) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 33538661834773) (lf 9150539916047970631720) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 97865930522636) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846250203) (lf 103366038880306) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684845205) (lf 837748699420622864) (lf 12684845205) (lf 12684845205)) (node (lf 136351858475176) (lf 7896026214343152943150) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 7674647256766074994708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 115461874925636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 819747494782369816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362498449544) (lf 123152819290164) (lf 114362498449544) (lf 114362498449544)) (node (lf 15772246187) (lf 9003056033251550101540) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 13086752792) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 123153624596504) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 1008922873085821012) (lf 7584096337) (lf 7584096337)) (node (lf 136355885498596) (lf 1540156) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570207763) (lf 13087244340) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 7822203208151649861676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 8707691942095406694412) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 9003001997752602951730) (lf 1007727) (lf 1007727))) (node (node (lf 990879889287708812) (lf 756683909751963664) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 103916399583387) (lf 1008901980485582894) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 8707809040083765051412) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 114362765934666) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 94566321848344) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173196812426) (lf 102262098100282) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 8560172046994641551398) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1116985077504344104) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 9150368779262130241576) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 90169080578056) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 1622086) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 119857706909760) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 837764097012875308) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 8707800028486463782924) (lf 1810525) (lf 1810525)) (node (lf 8658034785) (lf 8117504242315940200504) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 783705507516235792) (lf 1237135) (lf 1237135)) (node (lf 68723570860085) (lf 963865986091106350) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 103365099356196) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 127558113624156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 119852807651352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787917) (lf 981901273039798336) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323242064) (lf 97867943788586) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956871) (lf 94568939749420) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7822257249148155150376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 97865662087176) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 134154512400466) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 1117009268907638868) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 1008900882047959084) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 8560036929110215540756) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 9002947960054632546364) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 837748703850086416) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 100063880069172) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 8117369123332002562084) (lf 16577781959) (lf 16577781959)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 963849493416689680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 981901273039798324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8117477209723059650596) (lf 1925227) (lf 1925227))) (node (node (lf 9731907719) (lf 1116982327450206224) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 1008919572671741976) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071971074416656582) (lf 954876379022393422) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329415221) (lf 114361557975096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520417976457) (lf 113262784528436) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 963862687556223016) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 111060070252556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727732019261) (lf 107764085456946) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14832607387) (lf 963849490866044944) (lf 14832607387) (lf 14832607387)) (node (lf 33539064487979) (lf 837765192497971246) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 92366493253656) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557309071496) (lf 8322416692) (lf 127557309071496) (lf 127557309071496)) (node (lf 7584194667) (lf 101166210285606) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 136352529055768) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 6420241649148895789096) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 1008926170815397978) (lf 15101206735) (lf 15101206735)) (node (lf 136355885383892) (lf 134153036005436) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 94562295382060) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696388745191374874) (lf 8707709956493916209164) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105591) (lf 8117414170323392626744) (lf 2105591) (lf 2105591))) (node (node (lf 990895282853150860) (lf 774698304234946576) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 138001260109979) (lf 7822347324439237607470) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 129752305074196) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 129755928952906) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 927837185984806936) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529803) (lf 954865383906115642) (lf 7315529803) (lf 7315529803)) (node (lf 7584210991) (lf 134151559610406) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021453) (lf 94568939159596) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 92363272126504) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 97865662087176) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 1654858) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 10939662400) (lf 3691192343) (lf 3691192343)) (node (lf 1107986675685179542) (lf 1116987273641459756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869909) (lf 134149814779916) (lf 6241869909) (lf 6241869909)) (node (lf 8657838145) (lf 120958627840056) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346521) (lf 837748699420852240) (lf 4362346521) (lf 4362346521)) (node (lf 68723839311917) (lf 1008901981559586862) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369543845) (lf 114360215797796) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 134155988795496) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 756694357259911184) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 8321925144) (lf 129204361732267) (lf 129204361732267)) (node (lf 7315431437) (lf 116556554731584) (lf 7315431437) (lf 7315431437)) (node (lf 7852679251) (lf 7674755355251759988778) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 95668450885678) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 1008898681950699560) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 115457848393736) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284712) (lf 1998964) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 119857707090010) (lf 1269787) (lf 1269787)) (node (lf 31339638497305) (lf 94566322405420) (lf 31339638497305) (lf 31339638497305)) (node (lf 12987084341976316379168) (lf 103364025614356) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3326217) (lf 129754989428796) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 981863889644290064) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 102262098051124) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 101166076067876) (lf 1908841) (lf 1908841)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 9150593946049359642640) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077639) (lf 116556554731572) (lf 15638077639) (lf 15638077639)) (node (lf 16040960235) (lf 115459727441956) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 107213658325016) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723173) (lf 1008922871206674456) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071970524325265550) (lf 1117005965339525198) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727329300533) (lf 127555697705016) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 720655664502898824) (lf 123156241842228) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638464533) (lf 1008898683024703528) (lf 31339638464533) (lf 31339638464533)) (node (lf 1540295949585793046) (lf 127552744914956) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 68726792364093) (lf 111062620389426) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684894349) (lf 1116971880478343184) (lf 12684894349) (lf 12684894349)) (node (lf 67623924949035) (lf 8264979110216524578862) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9003002007648207601732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 94561490010136) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979639883) (lf 1008906378532094006) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 114360350015526) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624500363) (lf 837761900606865448) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 7600833269868454576168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159329751184) (lf 136347764326512) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986896983) (lf 1605700) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 927843788759089210) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 94565516607532) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139083) (lf 8117450174931155845132) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 7674728341350577111096) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 774698309066784784) (lf 221199) (lf 221199)) (node (lf 1126003273486450842) (lf 7896161322331974303790) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 120960238452816) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 95665028186136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5033730061) (lf 102262903799866) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 107763548586026) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 94568939257900) (lf 1140973579) (lf 1140973579)) (node (lf 96218677297294) (lf 92366493351976) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929206032956583854226) (lf 108860778528776) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 134153975529546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 10939760704) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 927836089560449068) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 6936714443421567451156) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 9003002001051137835064) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 1008885487811067920) (lf 6510092321) (lf 6510092321)) (node (lf 12685099180) (lf 95665834033198) (lf 12685099180) (lf 12685099180)) (node (lf 7047274535) (lf 129753378816036) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 13355901063) (lf 107212047810576) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 100063074762776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 119854284357696) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 107764085456946) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 954858784151855150) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 7822347321140702724136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785941) (lf 90169349013516) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315186360) (lf 129757942218856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1532059) (lf 123158389555296) (lf 1532059) (lf 1532059)) (node (lf 66524816023593) (lf 95661807009838) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589652176) (lf 1212436) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457297) (lf 7674755369545411149892) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 79173159223312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 116553870213172) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 103365099356196) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1116971880747565072) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366537) (lf 1008926169741606964) (lf 14027366537) (lf 14027366537)) (node (lf 16040943819) (lf 134151425392676) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 10939170840) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 1008926169741606936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465169) (lf 9150548947436481200212) (lf 5436465169) (lf 5436465169)) (node (lf 112434676543674628493180980) (lf 108864268189756) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233928) (lf 136352529055796) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299813) (lf 92367299149864) (lf 64325524299813) (lf 64325524299813)) (node (lf 135254360342678) (lf 7453286323483111211020) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792889672121417788) (lf 120958225186866) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832279693) (lf 756683906530738192) (lf 14832279693) (lf 14832279693)) (node (lf 11585104750433446215706) (lf 927837185984954414) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925283) (lf 111060607123476) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 115462009143366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 954857684640038936) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314768011) (lf 954863184077553718) (lf 129207314768011) (lf 129207314768011)) (node (lf 130307833233580) (lf 129753513033766) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140957189) (lf 1008898681950502947) (lf 1140957189) (lf 1140957189)) (node (lf 8707709974640019669132) (lf 774711502401011752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 63228026183699) (lf 81372987424776) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 134153572876356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 113262784528448) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7822239236948668891180) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 8117477196528920117260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067569) (lf 7674755362948341383224) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 7600842263873569800208) (lf 1319063) (lf 1319063)) (node (lf 35738222026805) (lf 9150539919346505515054) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 93469494558756) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 120960372670546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 102258474123288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241787973) (lf 113257214492736) (lf 6241787973) (lf 6241787973)) (node (lf 62129856946281) (lf 1392682) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 981891932693938220) (lf 5301723147) (lf 5301723147)) (node (lf 1071952929991475342) (lf 7822239234749645635624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045651) (lf 120955406614536) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 127557308317776) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 113260637323342) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558553) (lf 954857687324721196) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 90169885884436) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 8707746011679214305340) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 819734301314039824) (lf 303139) (lf 303139)) (node (lf 1441222253865304096) (lf 954863182198259764) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15638257863) (lf 7231925407792333471780) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 13745036271623) (lf 107212047908880) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695816810658) (lf 102262903357464) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858300615) (lf 1117015860944044096) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 1458226) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 95668451278894) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339638579237) (lf 927833890537193512) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 8117306059743079727116) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 7674674294856513683506) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 774698303697911824) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297257) (lf 1116988373152989230) (lf 136901614297257) (lf 136901614297257)) (node (lf 140752589553824) (lf 134150351650836) (lf 140752589553824) (lf 140752589553824)) (node (lf 3277077) (lf 8707773037675025088580) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 927820695592353808) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 7516717108) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 107763145932836) (lf 16712016103) (lf 16712016103)) (lf 3277139))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 954842293356625936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 113257214492724) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 9002902910864219226148) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061023700435124228) (lf 981891930814890000) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 7516717080) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 8265096221399022469198) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 10939269172) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299827) (lf 954855488301465640) (lf 64325524299827) (lf 64325524299827)) (node (lf 990909030104334484) (lf 101164465455116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 8117414167024857743410) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832328853) (lf 79169132363792) (lf 14832328853) (lf 14832328853)) (node (lf 136351858475176) (lf 8264961095818015064110) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8117513256112264724548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 92363272028184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476048404616) (lf 1117015860944044084) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9224444023324234301610) (lf 9003074047650059616292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 123156241842200) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 136347495825432) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223377) (lf 1117009263874408532) (lf 6510223377) (lf 6510223377)) (node (lf 136355885498580) (lf 120958896275516) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570453523) (lf 100066497396790) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 783720901484331052) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 7231970430594467725324) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 9003056040948131495986) (lf 974959) (lf 974959))) (node (node (lf 990895282853200020) (lf 9150341744470226436112) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 138001394393259) (lf 95665028333614) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 9002956945263654748180) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 8117504252211544850506) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 95661001654296) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 102262903406650) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 108862791794726) (lf 7584211051) (lf 7584211051))) (node (node (lf 11610988683) (lf 1116999921246863400) (lf 11610988683) (lf 11610988683)) (node (lf 1360112928808026126) (lf 783718702461075496) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 133605361361107) (lf 9002749773083725561864) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 120959567364166) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 119859854393408) (lf 14295408773) (lf 14295408773)) (node (lf 828762948696850582) (lf 954857684640202796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 115458116829196) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034753) (lf 8707800052675719594040) (lf 8658034753) (lf 8658034753))) (node (node (lf 87971266216078) (lf 9150368766067990708240) (lf 87971266216078) (lf 87971266216078)) (node (lf 68723570860077) (lf 8265123225404600696878) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 107763145932836) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 129757136912476) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 123151745187864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315529741) (lf 1008922871206674496) (lf 7315529741) (lf 7315529741)) (node (lf 13577380161132323209296) (lf 7674674290458467172394) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745239183) (lf 95668450787374) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 8264979106917989695528) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 9002812823478508863496) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 1802332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 116561319788628) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953542185) (lf 9150593961442522431532) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337444088905808) (lf 93468420816916) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3178761) (lf 115461338054716) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 927820693310537744) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 102258876825652) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 9002812838871671652388) (lf 16577781927) (lf 16577781927)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 8265123208911926280208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027382981) (lf 1008922871206674484) (lf 14027382981) (lf 14027382981)) (node (lf 7315742795) (lf 114360215797796) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 89619862355984) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723179) (lf 113257214492696) (lf 59927477723179) (lf 59927477723179)) (node (lf 936862535504150670) (lf 8265123242996786741326) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 115461069619256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 116559171977268) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 8265123222106065813544) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 9002893911361545863218) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805747853) (lf 981863889643962384) (lf 10805747853) (lf 10805747853)) (node (lf 33539064422427) (lf 7600896323561772761134) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 103364025614356) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 134153572876356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1116985074618007576) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 136347764326452) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 103365233573926) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 774711505823563816) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 774711498374479912) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 119855089844314) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 108864805060676) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 100066497790006) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 927836086473228332) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696388745191309338) (lf 7453367388276404027404) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105583) (lf 8707709980683172020280) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 774698305040252944) (lf 270363) (lf 270363)) (node (lf 138001260044443) (lf 8265069182209072152622) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 134150351650836) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 134153975529546) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 954858784151683096) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436432397) (lf 8265123232001670463546) (lf 5436432397) (lf 5436432397)) (node (lf 7449731119) (lf 97867943788586) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988677) (lf 107213926858796) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 954855485616848936) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 101164197019656) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 120959835799626) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 13087146048) (lf 5838675991) (lf 5838675991)) (node (lf 1107986125593821334) (lf 94566322012204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605909) (lf 8707854071681992327180) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018081) (lf 129754720993336) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830169) (lf 79169132593168) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 9150593962542034059310) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041038983332) (lf 1343524) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 134156257230956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 774708755769425936) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 100059853537304) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315628045) (lf 117655261069376) (lf 7315628045) (lf 7315628045)) (node (lf 7852679219) (lf 129753781469226) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 107214061174830) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 92366493450280) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509764628) (lf 129751499767816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812360888) (lf 127558113624156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 119859854671962) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119913) (lf 1116987273910353964) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585337444088807456) (lf 107762072190996) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3244301) (lf 134153036005436) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1008885487811166224) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1116994970222805044) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 9002839860469435924516) (lf 66528037642343) (lf 66528037642343)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 1008885489690476560) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027382921) (lf 117655261069364) (lf 14027382921) (lf 14027382921)) (node (lf 16846266603) (lf 120957285662756) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342585993) (lf 94568939094040) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 116555749425176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 113258020077646) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 129754720993336) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 123158389325876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 9150593959243499175976) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 129751768203276) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 114361155321906) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832377997) (lf 79173158895632) (lf 14832377997) (lf 14832377997)) (node (lf 11584825526706189451290) (lf 837765195719196718) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892515) (lf 8117450179329202356244) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8707908145663846449220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 819749693805658136) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 100063074844726) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389500973) (lf 1359910) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 92369916002344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 7822194198753371848744) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 6051198663690790535176) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 120959433146436) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 1008908582051905594) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 1116987273641361452) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733373595) (lf 8707745985290935238668) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754267586798) (lf 107764488110136) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 188431) (lf 783705503489703952) (lf 188431) (lf 188431)) (node (lf 1126003273486385306) (lf 8043735274921919152174) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852564517) (lf 93469494558756) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 129756331606096) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 1116988373152940056) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315628107) (lf 954876376337989696) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 108863060230186) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 107213926957100) (lf 1140973575) (lf 1140973575)) (node (lf 130853629149350) (lf 1116985074618105896) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929206034056095482002) (lf 111059801817096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 115462680232016) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 13087244352) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813337) (lf 8265096202707324796972) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 7231862348601457147924) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 9003074058645175894072) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 79172353818640) (lf 1319057) (lf 1319057)) (node (lf 1441187618913452064) (lf 1116988373421981742) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6912794663) (lf 134151425392676) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 1116992771199516696) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 1117012562409111616) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 108863597101106) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 1008901980485435427) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 8265069178910537269288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319301) (lf 7231862344203410636812) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410180968632) (lf 134155988795496) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1794203) (lf 136350381572208) (lf 1794203) (lf 1794203)) (node (lf 66524816023577) (lf 954858784151732270) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709823778976) (lf 120956211920916) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490065) (lf 111063828348996) (lf 3490065) (lf 3490065))) (node (node (lf 88255274414891845003001860) (lf 7822347307946563190800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295801989) (lf 117653516058676) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 8117414159328276348964) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 774711497837576216) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637979273) (lf 119854284357684) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 8707854084876131860516) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 100066497314840) (lf 5033271307) (lf 5033271307)) (node (lf 11068532865973856010252) (lf 119855089664024) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192783) (lf 981901274516242516) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641320661) (lf 111063291478076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936836693155217544) (lf 8321925155) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325524299797) (lf 1116985074887098408) (lf 64325524299797) (lf 64325524299797)) (node (lf 135254360244374) (lf 7231952416195958210572) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792886373586534460) (lf 127555295051826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832607381) (lf 7600815242275805528080) (lf 14832607381) (lf 14832607381)) (node (lf 103916399648939) (lf 954858784151830574) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 129755660517446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 1008900880973791256) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212802) (lf 1116992771468492854) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906717868) (lf 134151559610406) (lf 15906717868) (lf 15906717868))) (node (node (lf 3020038157) (lf 1008898686447255592) (lf 3020038157) (lf 3020038157)) (node (lf 1062952877763625100) (lf 774711503206318120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102158438020455122562727954) (lf 9002677715489687502856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 111063962566726) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 116561319460928) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 819749697698054188) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020867820241050) (lf 8707773006888699510796) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067553) (lf 8117477220718175928376) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 7822203192758487072784) (lf 1319055) (lf 1319055)) (node (lf 35738222026797) (lf 954858786836348974) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 8117333094534983532580) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 129756465823826) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 4295393304) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7315529797) (lf 1117005965339246656) (lf 7315529797) (lf 7315529797)) (node (lf 62129722695761) (lf 120957688315946) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723143) (lf 1008900885470511148) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 819747498674798632) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 127552476479496) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554793) (lf 129756331606096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870385950048390) (lf 113260637421646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 963864885774172204) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 9002749779680795328532) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 111063291478076) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 1441222253865271328) (lf 1008906378532012084) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 15638257831) (lf 7305712384087305895972) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 22541129293831) (lf 927831143100301328) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633859947400709554314) (lf 113254932676632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967755) (lf 123153624596544) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 120958225186866) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389073414974177288) (lf 1116988376039227438) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 7896161319033439420456) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 8707601870102859120652) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 101167015591986) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 783705503086870544) (lf 14698111115) (lf 14698111115)) (node (lf 12416630952) (lf 95665833541678) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 6936777493816350752788) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 114362363281476) (lf 3293461) (lf 3293461))) (node (node (lf 774711505958748292) (lf 9150512881256066826256) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027736546106338197510) (lf 136347495432244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 8117450188125295378468) (lf 136904835915945) (lf 136904835915945)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150539902853831098384) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1117005965339246644) (lf 15503909063) (lf 15503909063)) (node (lf 16712016041) (lf 7674755351953225105444) (lf 16712016041) (lf 16712016041))) (node (node (lf 9740061028098481635332) (lf 1008895936393117712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 136347495432216) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 954876378217087054) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306159701) (lf 108863999754296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059469) (lf 4496818228) (lf 114908697059469) (lf 114908697059469)) (node (lf 29140480991253) (lf 8265105207707556298792) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 103363488743436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846119099) (lf 9002857882564526833714) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684845197) (lf 927820693310210064) (lf 12684845197) (lf 12684845197)) (node (lf 16644513960) (lf 819750797209681966) (lf 16644513960) (lf 16644513960)) (node (lf 1925349) (lf 9002812830075578630164) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9002956971651933814852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 954855485616750616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556637982856) (lf 123153624596532) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 10939662360) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 8322416664) (lf 130304812884139) (lf 130304812884139)) (node (lf 7583965201) (lf 116556554960980) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004498644) (lf 127555966140476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 107214598045750) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 819749693805723692) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 7453331359479384997900) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720445434587955310) (lf 7674692312553558081592) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 990895282853200012) (lf 756683910557270032) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 102816351084699) (lf 1116988373153087534) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 120956211920916) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 8707800062571324244042) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 837765192095219736) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436432453) (lf 8265096210403906191418) (lf 5436432453) (lf 5436432453)) (node (lf 7584211047) (lf 115459861659686) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940485) (lf 92369916493864) (lf 9731940485) (lf 9731940485)) (node (lf 1360147563759878158) (lf 819747494782468136) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 120410819158163) (lf 91268592222216) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 127556637229126) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 123156241842240) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685277862) (lf 1008900880973955116) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321755) (lf 120955675049996) (lf 6510321755) (lf 6510321755)) (node (lf 8657969249) (lf 9002947957855609290808) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 783705508321542160) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 981880383795314734) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 108862657576996) (lf 16443547845) (lf 16443547845)) (node (lf 3277117) (lf 134155183489116) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 7516618776) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315628101) (lf 116555749425216) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132188991568) (lf 7453367404769078444074) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892722831) (lf 107214061076526) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 927833887450071080) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 101164197019656) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238713) (lf 1900648) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598996) (lf 117658683834454) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542169) (lf 1008900882853265452) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401323032608) (lf 97866467393556) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211529) (lf 120958896275516) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 954842291477413904) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 954865381221548084) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6936804524210208047140) (lf 15503777959) (lf 15503777959)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 981863891926204432) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637995717) (lf 116555749425204) (lf 15637995717) (lf 15637995717)) (node (lf 7315742763) (lf 8117504231320823922724) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 107212048400400) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 1117005965339246616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071971074416656526) (lf 1008919573745631310) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867061) (lf 1507384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817677) (lf 116561319460916) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538930286613) (lf 981877085260431400) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003847) (lf 1146892) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 108863597101106) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684894357) (lf 1008885487810838544) (lf 12684894357) (lf 12684894357)) (node (lf 67624059232299) (lf 7896044228741662457902) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 9002857866071852417044) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 8560280149878373056580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 92367298560024) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107553867) (lf 954863182198341686) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 107763280150566) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 92369915904040) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 6715389554328785485864) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 1117015860944175200) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147479) (lf 111063828348996) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 102265520652346) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 954857684640104492) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 7674728317161321299980) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 9002857885863061717048) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 8264916043329066860560) (lf 270351) (lf 270351)) (node (lf 846779546229620890) (lf 9150512897748741242926) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 9003001981259928535060) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 8707854105766852788298) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 981880382318559256) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241738821) (lf 1008908578629353530) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 101166478721066) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 819749701120606252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 963862685005807656) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 103363220307976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393833) (lf 127556905664586) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 136350381572160) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 8265069181109560524844) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 90169885884436) (lf 8389369947) (lf 8389369947)) (node (lf 17249009888) (lf 134152767569976) (lf 17249009888) (lf 17249009888))) (node (node (lf 4362346513) (lf 927820693310439440) (lf 4362346513) (lf 4362346513)) (node (lf 11658900734477227950124) (lf 1008901982364893230) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1892455) (lf 120957285662756) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 9003074078436385194076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 954863182198259736) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124504285802479628) (lf 117656066375744) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7718199347) (lf 101167015591986) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 954858784151683107) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 1116985074618204200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 81373255860236) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284664) (lf 129757136912476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 123156241973344) (lf 1269907) (lf 1269907)) (node (lf 66524279119897) (lf 819750793317351470) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345474257) (lf 111060607123476) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375377) (lf 9003002003250161090620) (lf 3375377) (lf 3375377))) (node (node (lf 88253503491431971867082756) (lf 79172353916944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 102262903357492) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7453331372673524531236) (lf 66528037642341) (lf 66528037642341)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 1116971880479064080) (lf 127005875314855) (lf 127005875314855)) (node (lf 15637995657) (lf 1117010363385823284) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091))) (node (node (lf 756683911430455428) (lf 107213926793240) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723149) (lf 1117009263874179096) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223439) (lf 1117005965608026190) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389332) (lf 134152767569976) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936828446616682632) (lf 10939662388) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1008898683830009896) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254360342726) (lf 134149814779916) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672658419772) (lf 9002947954557074407474) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607393) (lf 756683905725431824) (lf 14832607393) (lf 14832607393)) (node (lf 11585104750433446281258) (lf 9150422825756193669166) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990891) (lf 9002893894868871446548) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 9003056050843736145988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 94562295316504) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 1116992771199598646) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906717924) (lf 120957419880486) (lf 15906717924) (lf 15906717924))) (node (node (lf 1155085) (lf 107213658521640) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8043555127638289121320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 50033618231379) (lf 81372987424776) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 127556503011396) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 102265521045562) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 94566321913900) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003407855819) (lf 7674755338759085572108) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 8117450199120411656248) (lf 2105473) (lf 2105473))) (node (node (lf 1288047087359016974) (lf 6862972500923845558288) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1126002723126591642) (lf 8265096203806836424750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 7453250307880231714852) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 134154378182736) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 95665833492504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6241738765) (lf 981897974504865856) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 114360618450986) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 927836092177694764) (lf 3154255887) (lf 3154255887)) (node (lf 130853629149326) (lf 92367298658344) (lf 130853629149326) (lf 130853629149326)) (node (lf 1744981) (lf 114358336749576) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943288) (lf 1704016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 981897979403911246) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 954857686519414828) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 7305649324896429572116) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 7453367414664683094076) (lf 3219847) (lf 3219847))) (node (node (lf 1843361) (lf 1116971880478572560) (lf 1843361) (lf 1843361)) (node (lf 1441222253865304120) (lf 837769590141796404) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16040927463) (lf 6789203550022498926628) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 100063880069144) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920481182758551566) (lf 119855089664064) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662515) (lf 114361155321906) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 1008901984982138926) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 927833889731887144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 7453223273088327909388) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 134156257230956) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 10939760752) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 1008901980485484590) (lf 66524279021593) (lf 66524279021593)) (node (lf 140752589652128) (lf 127553281785876) (lf 140752589652128) (lf 140752589652128)) (node (lf 3522833) (lf 8117477227315245695044) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414894044026257412) (lf 8043708236831480463376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276495052932) (lf 119852807749684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044840) (lf 9002857874867945439268) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 783718697226534936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638077577) (lf 1117012562409111604) (lf 15638077577) (lf 15638077577)) (node (lf 16846250187) (lf 9003001990056021557284) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 4295254040) (lf 5033287691) (lf 5033287691)) (node (lf 103915460059301) (lf 123152819290136) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 1008922872280514644) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641205973) (lf 114361826410556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 10939760692) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 783720896652492844) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 7453313345080875483148) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056879) (lf 129754318340146) (lf 1056879) (lf 1056879))) (node (node (lf 14832607373) (lf 7822176171160722800656) (lf 14832607373) (lf 14832607373)) (node (lf 103916399648923) (lf 963865983540789294) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 115458653700116) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 134153707094086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 94565516541976) (lf 101716168335525) (lf 101716168335525)) (node (lf 981897982089117834) (lf 954865381221597242) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307833233580) (lf 101166210285606) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887652990688889487364) (lf 1008898681950724136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 783718697629237288) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 90169080578056) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 114362497499206) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 117658683621440) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 837764092986343468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 114358605185036) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067521) (lf 8707773031077955321912) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 8043564121643404345360) (lf 1269911) (lf 1269911)) (node (lf 68723839311931) (lf 8265105211006091182126) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 97867541135396) (lf 15638241445) (lf 15638241445)) (node (lf 3522871) (lf 134154512400466) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 113254932578328) (lf 1400875) (lf 1400875)) (node (lf 5436383245) (lf 113258019799104) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323242088) (lf 129753781469226) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 1008913530458210348) (lf 5301985295) (lf 5301985295)) (node (lf 32439284441139) (lf 9150404808059149271080) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 129751499767816) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 134154378182736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301641) (lf 963886881576763476) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 981879284283686956) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 91269397528596) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 8707773033276978577468) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 837748699823554576) (lf 352291) (lf 352291)) (node (lf 565315) (lf 100063074762804) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 7674647265562168016932) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 13745036271621) (lf 954852740864573456) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 116553870213144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 136347495825472) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 129754318340146) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 95668451377198) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 8265096200508301541416) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 91268860657676) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315739) (lf 9002839868166017318962) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 79168327057424) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475176) (lf 819750793988456494) (lf 136351858475176) (lf 136351858475176)) (node (lf 942183) (lf 7231925398996240449556) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 8117504248913009967172) (lf 3326229) (lf 3326229))) (node (node (lf 1026915284316102818) (lf 927820696397660176) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504384708614) (lf 8322023476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 8560172045895129923620) (lf 15638257833) (lf 15638257833)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 954842294161932304) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 113258019799092) (lf 14430036103) (lf 14430036103)) (node (lf 1117020816129425576) (lf 111061680865316) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 92918464454791) (lf 89619862257680) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 8322023448) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 9150539936938691559502) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 111063023042616) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 114908697059465) (lf 13086752820) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 963862686750916648) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 107761535320076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1130536563082215610) (lf 7453367409167124955186) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14832328845) (lf 954842291477086224) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 819750798014988334) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 6936804515414115024916) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 120959433146436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1008898681950502936) (lf 1384489) (lf 1384489)) (node (lf 127557309087880) (lf 136347495825460) (lf 127557309087880) (lf 127557309087880)) (node (lf 68727060930667) (lf 97867675353126) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 136350381572120) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 136347764326424) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 117656066588758) (lf 62128917192721) (lf 62128917192721)) (node (lf 134706416615636) (lf 129754989428796) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10403094675) (lf 927841589735833654) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 837764092583641132) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 103363488743436) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105595) (lf 103366441533496) (lf 2105595) (lf 2105595))) (node (node (lf 990895282450497676) (lf 6420241635954756255760) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 138001260109995) (lf 95665833639982) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 127553281785876) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 120959835799626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 95661806960664) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241787979) (lf 954865383100809274) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 8560235097389424853030) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 783720904101576748) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759845390) (lf 837761893560385576) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 133605361377491) (lf 91268592222216) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 114362765934666) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 123158389325888) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 94565516705836) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057755) (lf 129751768203276) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 115461069619256) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 819734300642934800) (lf 2214797329) (lf 2214797329)) (node (lf 68723839311925) (lf 981880384600621102) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 111061680865316) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 89619861536784) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 136347495333912) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241689613) (lf 1117009263874179136) (lf 6241689613) (lf 6241689613)) (node (lf 1990771) (lf 107763548586026) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 837765199141748782) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 954855485616947240) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 107761266884616) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185273) (lf 1933420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598984) (lf 1008926176385433690) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 1116987273641852972) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088905760) (lf 101165002326036) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3293449) (lf 127555966140476) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 963849490866372624) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1008908577555300404) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 7674674287159932289060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 1008885488885170192) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 1117009263874179124) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 9002947946860493013028) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907717) (lf 92369915805720) (lf 9731907717) (lf 9731907717)) (node (lf 33538124849165) (lf 113258019799064) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416623758) (lf 1008919574550937678) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528305913909) (lf 120958627840056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817673) (lf 119859854393396) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524332597) (lf 981877086065737768) (lf 64325524332597) (lf 64325524332597)) (node (lf 1540295949585891350) (lf 120955675049996) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 68727329235005) (lf 9002902918560800620594) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832378005) (lf 79172353589264) (lf 14832378005) (lf 14832378005)) (node (lf 32439015923739) (lf 8043618181331607306286) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 7748515297854340235284) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8707854102468317904964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 783720896249823256) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107521035) (lf 963870381587300406) (lf 6107521035) (lf 6107521035)) (node (lf 68727060930605) (lf 111061815083046) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 819747502097350696) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 774711499179786280) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206673) (lf 123153624727648) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 114362363281476) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 107214866481210) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 1008900880973856812) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 107761535320076) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 774698308261478416) (lf 221207) (lf 221207)) (node (lf 1126003273486450858) (lf 927837189072076846) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605)) (node (lf 3522863) (lf 115462680232016) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 1008901980485435416) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315480645) (lf 1008908579434659898) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 103365502009386) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1008898681950601256) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 107761266884616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440295481) (lf 129755928952906) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 927836088755142700) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 6567779561946705330196) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 8707854095871248138296) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 954842291477315600) (lf 6509830161) (lf 6509830161)) (node (lf 12685107373) (lf 1116988373153480750) (lf 12685107373) (lf 12685107373)) (node (lf 7047274567) (lf 127554355527716) (lf 7047274567) (lf 7047274567)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 89619861766160) (lf 11208417415) (lf 11208417415)) (node (lf 129204227498123) (lf 1008906378532012056) (lf 129204227498123) (lf 129204227498123)) (node (lf 12249124504285802430476) (lf 1008926169741606976) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16577896691) (lf 103366038880306) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 954858789453594670) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 92367298756648) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206611) (lf 81373255860236) (lf 134705007206611) (lf 134705007206611)) (node (lf 1121531563521933496) (lf 134155183489116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269899) (lf 123156242071648) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 837765192095268910) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890896033) (lf 114359142055956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440913) (lf 108864805060676) (lf 3440913) (lf 3440913))) (node (node (lf 88255274414894044227608610) (lf 1116971880478670864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 113254932676660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 7674692301558441803812) (lf 66528037642281) (lf 66528037642281)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 79173159616528) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077637) (lf 117656066375732) (lf 15638077637) (lf 15638077637)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 95668450738200) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 116556554731544) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7583965263) (lf 963886876006727764) (lf 7583965263) (lf 7583965263)) (node (lf 112434528969722038816768052) (lf 107764756545596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233932) (lf 136350381572148) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538661720085) (lf 1116985074618597416) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211594469526) (lf 7231925394598193938444) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852675792889672658288700) (lf 115460666966066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684796045) (lf 6862945479326081286160) (lf 12684796045) (lf 12684796045)) (node (lf 11585104750433446281242) (lf 837765196524503086) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925315) (lf 9002902902068126203924) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 9003074065242245660740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 927836086473162776) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 100063880151094) (lf 120410416439435) (lf 120410416439435)) (node (lf 130307833233580) (lf 127554489745446) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140957195) (lf 963862690173468712) (lf 1140957195) (lf 1140957195)) (node (lf 1062952877763674252) (lf 8264916056523206393896) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 63227757748243) (lf 6567707497755597504520) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 129755526299716) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 113260637044800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 819749694476828716) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 111060070252556) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067577) (lf 8707746009480191049784) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 783705504295010320) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 954858786031042606) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 7674611236765148987428) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 8707854109065387671632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 100059182432280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315480589) (lf 1008919572671742016) (lf 7315480589) (lf 7315480589)) (node (lf 1076488969238724782) (lf 115460130095146) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5301739535) (lf 981879287706239020) (lf 5301739535) (lf 5301739535)) (node (lf 130853629116558) (lf 819747495453573160) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995625029) (lf 1114120) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 120960238452816) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 9150539918246993887276) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890978005) (lf 7674584206371291693076) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260675) (lf 107764756545596) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 79173159125008) (lf 15100813457) (lf 15100813457)) (node (lf 11806492703664571351072) (lf 100059853537332) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16577798375) (lf 6936777502612443775012) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 1122313) (lf 89619861864464) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 102258876825624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758518798) (lf 123152819290176) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880275) (lf 115460666966066) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 1008901980485607470) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286643) (lf 9150512894450206359592) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 90169349013516) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 6936804531906789441586) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 756683904919994384) (lf 14698111123) (lf 14698111123)) (node (lf 94300641405253634983526424) (lf 95665028235310) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1153045214430625952) (lf 129752305074196) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195157) (lf 8560199085085080240196) (lf 3195157) (lf 3195157))) (node (node (lf 95119098552453) (lf 8265069165716397735952) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 123151745286196) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 7453367401470543560740) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162451)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 92362466721816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127557309087940) (lf 119855089664052) (lf 127557309087940) (lf 127557309087940)) (node (lf 16846250155) (lf 8707908128071660404772) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 10939269144) (lf 5033517067) (lf 5033517067)) (node (lf 95119232770189) (lf 1117015860944044056) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 9150593983432754987092) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117027414004498644) (lf 115461338054716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 8322048052) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 783720897457799212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 8117396131735627300876) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 134152364916786) (lf 1007735) (lf 1007735))) (node (node (lf 846764701211852940) (lf 8264898028930557345808) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 138001394393267) (lf 981880382318706734) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 8117513229723985657876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 8707854103567829532742) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 1116987273641295896) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576127045770) (lf 1008908577555349562) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906668716) (lf 107763280150566) (lf 15906668716) (lf 15906668716))) (node (node (lf 9731940491) (lf 92369916395560) (lf 9731940491) (lf 9731940491)) (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092925651) (lf 6567779555349635563528) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 115462009143366) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645083369476) (lf 117660831105088) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 7822257251347178405932) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020317460381850) (lf 8117504218126684389388) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034801) (lf 114361557975096) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 8264925050528321617936) (lf 1269903) (lf 1269903)) (node (lf 33539064504365) (lf 963865985285799982) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 101166076067876) (lf 16443613413) (lf 16443613413)) (node (lf 3178809) (lf 9003002015344788996178) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 116553870114840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628113) (lf 963886874261880896) (lf 7315628113) (lf 7315628113)) (node (lf 13577312605488510992464) (lf 134151828045866) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956875) (lf 94568939651116) (lf 9731956875) (lf 9731956875)) (node (lf 30240126951443) (lf 837761893963087912) (lf 30240126951443) (lf 30240126951443)) (node (lf 46734814781461) (lf 134149546344456) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 1720402) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759285257) (lf 116559172206676) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 981879285088993324) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155924) (lf 91269397528596) (lf 123160135155924) (lf 123160135155924)) (node (lf 3482023) (lf 114361826410556) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 837748703044780048) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1116992771199516724) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 97867541135396) (lf 16040911015) (lf 16040911015)) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 963859940119330832) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633913991695749628042) (lf 119852807749656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967751) (lf 8322416704) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 100066497314868) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538661834789) (lf 954855487496159272) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 93467883945996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 7674692309255023198258) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094669) (lf 819734300642705424) (lf 10403094669) (lf 10403094669)) (node (lf 16644513974) (lf 7822239238048180518958) (lf 16644513974) (lf 16644513974)) (node (lf 942115) (lf 7305712375291212873748) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 8707800059272789360708) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 8043735258429244735504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430101703) (lf 954876376337989684) (lf 14430101703) (lf 14430101703)) (node (lf 16712016101) (lf 8707745998485074772004) (lf 16712016101) (lf 16712016101)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ca844c3c907b1421e39e83d6a10b1d1425385688ea3030c3a8806b0051420e68382a91d2d420681d8788a0ff075c82d507d8dbe1b9c399425f813e097a3d8c84f0f61046e318862d16c9045608d81bb022941ee0f0804f040141e607281129f2f41e42d985af1f2d41e66ff85ab1c0141de09a84d28ecb1d943ec50758b7a07fa839c3e700da03bc204507188ca3ec2174c029200a0ba41a3506f9ef611a469e506d809607fa835c0a7087941a60b9816f0879419e31f802902da070a832c7c920c721843d55061a08e1fba82dc0e3023107fe0f081fe8443078c1104fa5814e10fa3b0c1e30ec13dfe76d844f1d8d35066a08f7f20b63dc26a0cfa508a2113c6a04fa59f4a11a469a505f8c3a10fc21d80210dfa167a82ec5b90dca181a82dc457089e34b282cc6490cc5415e3248207058d1d560778754a0ab029c22050538dfa130c29d50518b6e185431c504f83a24124826c56920971f4440bc819102d41260e883daa08301240018028a07b1bec0b58396a07315742ba50378e0a1cca81ac67f026a0bc20d4c66f0b3e1ae435241a7834e06dc0d45031861213a408f813ea05f16a40f9502b8ba601841fe5029845640960f89023810621463c5876590a21d92810c319052207d2379c1d90f121f5c41381f307de1a3c2f946ef8de61ca4377501b846638f27f8c23903e13f661d081c29f1b1c3434c4eab8d8e05641a34e0d89c2048409f4e058b660c740fa4ded8d8e056428c4779827e1e3c41787789b771b6c37087329b6b052c35681670db228de3c08819109528be0dd81b905ae1cc41a447e18b7a07f23cec3e90f391f7e2ed8245067a01bc111479d8c4202c421f41278e060eba001c127024a070a000c031000240a46e5800320620ab47734003806600ac00181e11d6e170c10147958f62213c41e40f58be640f43ca4003855a3ada000c0d501ea01fc03e80d701e6033c018802f2052000c6a68003204a00c400047558caa1232000c7551b920f94205802b1b8a1d440008dae8eab00ac0668199032e029405387551c1a114c702475588161d5451b8a2f0f2f195424847558eaa114c6f9828b1b751d566da828b1bd91d460bf818b0186070c09281e3005205fc0c58fd88afb01c4014400583ce3fc2001c02f000a1f846b890310b920aa4140829f206e0f940f0802b203a0fd426a875502fe062c0618141040200a400187510afa3f6471d457d8b461c3481c857c80071e743ef8003206a40aa3aad0410f2e1d543cf80031cb11f86019802f1ad60784019802b1f1a0a0414f8e5100061e7c3aa87970fc2410481a8e2d1d5605fc0c580c307ce01cc0e1812500513e36019802b019a06640538eb31eef114c7564007a00a070a002c02f1eee00146ba84171add00167bb85c907ca0784019802b204e0fd47c68001205e0f9420b8e3702fe062c0618141038601bc0144001800e001400085d304120fec80cc79b0fcb20343f24f8da046406a7bbc033005e3e347bb8d6a9f1b00cc002800105020a7c75a8e512032000c3cf87550f2e08242e990209eef00cc01580cd0332029c80985bd1eee114c7c6504790c220c2822c7510fbd410e0f08200a083001400085d1041140fe3ef903d909e209a80ec3e5203940ee427879c80070014001860d04bd40e63688e8d047a38ca81bc007000a000c0008e4f1d3a183412f879f08161d5474c87e120651fe62298eb28afb209c41e857c8eb31d643fc5035800e0004819c5cf07f540c62e4802b202520a63aa88288afb17cc2be8694a05f3b648178e30a03300cc80c81e100563ad4716902f84820802816c7550fc140ae72a840b1ca540a60168d0ca04f17248095025806600c46e15023882e103475e50219d5e1044755501ba0363ad280fc8510f2d40762e284ff07e9406e762840b1db140662de85c91d69405e42787948f7f1e5442787be9eef16f42e48f768f671ecc80ac8430f41404e0f08202a02317442f9500f8396128c040900d8ad2402e0809009902a401e41b87708c7f054c0ab80288c7718fc2c2863aa00b05540a88028a00705cc29d500181aa03fa7ffc633017611b23b0c07304451d7e32484a10e8a03540e78569101e20543b0875f100a1dc441a852b01fa115c3304ffd82520bc27fdc087011a00a2354c26705a91a8e35485870d453fe67fc8ffb06da0d545354ffb9ff230d41a98a849ff30d9c1a7836514e53fde67f82931cb93fd61498d149fe70efc61e4ff1825219d41784fef837206f40d24fed9fda3cd42288f3a9fdb11542338f2e9fd705bc0b984409fd33fa479e84691e5d3fa622b84511e6d3d562348f549fcf060c0c781c29dff3bfc7f38ef906063d127f3c30f05ee3c5277fceff1e4a0bf47b04fe3837606fc0d24de5866e0dfa0f8c1d903e137566ea8fe31bc93f767ee8fe705ee0c2c6ee4fe79dfe0be46f74fe39fc637d417c8f049fcb1c9c13583b29bab375418782f70616378a7f0cfe1061e0c2c6e94fe385fa0c4c6eb4efd9b820c1c7374de59baa37926f5c1290052166c1794dd59bd60c0c18c8dd49bd737ac17f8efc9fc336fc18c8e949bcb379477b83071e593f7e753865b1d493f7677c8de705fe3c927edc06b1fb301bc0e14fd7847a0aea7eac04d07e93f4e14a828b19fd36ce14582911b653f467e88d4708ce3f0a7e8c46908ca35127e7c1d107ad) (ReplayFast.packedGroup 6 0x4032856c06300ca070a3c2c75b0f0929ce2bc85750952124c2ac8a72a017129c8059084a15706d4411505f81fa19843bac775107540ce00b8094a06316c4877502f87fe146a814c0d701fd400602281fa9f1f370c2d88dd29c0b039c1684deb906a1982539cc05184e191c85348c3826a19fc179475180921d42379c5b10de522d61f488c2915342ac11048918b7e18d23afc5450ebd21960f190fc90c7078c87d4861806240a242fc1e321d5215e3a0856690ab079c6f5484f88ae3e3a424c0332159210e44888a8852b0a4414a460f916a29ca12fc60f04bd20fe1ef9032906f00ec702481983b240ba406c3e920bd202e01e903083db07640f6426183ba0982131c1dd04c510ce1f084328fab073480043fd87be0ff2105c1db041508260ed820883e707640f941ef83b207ba0fac1d903e90b8e0ef82e287f70f7c1fd475d8faa1d723e9c7d50fa51ef63ea87bc8f5f1f543d747758faa1dd20dac81903691fb640c87ec8feb20643fa47c79032202a3b9c8190ee51e0640c878080171f1c00547938f8e1e4a3b4c7c70ed11ed63e387b48eb720343ad4835906e20d23f9c8370fe51ea641b87a88f6f21243db47ff90921ffa417c85710a9201e42b88068ff7215c3fd47eb90ae1faa3d3c8570f4d20864308820900b218440247fd90c21ff23f7c8610fdd1f0643087c08f7321843dc4825905e20fa3e2c82f0f891dae421876a903b213c40e474f909e1d3a3fbc84f0fed1c9643287249047218c392482190be1c922c0c8210b01207e40f8580903b20742c04787904a16023c2c8230b0106d63c281b48ebb1e1c0da400b8eba002a3adc75b00151d5e3ab800a8ea71d4c005474f8e9e002a810c1d90b564082885c05109f60fd225dc3e3097543a61f290e8a1bf074486f4c35847e30d2862c1e321893f561f28fd4a19f0f9486750d383ca434a866c3eb219942460f09090a12707848495085839e4212824c7492091027e307809ea0d30fa4834506b87d241aa83bc67f20ed41561f49054a073075481c47e183c21f827d2c3e91f4940ae1ef902a83f707840fd41fd83c207f213bc1e504ed09ee0f2827a84f3079413c510987d23f521fac3e507e9110e1f48442887b0fa421e443b87d210ea7fec1e71ff9132e1f584ca8447078c111421f83c6087a112c1e3044909f60f2827c85db079c17642f183ce0bc2269c3eb09a513361f584cc843b078c10e42f583ce0bd2177c1e705dd0bce0f382f284ff079413f440987ce102221fc3e9087d11061f4844089a30fac2684feb87d23faa871c3e721c543462e190d0a177079485d51078b8e41ea100c1e1040140d60f390348fbf078c3ef501d80a24072882c5b90d41440e08c806b044144060b290ff90261dfe424877ea1fb087411185df05a943ee3b082230bb6109287cc03d07dd04fe09f877d07dd43de2dc860721eb163c35048039032200a3ddc8490f7543ce13283aca1e305c40cf50ef8d2e0fbc3ed8840a1db1dec42050eb80d6438411050e98b820fd2873c06700e61092872c733059e070a871c0730bca1022870c0eb01ce00a21f7c3dd07dd437e3a485669fcb05e47f24d9d9b3a138426e8d909b3b36742748f80899f0fac2674f8389c23e0a86ac1d121a943760b586fb096a14a286dc813108f212442348b5916a436c511835b1441436e1b9836115ad22d61ba835f06e229aa448d0db11220dcc45a50db86ea0dc44504fbf8bb6181a7c8c04301291e862e487a095bb36b47c884df1f7d133e33f84ce94e72b7453950d987d60f9428350d782de030c0cf4ee19d7235e426f8ee0899f04d426748c3884a10a423c84089153230c4a7836f115143563a4856720960f62869c3e90c42167a868c04b055a07fa61ac04500ce025256ecc3506de0d6456e4c3595da0d7461a50cf80a60fd2539ca7314560d5c54250cd82561342865c015003a0252864c0190129431e70884d71bf143160338222a187178c2ef873285c3077c1704ce789be339a14ac29519e143061f5812b099d20b61f584ce8ecf20b44068766a0af078c2ed821ea08f03543248745094e415c33187aba08e1eaa85fc0d5058d42f60b881a4a1771884058827ca1731cdc3468716a16f074c0648116840707842e3820299ff33fc682828b1a2542d62d385f2a1670b4c858c6530c9e167a857c1dd01320982854c429084a11fc20450a7984e30748468c2a9a97429c8548d31089e352a854d0a72152113469950ad8b4e0fba855c1e1047a0d1c11250a988a6429e69d8d3908ca34aa852c46108ba112c7ba50a3999603dc6814bdf9ff2428c8528bd706e62f7a852c35906c22fea851cff914ce295c1ad8a5aa1431cb439386f0a13f1ce438b509d8ce219d41da4f8f88aa11447c7509b8ce219d41d7409f83ba027c130509983c20aa484850978d4619cc28147db901a1f6a100c5c900a6080284ac5c70d411dee406877aa127012c0fd50918096080a3d2c5bf0d411df63ee87c70ef91e8602981fe8ec317943b04799895a1e0e072848c8ee3129c0e787450c9203541c3880f102a218441b87830f56217c3b88835211e0b1c07e80ff0cc2198c12e85d100ba0264016860d0b4609843d287a1101a210c3ad88210f32002c2c0820b029a1acc0da872502d21bd41d9508f8c920354162508d8e721bdc316854d0e321984845c85510ae)) (q (ReplayFast.packedGroup 6 0x56428d51158ace445438b515b8e76456a8f3d0e105ad47961f583e90a71478e07782d6a3c31d5485d8c04a3bf05dc0e1511fa23e03fa8eec7290e5644728e5c649040a42fa6f5c62f094e1cec8429191102a1c846f551279052207a85bc20d05a60b4439890b6a23b083416b90b783820d22613c265180b03bc88e49d580ee08142f482589077472c4ea883b184e125c60280e5092642dc89351858e7a46141ed51db809a43a28ecc70304da0eca8ebc043215a00a28ead0ad0129474e88a8566a3a306fc08c51cf8efe1f341ed51cd8c4212328e5c83b094a309a8e4c1730ab2069289dc1d12275471e0948144a38b037c08b4f7f9efe3aba41dc83b1da946c62c285950d4907f62e381fca2d309ec13b862122d129ce1358a72a3071ffc4094807900e20428a3c08101fd43ae2c290549857035c07e4c238fba0fba5fdc64701ae417a5bcc62d23512cce0dd857895a71ff4407856a94e70b940144917902e15a241dc83b095e245a533c16d02de3fea48cc0c520cd245e6119147184e2fec539891718562cca48bc83b184e308c0e98bfb0e8a246448b80c921d6413c8d88b792306299c56951b982da05bc01451b1907646c406e84ab180943ae53990eaa36319243a2883b0ad2413c407881520c620d433086630c4a17a41a68a73058a0b1c12e820504620adc569810b04b143ae2a0854521d5299e1b78a66a35705240b3434183860d0416c516d82da05040d151518c920354407881520c6401c41a908f237203f241dc83b224f309c5998a7317f630ae615863b0c620f247534d0f8e7a0ef48b94beb9a1e341c2268d08907745b44ea81d517f6309c8d8883b238e30ac3a391b114e646ac3169151233e2fac1de91731d4e035c1539126a2a3033c077915120bd46ae5398919122e34148e291aaa38f27548d8883b184e29cc8b68bfb03aa246448b80b5238a2fac615874714e618b437c83bd233215042a690eaa38b05c48798265233e067c09482b1009e43828e1c241220d47062288eb6a37f10b48dec64b08e946ee37f83b10cf319e4399516d984627548d88c27107646ec8b68b330962195407782d504ba343405280cd005646f42a98c2aa37b18c43a290852016204440a87a70fd620d414b846f0cc2197c11c85b50c8a07cc8da90b4a37727548b680bb166546e61468660a367013c809516d93aa46c441d8c27184612c432a80ef22da2fac8d98c2aa36f17cc8dac8290f1546ce2a9862d0df246441de8bfaa33f05c48cf51b1839a2fea41dc9d516f203546138bfb0e8e20ec59991b101fa46a48ba876d0516418c84751b18176275241dcc2716f22fec3a389d5107646a43168c2a90772de405a883b185546be8d7846708aa3ab28d7ceb308a23b2a41dcc2714e62fec3a3864913aa03543168661107220c441d877320c61f4c07f908f217e0f641ed822f04ba0ef456982b705622fac0fc81710c6a46b638183b2a3570ef45f550eba1d606928d4c0d50c92417a8d3d007102a15928d2c0d501f9468e39d8568a3430994393872b076606fc8b65059902a20d4803880f20c603543249059217e08cc07f519f84ca45b439783b2a33b07443a4856aa3371cf48ccc3d9232f1c648cac82f0f95464e0e680bb22e544ae8958660a1ff15ac87f8166a3231d1488b9084a31f0b4416b864f04f91f763c987dca31b40242b5518ba0c61db28c4c6fb085a14aa046c08d018e04528c1c0e3069a2f7c8c1820d011a07dc128518787ae46163c08166a3070d345ef820d05a20b5c1338731230340141a4517f812604528bec0dd08ed45ee382853ea2f3031c0608028a2ef129c89d51398c8e44e28bac0d522e70f648a180fca2df1bfc8b7517181c204628b7c17505d60ed28b6c26505a945ae8998660a2d305f429e439982d61bec1cc516782d614aa8b2c27f0569458e12e82b4a2c3038c85b515f80ce08828aec73b0aa618cc8add1170ad145662ed8220a2af052c0b3515583aa15e2853c1730a7930763238474982b06fc0894c0f8dee14aa539ca730e9a29cc39a8c27076e30ac5fd862d03aa303c4ea81cd094a0f643e587cf105e20d433087210c8e1c646028541095215ca607ca730e6a1cac1db8c1d03aa12bc2b984af184e30ac3168559214e191c60280e5091a123c21583ff181e305260ecc2714e61cd439581d5185618b41db8493092e3014072848d091e10ac1ff8c150ae6303e2a085590aba307460786f7096a1c6429391538f8e21728a8c6471809453e0e780d70c8e198441c87730fea03fc23b807707ee10828a6c17d0e0a14f2332c7310a35197e332871d0cbd29ce61383b714e6308c3a284a117f607448a5d13f22931f4440b856aa28f072c53351458e8e0f62539c3b703aa29ca8a1c7730fa1450607182d4a27f1d241ec513d808a410a89dc749209a0f6289cc0d708e944de41a8662a26b116c68351338fa620ea898c04521f944be257912d83ae15e2895d1210ad51e063c087d0a25307542ba512785aa195460251258c8e198a891c5692243205c41c511f8fde1db288ec65505a93b8632582c69b3b3674770511b8552424a3bac0ff0eea198a88cc6f70a51445e38c9115905e2042889d085201203fa888c2331b9d443e3e8881721bd443602790fd8b7a410a87dc14b02c943be7498e8308d2340a875c173183940360e784a30176) (ReplayFast.packedGroup 6 0x76441b908104bd4dbe24b8af28f231f943c8536d8b8a3f529b5c23f24f14da611e82008f1f1e3c0f953678b2a161c31e52bf807e4afa9b2c0a504f51da63b487e6a6c70cdc1775361a08a40aa805c1cf20154ace0ee85a325654d7e1b281650f020f5a3c3c1230cda1e1a34ac70b0d294d763478ca490c3017443050cf8b92433a9adc47321d9443e02190c902893fc62e8805d046608223abc5a91fe114960e88749221e0f6a25cc74f09722072290c3e10a42048c3ab45238a4a148c855535980a243a2977d1210cc1148629092eea6af19d49aac12905e54d4e124913ca5f716d497d53518b8e011480950ed80c2174c1fd47598cd243b470647578eb21d5a9a7d0db0db14d360a581cb0e764d2e88085669b6b0dd46da534985524cfa957c587255d4d1e2e0910aa68b02c43108442a68719d417940db89422a2a06cc0d901b61d3a9a0d1950e294cfe2e39090a67b0e6c1e8533b86960dfa876d0ed0d314ce60278202a66f4ccc2b4413d8efa04f299ac1210cd21e1289bd13707b54cce8908662a6631d1c1ea5137a26e1f3a997c1d10e921bdc2a383c724e64cb68ca8716a657209441553298b8641ea83bc3eb20ed4c9e2e1913ca64b0aac991c5c323654c8630a843aa63f1cec38d531d8e0a05f41d951998e7a1bdc8cc4beba35e2faa98dcced1ada11446b548578aa6215a98cc1e303c2094a98bc5510d16215e42b8cbfa1b61b5a60ac1b7182932de0308208996732dc1838309196532de65b831d197d4c56140863aa627185c31c53118c2a10fa987c27b261b1634110530b8c421102984c1730abd4c1e2af930582e614fa7c6cded05e121062e7805f07f51dee18d8f8d10821dec70650af8c1a0a348575303866e088a8fec5d123f94c062e785f28ea7407c3a952ff866e0bc228ec6c70a394bf6204806908514bee01f81f4a5f3407c3c552f78a5a433297ac7b50dad4bce00f80cca5e316cc33581f305c21ec43c452ef824619b425d52ed8b7e1a9a004c00905c54bae1de8b28a5d316fc947484d8e861b5c1ed87b58fa621323c3c2e30f6a1e1a973c74307b5343e0e68d0ea5cb005c0664f8d89c219a47c652e38c5a417a970c6d10d2d4b7e14981f0a5bb020c3b385f0a5b7173c2f852d989fe05123b2c03307de1d9404152d785760ac430b827ea54f09e49538276a5ab163431a48018fe62002969c5bf0d3e4b462ca8634a59f052c91692cd946e05923d5d2750f5642fa965c6151f494b262df869ea4f749ec5625287807e4a1c0f952c78b2a1a82962c673025613dc41652c389aa0fba960c00d00320512943c78b10524a1a95fcc2303e54af6314881ca5770bbc176858f0032089295cc19d05654ade31080b104fd4ad64018822a24f449c2f952b38c1a2072958c23d20f54abe00883f48fc71d643f151b78b5246dc40c475f82d61bec3af485190a207c2944d2890be54ab64bf835b13054aae3c49045107d1d6e3ad8790a55317940398224a54f163400b8224a54b185482a52a38b76442a950c4790f394a7e2969054a53b171427c8fd4a53704d433f82f4a533185431a52978b763f5294ac67505dd4a4e2e182ad21211e3600f81448ed71dac3c652918b721a92947c6730d4d4a362e0927ea517029413b52898d960dfa1fec5cf00be0ff2943c5cf21694a1627b928382560512940c1f50d2e1e3e412878ea4ff011c1fa527d8ce6433293dd27b06ae0d7452d527b943e0d645645279808a49de2e39042843b019c10e52758c921982939c3c7210d49c637c8820a4df0ef40a786b505ba0d3c199908724db1ee43e4526b8e8e45ce0e691728fbb1f740f8526983ca078c16946798cfa19e2933c6f90e311aa601490e10d51499601d81eca4c70b5416b82690422167a930c5790376123292fc6170c6946f606e91bca4bb11a46c8525b896210a292cc6ad029614428f8c1cf01ae47c42b5457d838604bc2be525782fa1c1429d51158e76445292ac74b0dd9494e06f80e1005149462ae924f8e9644a2926d14307b5492e362834aa4931cec2a38568866b1ad40a78334a48f052c356850ea48b1e4c3c35243846a373a920cccb1d2208e46df47bd8ad648fc3de881aa47318fc28d5041814a0794820411ba472046c5b0522b86c248aa91fc361029248f63578334a477340c1498dbea473046c3198caea46f13bc29f51258bde449291acdcb1dce0a4c68652338c5e1c6a28ec1590a3948c637b915aa45f072c0b3522d8d5a1b5a915c149244148a60b6819e9eeb352c4278f7508d23eb2097c133025e070a8e0cfa92382351a5b5c6310c5a2daa913ca410c5a28f2912c6330c622a92911c4bd0a2948863a090ff839643fa90fc6f70a96427a90dc1c9243548760ea855d0ae5486e1e3873d06ca0f5a90cc1710385485e0b883b2a42b154486a5213841a0b628e6c27b0c9a4732908c65501de123a907c40f081a096a906c18d0005482e8f58dd4a27f074489f52098df6459a508d2091422128450a52098946129465652078cea1a92902c1cd211e1d1c83187c907b5402680480fc97f71d140e78bfaa40703ac10b82d6a403073c8c680fea3ff12f428c51fd80ba082a8f1c65523c547ee16881c1069547e63178ee6a3ef1bdc38c51f5860e337a8f9c151068547c623a91ef8fe620528f6c16d0282068281ec2dd207947ae09482eca3d3))) (q (q (ReplayFast.packedGroup 6 0x4d2e0e5813b0aa24d2aa3dc4b3248d51e61ff8514a62f072c98b547783c6079c1a254758c364d929c4c8c31bd93d7632893889eb31cdc34586d69a533d746948f588987130c801507f895e024c83f468f82761a3c8e95473841a0de412c547187d60f9c28a546f82b20d2c6f681e707d619fc2cf466583721992517c20d145d4f6639587312457181437847bd8f7a48ac4ea93d8912b224c44a859e91bb236c46e859ea8db0d6c9ec546b8636386212fc25f0fad51a62048424a4bb07940f193d099df497467754678d5a1b6225fc4bf0a29514ea298ba6a8bf1ceca2f5465877a1be4a31c68b0e2d518607881c2a8bb1a343a0945ca8bf154c2b1545d8ac6204c4088847105e1b5ca2dc71f217151661b2883aa883146ca208514a8af02a413d4565839605242b254558d161a3452f5453974a1a2c5cd4ddb8296376aa28c69310750e5637c8394a89b211c417944c8e371554349871aa89b1a34a26544f878e437a9edd3db06e60d9c5185103a2be440a98fc55303963772966c8c30a0d41363a481c90aa6413490d51d3a59a1b5a8d3c7410ad5440600f801901e103e68d380f88acb44042b2518f82b20d2a6eed1d3263d36060a7850e9aaf49b48c74cc39b02383c6ab83091bb91da63b48082996732cc661544d8e2a1c7c36b544b870a3a32a24c1b70a75511e25a850ea88b04ec598544386fe094aa20c15309a150fe1e293e6a87b1d248268fce8f7b072c3de543b8e8a15aaa1cc54918dd35fe3a285629aab35fc6aa543784aa08341bf825aa86b421c8ca91f6a7eb4fd40e154338006056aa18c3a5038550be15e8224a85b0ffc32b542b8e9243fa7f4c131038528de51b8166964b0d941ac8b249a433fa46908d1b089e34727a8c7110e1a3d42a14c20d06fd509e018875700be408aa12c03f006e34caa11c15906914be697c81ee996f174c65b54219b4e0c1478d4cbb89362ada659c1e9196632ec1828ce2a83f438c83982d0a83b300c4e9849d18414ab63a18dda93b7276c956836106da271a4edc9db10760d4c4c8541b86da26524cdc9a11336506624d899ea82f0d94568518795ea12545884e0386ea2a0a6edc1c9230d35567018d550612376aa0ac0a70199504e461834aa0030924800541198ee125462c540f82fa0ed2a06c07304414ffe03793fea7df1194679526d81ce4fba661ccb31985283e3a181c924d927e64fc8495141d32fe3468cbf0ad5502e346922ca6bb1a349ae53f5837e4fd416847638ec6020aa04c72b0e621bc2a03c7370d1a1b5aa02c7412807072c2b55401895604629f9c36d27e540ae1b28aae8fcb1e6c3f2902aa7ff0cf411153fd88ae11d29fdc72b0e621ba41bf53f980be1d92936d23f24da0f5a9fbc4af20fd4fd61d080ad231d4fce1b38a34a7e318b459a53ef814a0b429f6c19d0a114fae880856aa77b11ec3ce93bca7cf07449f3425fa076097a9f4c1c10221437e86f904b1f9d4f9e3a491491f9d4f9632a84b0a7c71b447e553e18aba12c29efc72b0e621ba29eec20d06914f6e594836d14694f6635786d8a7af113c70353d58c5a2aea9e9cb470c5a2d2a9e8c0e305a14f3e1e38b30a7974f2c9e7836706ca2a8a9e7c83b279b0dcc53253cb98fa2fe41b68a82a7932bac58b837314514f1e1e38b68a78b2cc41b28a3c96832c9c59ecb3d078e0ee45a04b3d967a0f045a54d25969220ec1b28a3e9a4734942278d22a787038c0e981189a53114469453c1814a0332290c09b0a414efe0db81bf02214ef632b8e05087d4bae09682f0964f2cd49758b26a777042c9dcc04101994ede0e9819ea76b2ae43198b18a76711ec7d250318cd640c29d8cabb15560f1c55753af8d262cc20fdc04f03f54e560e9811085c3047c170475183c61d42379c3dd0de51e1e1f187868a43077c29046a9a4d21aa2931d0b124c50ba62cd82e8a5c3169497046958b561a52978c30725e14c5e39b93168ef716ac3bd52318a8e48c28f8c49d23e11eae32487aaa50f169c94352338e7248ca5fdc49f17f545d60e691748bab17549ca5387839e4e1a96fc03725bd46fe06e91bea33f0f3c8cf518982d646228d2c1cd234945de0e79176a5d313bc974539382aa4e4a3abc0310ead47f611991fca39307548e4484987ba212212fc1dd04bd3f3e3a48fcea0eb011483a527d89ee49f29d6c1b7037e045a9d5c1e703ca4ea61e893a782e20ed29d2c5c921311d662708758a74714b422051e98d8e47a22ebc5d50bae1cca9d0c6af06654e7e12885bd04b14e761e7826526394e6e05280a105a941d61269074a73307542b95397837a06e40d053958c2216dc2cf406d80da070a9c9c2130691490e11d9242a7233b5478accd701ee3432787cf0f1b060bfc6ac4f0f862e0c046ef4d9b83a603840e14779823e1de26cbc5d1041136066c08305063a3c526c0cd9b060e36026bfcd7f060e0c146cb4d7f9afe0c747875131849a44c29c7c67905e54e3607281c282cb07240b2538b85ba0c829c4c64d0b3d4e1e06a84a720124212827c749209d4e1631787390cc14e0e06b849f0c8e11da9c0c0af0a6611029bfc0a504f94df62a29084a6f71d0491652afa55e13323acc03b063a1d62170c66b05c12b4e3a081cb15a6491a9bcc67309a54dde33a92fea6eb19d4350477980761de40f953738b8e08f48215371990a327424e8a02906f) (ReplayFast.packedGroup 6 0x55c69c48eaaa82705648f48ded281a504aab7c7270e5a1ba2ab6c1d1229155ae3a58578a2d71d1c8b583d48eb716dc2c6861320fa181a0f6c75b03d955a60d88474aacf170431a55658e8a1cec63f556389d2308a688ceb51a22114476647598b661d62ab0c0350ef554e62da9538aa471894a9154bf8e7e52fa25fc6bf097d45f6325917ca5bf16bc96f55118e9644ba261c6fd0985508e3639422a81b1794a0653b38c324eca25cc3e3097115f61f3857ca29f127c8a748578e6e215a5bcc4a516f142a6a8890a8aabf38dc1148dce9a8308b47144d339a8234cc22d8463089234aaaabc65507d2555ca51555d88923cbaaadce931d121124743555983ae15da7bcc459088e3ab269dc619087534ce699844b08ba3de2699cd33088a34eaaabc021216155567bd955388ce34f2aa8cd3d1f4211447bd554f9b92308c757554d9b963b941168e32aa9716dc31c55439b9639647748d711a1a550c764554982ce1e041e95547837a14ea69ac44d1a6935fe2508d7ea6c34d843eb4ab195622ae2818c03920614dbe688822d19f939ae7358ea4a30f461c250936eaa8b55146bc84e31ad5551627384e51d71550e14288369cd737041168e2a851b0a3473552ef895e04526bfc74525de35faaa0c0e30221197632e9520a2471d148918660a5f713b4867501ba5f654827fbcccb20363a4265dc5a900be07ca146cff71b720a3467b4ab199762ac2735ce6b1a8e0a1470b553f88c6112469b51338bba11fc32b465da2661972a9ed14525f744cca8e406180c21e12611d2fb0b6a00fc6114cc5846a3312a9dc5b31de954e62d685a71c3d3e4e2d485af0b6a3e4a2efc5df044154de11691b69f1f3e3c2d985b51d7154a61159528aa6739641438ee6a2233ba42748d7099b7444466d953319794446a9b91111b5d54de11c822b1c6d54d666d8237197954ce11c822d198954c63348698a04708ac811552f8456372aa96ccd71dca08cc719552b99ae372c11c8ee49c7b33946f4822b1c794cde3a29336aa5301740f94ff7850e3fda811c05d0b5e07ce018902303e53eee7c48fcb09ba3eeaa76c67f29d9548e2d68f969cbb3b9c76a84491d910a0e14195229b67112422d8eac850736cc72e82831ba1549e30d8656aa4b393c1468ea69fa70a247e98e5caa47393c75382871b8144ae3a2912a899b04bc266512b894218c48954d9f83a207244514d939b3e13746c955218e8e0f6aa8fcd0d1d62114476452f1823e4bc2a8ec7470cc1546e7718eb1089a3b22890d1210cbd45268a49048aa333a34a8bcee50da23ba2a8ac7452255452e0e88749229519763a3865caa2744cc8a2551187ce0f94212550f826a141aa86c26502e20f3c1d9550b8b0e0bcaa84c0e3012652d2a83c12b0d0152a6a5494f8a85b1774a164cbf8e8232faa6bc5530ad14e866c48de9060a3bea88ac61908f610ea7bac61b04fe535c05481c2872f4e840d7839687270b6c1c94d4b8d16154488a484f9a963dd4427846b08ce3de2a82c5592251540e0f281e105615406030820a946f052c51b922c98830f1c62054ff8c5a499aa7ec559214d53ee12d833d04a9323624c8c8c8f6b1a3439b81cd06ce49cc3da922ca8b7516ca0354f98c2218d2a7bcba716e20f045c454f582e20f3c1d84c4187823102a79c82f0e2553c625089eca34f1d048d354ef87fe47a2a76c13509a153aea7594ed13de0db44c154ed86ca0d9c4c854eb9076272c1b9897c90a318b45d3408590a20212a74c12b0a01539e2018074a9cb18343c241efa36a07baa71c12d1fd1538613580b2a9bf075c07284ad022d5376124823f06914b369a192cca9b70d1ca6cc2430695535e05694b6a9ab00fc01d8d90a9a737b41bf54d18e860f5aa67cd271eb653362288f569f9b18b47e654cb8bba1022a64c62d2461531e316915aa98b2fcc5f18bf521ba2fc2a61c67505e15306072848aa97f1d043a18c76a97b038403a54bb8e5e0a8c1d894b6a8430f3c9aa502580624092037c06f2949390e02f805d1c853856a108e14a9733e2c1838f08a96f186c13f54b583a6032408853e983724fa2a59c0e102aa01d2a54c58329513bde00d8017001a084c80280749b0f3cb46c383091ded52c69c982e8a47351c491c547d837251f2a57c1f90b9552b60f281e1056952ae7d08f7b089a3ec2854d0a90bba1092a53c129294d5046a0884a1092e315aa54c5850cad529e929859b05e15296397872b2939528e30c843ea94319d484a40a3814602840e153f585960b349fa548ba916515c7ec549f815a070aa4ed0c30449526e7e583131c2d52662ce84d0a3a306dc8e854978a06142433986a0a92b0db45645493837e0ed2a48c1e503ce2504a07892ca91f1cdc2a98566a5eb06e497a548d828e0d2aa00c0e501265002a45c61b04f1200e40187d08d1f052c356836d0d1d474e34591d2a69f1a8c7e552ad82964ab2261c55b09851e1e1b08786a34f469c356934ea3f707940f181e723f5522697e841ea90f0d4c59b534b8e764d2aa42d1bf0fea1f42a41c1cf093a15aaa27c551289d436e2c785950cad42e60e4874324e615541e390db0f961c7c41790b8a3a7052435791d2a9031a846ea547f868e0d140aa8220a8fb070408c52f58382045a86dc37324361a3497a47878396469c86d87868f7b01dc0b047878e821ef20efc1df0f0d)) (q (ReplayFast.packedGroup 6 0x61c85689188137571c9cc855d03aa15e4394808f000e55ac8b0809b1cca3e54a6f837c9f2b032497a437da8e2146428d94ed00d20df4785c133293246e21bec51b0192067c1e7841506fa3aaca6c941286fb4aa4a21837d17be340a734d5fd2959399606495c7273207542bc8729011e001c0c192f50a321dac2ce90cc8ed751c428c81c30256494a04dc09b275902f60f48e6481374e642ae81d52ad6026c35180c92b8e15e4394808f000e1e64a3895fd017a1dac97a81170a32494ca76812b19861174732cd531e160c146ca409bab8e4e642ae81d50af21ca404780070f3255ac83793ad25a6026c2d085b50b6616a431a8f950b2a1054a20409ba7324eb4afe906f01920a04ae3855d03aa15e4394808f000e1e64a3880f3006e025c04d80990c7e48e428c8069237200a409595f5033e0a94734845d1cc9537e0f080bd275941be3b5906f2b8e4e642ae81d50af21ca404780070f323ac29d6c0c92b8e4e642ae81d50af21ca404780070f324bf6afa8d32a0df11747e4c4691f651e661fa840f0b0e51023b5c007011e07542bc87292732157487495fd017a37e422e8e0a817b0324a38811705564bd49d69253276e04ac28c4007811e07542bc872b27321574ab580930112001c874863b01923e6420f87990b06537c2044037806e07d43b580bc8f334a6431a87990b1a4bf27ccc5b7238a18d27a3c5a70b623f22003c1d52ad6571c2bc8729011e001c7cc4d479e663d1c26f8d88800f103c20a83e70112024ca9f834d0c1e51dc8dc8d4720de040c05f80069a8f0f9c7d98f89088a11747d48d472ab602fc80295c2aa7f103c049953f1daa581e22d8eb0a0df41bc23191349c070dc4701560595460dbc63e555ba5fa163421d4f9983aa15e439593992b8e55ac2ae808f1f3154fe1c28f4a9f3357347cc841f24fe0f942c2858b0876556c69ed6052a7e3e8422b8d3cac0b3ecc6a3844b1f515806318863319492dae5b58b670c6632c2aadc0892372024c08180bf038640141c1860f2ab547162c685850c0d3e66b0080bf23893dbe7cc8f6eac03024cb0196052b9a10f4b0056058b22162430356038b26162c3035601883602248dc96010386040c6995601812640141c195ff8c1e3a32afec5990b1618d2afdc4511a7957e6697844b1ee557de2cb85890c6957d6a6f91c50879560e0f29582abe737b43b055f1a3d25034a114fe982a23fa4af7c6bd068d1d4e8dc819e84131d4c10445f18ba217c2af6c0032bd7010c0a2483f839207344c647818f9a211c3ff877f06e60744af3874124b2052ca33937b0f0248bc2d2805f107d54c61ab82071c5101860ed8060969b12845a6478f8b661e3ca9855e9894256faad5c73d0c5e56ac8b5544d8e7a0d9c84387cd289a1f2a6eec73b1bb93e667ce84dd1f3146d633484ba8f73170494c43978b5208e43ab91b526010d561aa82dd0d5e1be41cb8845280d0e5e3dc87c1072d579eaca904b2a4157960b981d50ab2068a86ec54b21b9578e02491c6abc31aec28a55df8d3a1a6c2cf55dd8ca61cca0bdc1d3019206920bbc17b02ed570602095c0abb7165435355d983ae15ca21ad5cf0b3e10d429e55d782fa1c141d855d58d7640ba93fc41f24fe109a34fc58b0b3a1a7aae9c99f094a2c42ae4c3e90b7e5722926c72b0e524932911c05107e905de0bb80288d8712f425f92230a2e1cb436181bd0c7e167c21c853eaba3074c83c5197a32e0f5aac8d5910b3d45ee0be917aab9f1bf4380859eab9b039424755cb8096410a2b8c74b0ae1572630a859ea5c30c5497055a18e965682ae3c55927315716034841ea19b13c486655c382124e32ae0c0a70051460e0958028a04f41141fe47e78f12409a3c9c7e7208a1e4c813c8270eae18c496d405380a6409a288d43b23061442adfc7450ad156f6253849f180150f60e8943ca5a316fc96887a4ab771af43994db5838e02046da530b81624c2a979c01125e537660098021019935f67ed82249aa7354c18e83071af9354e6a983091bb156e633c82eea50316cc94040eb81d6088aa28c68b28a119de33d86770e65039e07382d4ab6f092c3f0466f8ce219bc39955b58dca1a8aad9c5c70d4d56c682a87030c420ecaad7c6f70a961c4aad6c1cd21113b8606e8ee0907f1f343e887ff102e4964a4192db207e20fa35bc6b90d6e167aad5c7210e2956a632490be8f030dbc3c055a78c8e127c33055a5841a42dc15082528667073419955a38d8e504aad0c6bb0dd1567e35d924d87fe40bc0e0848ea09307340408333a49a03fa16fc2df06651e06040922f0f024122270c14b0d5a1d0c1ed87cd0efe1ffc4238165248e138436b559d87fe109aacdc7812a4156563a29594886f10dc248559987fe4842acbc7230cc556560e784a70ad5564e1b99048ab230084220558f9df63d341838de8aabf07ac14d4d418d76146a118cd412abe08dc1188daeab1b191c8b5558b8bc21ccaac4cee9060639e2ac3c74b0ae95616934802921c2019c16b558383c60b62ac0c1cd2a794de628493790a0530f61e083c7187955fe0e683d8aafb1a4c2a58f6caaf7493407e4ff39fe655ec59683b9167d55ee1e283bb17c93fce5a18ff317e144468888eb0aa8b55147598eef09d235caabcc49f24d535067488d411b7d55de1e3873d265a486aabac61d087555ce66c845319a5) (q (ReplayFast.packedGroup 6 0x565e1f283e9109d3616acb8d84ac7b071c8a347758e7e035c24f86470bde1dd2b1dc1cf2245499e3179266ac73166c2c483e507d61a842805637839e54526dac73f0bde36d2b19ce7b1dde0c1c6e6493f8c8e5452492c3e707d61abc35689250a3a24fa8a7d14f2c5624e44a5864710f2127cb199637107219843168952ac6f127c06b87f5183a10b44a196358ab24792b19c73912a5453e43c962b1272252c24f83e507d2251c2588745229e18947bf5625ac4a24fab18c77301f558be11390caac571954b15562d925e1bdc8bd8942ac570f9c1f480ef092158a60de81b90345589e1f283eb1f71589635d94709f733ee47c384dd1f8947960b991e49ec315542a4896a8f2f03bc3cb4ddf8632377a7a2c4a10c5a448a707c76123c5378e1ba8371150d352e1de8d4a9ab73d14707830b1ec1353e6a783191b09353e6f18d5b0606353a6f1c3010636378ab11cbe917f230a41de943c8a6b1ccc29a867709a143c61e790f0ac43067c0b892d6a9c305e4a70561f877a499ab0ec0af0885586e30f83a304fd5866297870699ef381c2288cf69aa7154c2a78b02817b354c05e4ad786ca0d4c56b561787624b5aaaac6110c261cca8c7d18f2aaa118469756158146518296ac58325a951be2da87dc880b1014363946e9bbb1a4c6ee56139b5635641838d82ac2342c42cf861705a937762a88ddcac1f46e40e981c3022e02fc802560b8c22185c8a056098eaa3382afdc1992731576e8f194a32bb54b1e2c292c6a3c347846704af595ea127458855f59c0257ce09a8dec9e73113c79c55db8f3a0b4aa72c74b22a929c653894e506b20d4c5fc4e119bf2384426f8d58aa7313047c9c1531e2137f67c995391bfe168c6fe47dd807e1f72ac2cc210946274a3eec7dd07dd4f8e9f18fc6aaa72a1c1e08a76a9cb29941a78a829867478c3ce4bdd878e2baa538cbdd14e20d946194d439a8613746a450c78c3e0ec2709cd591c2604ac86345e18bc21aec204530d849249e297bc6bd06954afe2968506896f165425b51ef9e7e116c7a551b581ca037c21f4fd39ebe11147ad4fa19fa63e828c7c4592aa5415e15d80a505653f4e22295fa9f433e8422e8d3680130e2400482609e374e6cac24f178b6a4afa789c0e305ad3c4635d85189e1347bcaca4e7f894a49d2730c3b71fa633fa14ac2951ba20a3c6894e018d8e463a3a7ce7f060a35e205ec0bd1c0112de13490b287fb017c1f190450e9e12dc1fe4ce1abe6438a0ffc5c703fd1f9e22087e3261914c630e853108811f8e9858c0508791e4e055847d08791e1629895748c13088c82b806b05a907762348f0908c63c4c22b8f1103ba360c2358f19203a105c88584fb0b4216142c385c925ee3c6c20c84170c120f7c22b85cf1e2e3c7c6ef8ce10f2619a411c80b10fce4acc73041dd83ba1826786960e83bb1824b04803508c6115cb0584ed0f0a57d473b85cf0b560f7c04b81210cd23c4c788841901623384730805f03ba53923c2d6092c1613e478f4609ac1211acb08960f1e2e576c3f186092c1200d4231845708d60f8c0908f0d00be57d478c8f110b46173c27c86211e3e398433481dd01321e123f1c7e32c12582c2768f168fc711ac78c84630fc63c4c20c8ce08fc7118c789960909f2048426a846308ae3c3402f8f1f1e2257d4220843f0b9e147c23883fb0fc646d2786c40b1e1958462768f18ac13582400883f50b76161400f95db219e115cb0787938f263c6ab07c4631e2558362e286a6ac1711ac78c5609ac12115c235960b2bb6433c01a84631bbe3c4c78b81d905260f8c09095f508161d5c786805f284e1e2405b874eac173c44ae18f18ac13576c86785950b0e0fd4007846308ae57d478987938b46102c7868ddf1e2208e421f879308e22102afacf13082e3c6aaedcce108c6106478955c38a5a1342acbc30706320c746bd4d859b0a0c1418b8f049b0b363417f8d84aaf3083416b5143a28603eaaadc5852bb554fe1ac91aaa84f08e4a135097a12e1a82a98c5b70c6949f6296927ca5c719e417a51898e724b8a404c5870c691fce24f953c8df710b437d816b231214ac40481ad0fe611d2a7fc5092746141aa6fc1590d8e3aac1a5820d0709536627c94c98b8a0fd2a4fc3b10dfe1a9aa4cce4d1cda0e24740518383a6068a080c043230503ee07d81ad02011b6639f87cd0f9e211c41a95970db11fee25094c881b7036c54e84971511036e24a80da89d7159c27587fb1021510e06b9578a23f073406b911f2705201e3608385069114ae2b488070a551fe622787f8a8670c246e954138c763bd29d6c73929fd4cce2c1858f0d4d4486253912121090d561e08354a5fb41848df49178e8a245a97ac27725a702a4a4f51cf845208ac6654cc5998a38a28a8c6bd0de141be32487452b2a129c9994f0b8e8a565425391509ccb16342ca82f328fd34ce0e491ce8f33185422044e18392138234fc5fb0c02167a1bed4330385026e2cc858b0c79001e04d95c7273215740ea85790e52023c00394710e5655ac732879902b2054c97a80bf033a0df4ac281e303ce167434f944106fe10546ea931911fe22b4471953112051e6631d879928e2146428d80691e16070c9c680df020610f46994f958d464442732c1d52732157404780072b8e15e43948799013651c40f0837d0c764bf21bec103017e) (ReplayFast.packedGroup 6 0x156439391289be71be42a6842d22cd25c631688fd839a164247dc3bd2afd23e624b84a510f523d61b7904891d303bc32a958291c7078c38c926923c649742ce858b2aae238a473c4a52311238e395858b002640e41fa91290e5e53f40f081e52bfa231c1468e6911aa235c2168970918f07840f292b91bb11c664718719118e16642c5863911d1238e38c88c711f218c42cc858b0c72239c0f381e1032e35dc6e88e7d060a238a477c5990b1618e40f081e51bb20a32474c1e103ca0a32473c719118e07840f282830e32026a44bc625295921b67b68df3060e3c0a38cc71911c623a41b288968e3323f47d388e70df223a41de88f90e8e0784471871910da1f2c4178e69055e065c31687151ba20c746bb486d91fa238c4749273039a21b40648e688e3323a40f081e50e323eec93947198c5a3e9c47386f911d20ef43a387cb105e1c5438c868d0d2623ec47792510aa623d27ddc1cd10da3eb606482b09f4f079c0f283cf00293e86afe82b29f3f026c1464d0982fa34227bcc74306653d8e3a483329ec307542ae81a09eb71af41bd4f5785ca0ed260ac007182a03148dc4f338caa528a78cc3b1075a3c2e30f93649d5b13e48744da78ba216a411685f2827b00f409e4da59816129c4e74d998d72179a09ec13d07dd357e39e932d07a9352ea558f791d9611147594d37967a174e77e8ea880c3174c0304d1f860e4a02684c1e703ca1c141da4cc590e621dc437888b10ea49bc43f49719a123ab42348ece92d7057c66b49678e8e44da4b1c4a5092e26124b0c0070d361a74931495d8392566c0b2494f8b620fba4a5c1cf094e46a24a3c7492ad9232e35a88ca9243192497e951c922f0a7c12d49138c0a0962487d1cf198924363ea918b217d23ae3a5922a91a71af41a445678e76159a0d7c4b50a1e06bc88c46d78d5e23aa2cbc6af06b61b5a2c4cfed1a3d001e2c48597000e234a484ceed0ff23b2a475c361262d239637c81d11a9523660e49520800f001c31c48cb896a3602446c1cb27d5220e0e980c92a8121c60e78f0a8fe70f1c1b38fce8fd30da41ba883a8fbb072ca4747b381c655e238bc73b2b5a412ca4146fb8fea1f1c24b842d2ad2303a003c281000d166ea7988108b23191c3f94577922e20e2239c34f24e510ce7418e87089e3a4a1f5c4451d0d008e336802287d31cf419943e78e8e198a1f2c64922450b8e1478c2283eb1bdc39e8716824754cc6e540278d7a0d12003c3e51d62001c013409f849241ea011c12307120b8c3d9809e800f1144003401582e20eb2003c0070b12005482183e51d620f9c049802281f30aa47504023800e008c1f48ec91a1a0ab42278ee68047008c00a80cd1a19009e1f48ec88017002c3f48432803b07642d7860b248a07d2003c3e70b36009c01183e5002a0fa46e5894b003a03e40038f871f4e113c2228fc31f62042c9dd82af1eca0c2c17f83171e923c646d290cb05e205141bc9638800f47941f3859b0b12165c2c883eb0192042c46c80070a8a23721f5d1e507d6154c2a2896a87d747941f588830a9a22321f5c0f923ca3d842bb9129128e11cc394874b07d651c44b089630f6a25722bbc9710a9a259a07cd1e5121e03e42a6892081f3166c2c483e51f0e308c26a86a72c4d00764a580b507ce01dc2a08199003a232c06488710aee03e4489855d0df6243207cc4a3039e03e22bbc0d70aee2424b1588e4803b252c0cc8dcb0b360f941f488eb062e349c6c88d990b6a113c6d492ed09aa00743ee48eb929606742a083e707ca253c7ab810b2c5e23aa37dc59b0b12135435386fa924b24947c54d2f9f4257e4aa84d2786320c5c6d54953a3de3cca4a7c3e507d23f4c7ab494b8b12165c1f283e90c6a24be8e0892f1ee6115c69743eb87ca0fac2ae8500928f166c2c489438d4224ee92886a6803b089c18b830b003a16242c88f0f21b236249ba93030dca357c1168da68aef035406e88710aee24223b8c771094e4162497c44f125d24e618c8f8a91d70f941f483eb1be23d6c7b18f650b6a23ac0cc87dd09be362a497c4691a6d241e120822291a7234c77343e787ce0f944838424924b35242288faa920f165c46995311dcd23aea668d2691a70f941f488a19d62113c76448798e5a1c9c37648438ba6540237dc3e507d6367231bc649225515de1f383e90df511ce4a984730c5a252a239c94b08e6251c46985410aee21e431b88eb0c921cec42188a1039656fc8ad880f1022208441789250e26241c4a7831b061e4d34b1248d388e6251c8f289430a8e57dc776487987ce0fa4249849b298224e22bbc63711d6192443c81cf094e448a239c4730aba252cafb862d1276166c2c483e507d61a9c7dd447388e6252cafb862d2c6a250c2a683e91f5a10b4254893888e758d44a1854d03aa0f9c1f485770e56252cafb84890c5a3e7c49c8fb708e63eb2421c3e907d61be4b1646fb8956530231bd5f7229e210c4a1895312961ce4b1589390c8e18dc071919f125e458424980c92b2e150437d84af128d210e8a781d30c6e0324aa0916101c60f942c883e907d64c140b981c30e5e5424afb841d05ae4ffc85088431a4118de4698953129618bcb1589390b12165c31b83e907d6499c8bd963ea4cf234c4a9894b0e72191c49783c3092e4e148468833128620bc8f2854124cd58fe4a1842d1d9d))))) (q (q (q (ReplayFast.packedGroup 6 0x236c837886aa31316e43535181898a0504281406d80e201b28bcc5ff0bf2167a8b3c7390d1a0d9c38a9195266145860be870524ae133c1d8514f8aa657a289fcfcf034144de058862104f537d632386312a79375e6fa83091bad447e0768028a22706cc0b350e98e7a18cc1e49434a1c3032c061863ea1b3129c0e79112a173127ca0c46bf849641ea28ac51523d21afc17844bb824212ea37dc54d0c8e1bea859c7390c5a47da858c4f1218107b60ec81eca0f3155c2ba81b923fd3d162a98f448fcb014409584f5028917de3f288428beb19cc279882c8af717dc2bd85f4a0cf1774ac55065a03232da003c0072c21417e003960ea093001c8f344b7800e12da080c00702011a7e003869ea083001caef5009800e5702802c0072b2110d600384349ff7001cae746c3800e1b0a0bbc00702ed1d4e00387529233001c48c4fcf800e46e235bc0070d6d3f0e003918094e7001c5394a67800e299a77bc0071ded3d760038f5c8bab001c2ea46a9800e1aa27ddc00724a53e8600392629eaf001c8204f1b800e42c2735c00723ad36de003917890bf001c42f4db1800e42ca3a8c0070ea1367e00390668353001c0d44d3b800e401231fc0070c7d1f8e0038ffa8053001c014459f800e167a08bc54d0c8e18b439c86f70df6217438940e78f3a1f8c69d80e6811f001c0478f1b022d353e0a5942a9a3f50cc6de4d0f83c2078caa648ff8cd6347a44dc4ab20f1226644c889b06d223fa44cc35d06a22262662c1c92a9132ee0f381e325ed2de639c8b7897f707341ed48fb8e7a23ea507c73d2c3d0f9e32483e692af0edc6a74955893e447a16fc1d12bcd05360a682de91d34fd447448e3814a238a466c59d1199252e9d5809a85d31674174493382ea3d5a41fc1d1107d24c60e69520925b1d24ab24929800e0af40a790e0924f1cec98f48578396215a379c03f0de523a630d948a91c752eca3a48cd8d8252c2464c1e7294d23161b690b891631cf4a3242e98d820ba244bc2391975225607694e691270d64507487b8e8651b243acc05283d1ef62ce858b0dca1a82384c55312a11aae1828e7a8cbb22c41dd88b28a47418c85f4477894a02ec318905e86631d144a54207a27e4194163409b840e0a040f081e501360a0a197c6f50dee1be4a4842bf8aa60afa160c4a92b39081e0f381e50a462384103801510f5081e10382c10a46238419783310b3a162c46486a108ee3aa2198c34d03c2078c1bc88cd1192224c0a483c708ee486c0e483310d563aa43e683050dca1dfc3de8254865f0b0429188e10e7a081c0a781e703c64c642f48893039221d401388cd11be0d6432495211d0219747148e6d0f921c24197882090eb148c464859d03ce07842c594808d5707846e0447783ce078477e42dd89264872160c20711a20b0416e8fa712590e3e0f381e308ed0b760f381e305ba248c1c7847786f2009a1c7c90312a216742c5894d0d421a3475442dd86620b74481433183ce39ba160c8d112a23e9c198892c840f11dc103895111a224b416083318782240a160c1e103ca0acc459859903c654c4735420783c207947d082c108ee16740f0858b0b32078c2c988e1119e21ec39e8e2b1b8208a41ea87d10f92081c0e48894858311dc0a781e703c6079446288ab116221d439e889710d238ac7278e6f01aa073447d82c1071e1f443e481b524e2051c19886ab069622ba44bc0c92a0522066cf89450396227a43dcfc311a10afe0a78933110a03546874207829e079c0f181e51c56393c737820705820afc1c788cd24e206d4355948c90eb23141de88b08e33128c80485688b231d240a780c91116128c8ba452383c207947d0451b8fa21fd48de447783ce079400a4391ac06336a196c0b5112d053e38c81e303ca4f440a742898aa625d2117c22f1b61053e0a7871911d2238c258414f8e320e440a7925d10f6164424e8886829f0e4438c814f03ce078c0f2925d24d20b44398872f037e07048fd83b510ee07444398289111621bc662834f287a151c2a8887d23fe2202144c87710ea0ef4445414f8e32053c934873123f60a24491428fa80a204c423937b02960c2444642898e32053c0f392690e5e07940f182d1037e0ed4496890305ba39d20a7c391039e03cc38c88e903c60794144814f08ee4124147926905a21cc432080cf23f60cb449344778512079c0f28e75071239520a7c591029e0ef44ba414f81ae073c0f181e524d20b4439886410e5e06fc0e091fb1256053c1ac88a4829f1d247e7943d0fa215043fa847708ea0fdc215851b0a7a25944b486b5029e148a144c71907220a240f381e303ca49a4168872f292624d22c8c8e912b10a260e788e9051244ec14789311a1225542a3895a851f510c2358590851323a40f081e5076e3eec4988289119e540c15980b50c4a2fea144c1e103ca0a245fd828b052236da144c1e103ca0a241478db68723238c38c88e912ae25b432381e703c6079492e926905a2221443d87310e5e033c0df91fb076a24a44998945065b079c0f181e50e8e073473a8e551c620e3c1c8832d065e42aa865c0d7066521ee471871911d2432c43d8884a197238c38c88e9094e127c4ab5049a2ee44ec43dc49b10f53f4e0f381e5274d3f0e1de88ce9f77079c0f283ad075e06fc39795829edb49441c249438b3a162c4a14f03a9fa) (ReplayFast.packedGroup 6 0x453483b496d860a0c4477d49698b6e4a624b3cf7f1b663b3c2228eb692cb054409b495ba80a412cac94959a63a53b24a8c1d32431253e6c28dd71aa125368fb9153223125262e08006928724a416c4941837e41a47f5864d091d24f609a867f25fd24de2d2901092570a040294923892e2d32405c5b121f11df6274880b0efa253a48ac51902a60512483c907122a368c2718d8e922b135c26c8d94920f364c6d648f9a81a4aa41bc8eaa91df0c74ab148e1887e10f430e853a91bf04347ab48dd859652da46dcac510760d6c56448d5a48654d2376c73728c51a5e35b86ec8afb169434b932b0be505f685d91370c4202c40f2804d20aa4f043ce91b524ae05f40e9857d2421233e2538af28f171e2c41492da918f161c3034795806246da170c66b064a0b843ca92e0914f0a7c9b285852121229614f9092913f163c352488d8dca0e12445c97f069e260a3c7c031046a1e3a444c5db120d221e2ec8408910b0d4c6184881807654da43fc815200e24d243ec9ff0aa2283243bc49f190521ce0a5888c90df0744a9e486b8b8218e2434cb150d1a2c4a433c00d25c920f62a9904e8f631514af441af90ba1f1c42c87ff035d1ad635a8d808edf125cac646bf801e40ca355c04123a91a662a9943c8b3b16f435f40098cd616ac386860d0d3220f481d87b1001116462e491b28a2f13d49ac45158a2a054c28b458b8b721b949ba451b8aa6153460c416182c221bc0b0851b094a245228dc8d512290e462358eb6871f128c199c55322750cb639c862d1cfd0afe35d86ec85131d5c3c4878b050b405c41491fd06464a220b0c01b03c2078c009828502c20afc1448868857f0afc142888702c2222439f81e103c621dc196825500ee0dfc1a6809b076e079c0f18e0110fe376c433432d850a221c15f834d01360edc0b0888910ee4cc43e688470e7e079c0f185e906fe3804a33887e857f0a140b08889065a22144334161850a0cb40f381e310ce0584013887306a6162a0b0c285065a006c0f0801302c221a404a859d2a5e146a0b0c34d0c0a0a14443809b076e21dc99887cd0efe219c0e4838f10e605240f081e304aa01dc0b0813b10fa494446d82be851302541c842858b220a144538973029e03541968289129a0d943a3858b070a089c35588ce850b164419681e703c6222c142828f9c020dfa142c881044e0cb4144809b03ce00940f081e303ca004c44f828f0b3a095414285e91ba636f41848d4d032e1dbc07b886b0952462a147c89f065a222c1a6828901360edc03b828f12924ab44b2428f829e03540f3873f094a21ac19984a9127a25141478e78913f0cb4445834d1102053c06a809b076e07840f188a5113e1cfc0e683d30f9e20d4463825500ee233e2528332918f053c32485e9094a198a445c58b06ce0db444f48818b220cb41c28881110b0db42c54881803607840f18013012a0e44447486b83ce078473a8edd060e37223b7c1e703c21c266788d01060e345228dc1e703c2078c28d4591829e03541968289003607840f180130b2201dc04a860504a60d34384876f114a227c3fdc74706651dbe38481e103c6006c0098289065a164404a860504a60d341c78077029e035404d83b7038e03fc3b790070efe1f3c1e991ab12451c260f081e30036004c144832d0b2202543028253069a0e3c03b809b076e1c24252892b129205246624709894a22922c8c1e103c616742c886ab111e181412a46ab8136079c01281e103c6079400982851ba636f41848d4d032e066c6788dcd08d6374435584671b851aae2cc9566850b11c4774807d060e0c742d98e4b1c4e35940a2819709aa340407b82851cea07c4a3787891ce241148768f0c8b2302042c8459d83ce0784435459183c2078c66d85e9044e053c452889f0c920734445836306f6259c65d8493094e06e4ab588a28b17079c0f0958e865b23e44a182bf81360edc2ce858b0b32164c44082bf07a20e1c47788cf11c223743fd88de857f026c1db858b0b323e9c19686351cd202d40cb88c70d561c2415f8590865b25b4442832d12891aae0f381e11ae61aac6e64935839e03f248ec4f90851243e316901a91f3124c2ce858b11f2539435048fb8e96498247cc8f9110e128c4b648f9894a236e2508884911707840f1890f06c636fa435ccbd23ea332228dce271b5e0c1c71d428990d6146c144849912b121ae443851b91f20a2604d83b70512146c4458f092296222c14489372272146c0a7874510d620e493a845308ae4e1a46bc7d110d7205caca451b829e0a24324809b076e222c06a851b128a25bcac0926b0c4a18bc05a94ad11b5146e144888b10d6053c06a864901360edc4ad89510e8e5604935957f08ae146a435c5990512008421f809b10d6053c4458649076e0cb48468f03128123560a7864901360edc48e89030c5a5602445c289111621dc0a7864910de23543e788350c5a547246ad21b10cd2346356836d280d0cb60a780d50c92026c1db9581065a49aa467c8cf1a12235a144c8d112da026c1db8949051244ea468c5990042026c435843f079e221c4ac893512ea252447d87d10f8e3c0c6f9896890d707840f28dd91f3e21ac46a88d111c2053c04d83b70e7a45d4abf87d10f961fd441791bf237a235c22b84551a12283c467518b83c2162c2cc81e51cd218e4146814f11be)) (q (ReplayFast.packedGroup 6 0x3b9c75884691a19378618c83031bc13e8e7be8a8117ee0da45744f8586c60da45434f7d9efa0d941b18a269efb298c1b78ace9a7f0d1ca3b8d3a9a63111c7d18d3f08a23df2223c4471a612156027885489b7136c9408f849f933f2468991351a153f26ac88fc91d5d5646231845d1d6d2f6e5ed845908be3cdaac6c2b507360aeaac5cb0115ce0dcc512558386e20dbc54655819d82372c772942719ad42c617f8f1e92ff14fc858897e9f8751dc7e155799dc6343422a8ec8aadb0db46334f4186ce0d9454a4bdb9e863cc42328f4094df3a4c22d8e82910b22145ed8a63069e29ba5edc35906ca2f6a79dc44f1e750bae04d82eb076555a67a78f3508b63d02230c461144955961b7835714d9558e33a95b2915f22b4457834f1165465e7448e8308ba340a8c7c1c9078e1cf48cb4f019e1e362c6f883051e0131166508c45077a318a6a2d18f1a8a3ec422e8f868dab1cdc34686d485d709b417583b0a8bf18fc28c5275853e426cad94d398aa634e288bc1c3015a09fa7c1ccd91c6a08ac6e64add95ba49d47c18906a14b586c15a4d398e76445ca2f459b8e76166c2b44d319a62429469c4d25a7b63492a2cc37328b1041e087810703851d3e09c874eaac30724a26c3c728990bb6a7182ec873f0e7c17740af815e10f2aabcfdb0441552605f80c5005154eea3e8950aa6f1e741d955358aa62d2aa99c39f271d54be7f08e811aa235a24a8c95107a15496297855e82af055c48c552386de0d5c519438387063a32a90c401086954761b78946aa130fdc92c55038aa629029a0d34107b1331e3a183d4955b2abc50d8359155908a611a8229198d5406861821ea9e74e5c0a194cc803b0f8400e4d959b2a0f42a76c5a51bb134c67be90a51a61539e04d81a5034e010c7e754cd837a02cc69d4c15813630540d154c1817e03147ad54bb899e36721d7c3b302ea27fc1d74f5b9a7600a40e18131069534ae7ad86e895b30bc49d4446195ce0d6456c444788c2111c22c8d2aa483062428448d591aa4902584cb1b145a2bbc5818b0929730dcc270436b8fd252e41b1836b150952e641d837506e2296aa53d4a71da94dbe9b78cf0a96f52e46e154b183e6370aa53cec9088e3b8a103c003025e141a06ec0dd040d37661198dd89eab101c014406187be0182691cf551a454fae1d293eaa9272c548a58aee9eab115c7aa43ab82b21b1c0e183ab0e65398650f8a2306ce28aa44bcceb1f8e385c44b8f9a99ff3984a928cfea923372c66b8ee5291f225c7604a0f941e35a2a46cee70522372a682d51910750a5614a8dc11a0a0a4c753415b8d76056aa45c14129073eec9ca5481807a3532a38c5af2a75077668081dd1cf916d608485b4a6f706449bd546da3ca0d2aa32c251273e4262289c5130e6550d6a1a8250a8c734ec1bd47038e061bfc8bc5171811245c2571cae30df22c52836c5bd20d916d608180030fc516c62d885b52a46388a8fdc3b50dfe47ea9fcc5b90cde1a826aac0a7092132ce2de91b2817b355405e93f9196550d62ed8d7c9f5311347d454338b7a4262a15c2cb04a1507e37f87030d3d5066af98eaaa80f1cb4a034fd99fb24bd269cc4451a71503e2df863c923302fc48c42798c3e09e2a03c62323c94fd669d837ea7d7070c9ddc12d13fd4eae382940ea74f171c377537b830a1aaa998c5e70b3d46ae00b91aa8747439c1124279874609e2996c5831af94cae0088202a63f19bc84a531985ca3eea6cfc0f11b3d4c5e0e981a0a5fb1cb41cf834aa5ef238442748c9809e232296dc1bb25b54b86086810503854b76700924b28d14b6ea2b858d1af94ab68f28732a51f40e42585289818a088a28ad0350a293186630854518c54a062728906a4eb241c2748adca4e704dc014488597ee2214540526b8c261bfc2cf52678e9e584a4e3c9cb12fa0d644e352638b2a09f26eec1cb1bb949861d183d0a4a72fc46088699181521f643e85430a8e281a921c1cb130548ee02580cca45745bc1da91fb8e06167a8fac9f3093628028f7d03319d5479e02593c0905b04bc4164c3998ca2a4c1ac8c38a3cb1b14360859ea39f3fec0bb853c8ca712848e7464f857a053c329864f20824f7a8ebc61d0e65473e25189f8a3831b743718732a373185c2cf51ab803e056a4e8c4a113a146a609b89289e0748340c681811e05467e07784b0a32b02a4078463daaaa18f28c5c249049610a28a9d1d1230544669df93b6a1f3029478c8276a0971e74497503b8b864c4a819c15f1b51404687184249feb4aa42124fa7838634ec6be422384463f3c7cfcd3b03853dfe0df81bb03451bae39687270dd53c360c98187038521ae734960b10d536966d28c0c9e1330142584f0382b6070a77dd07308490bae175859e9d7f12442584e69809a0332725c3372551376602e85d125b9375e05180cc9b5b04a40144d1f8e161c44754474f8e9e347a6d1c5c509e64a3a6cac1d302e206826c9c3111b91363e1728275005136166e98ff51de9360605980288a6f3fec29b4d5186220c5470c4d09825a056a664c58d04fd33167508d0d1dd23b9cab08ede8e9f0c743a742879b9a396c1438eec997704dc1d982ee986348ec7494b4d87be0f8c75f4697a0821a5a562c70b1dd1283e18e8f6a93ff19e4178497f9ff614f24bacdcb12e735c41828e7883bf182c0ef496f9186) (q (ReplayFast.packedGroup 6 0x14b4497403788ba29ac20c801f001e041c0a283852cd229ac35f80df08ba043c20e80170826041c1bd801f001e05140108fcf03860cf419c91e9069a12ac25780f30832124c03b838527be3c4c01b9327227a161449783910ab610ea01bc01f001e0514ab786cb09aa005c0108fcf006e24bc0ee83910f3a528c0cd83b5056a34dc47f40379f1e025c31d82812cee00dc38494b708ce58ca01bcacd26de2bd423380371b9959de00f800f028a156c990951eaceb4b4489a410788ba106408383850dc60dec35e91352ce7555444856719d5e44d23a9d1d70875041e22e8419020e4c9c89a410788ba29ac20e837b002e106420991e90d7e12ac257810f01be008400f800f092601dc083837b22220d347e78753227e070c1db833924ce2b34929822d2b22156c2ca843a820f0cf40b78106acdf119c20c8e82acdb0c646e5566b80060512b34c4fd0d3a0e44b33d29917d5599693d8acc94d729acae1c41908b94e8e9d185952b854f46af393d0a0633acc8185663965228c41b78aaaacc3470423d8700acbf577cae0931b062249ea535d13508ba29ac25593112a3d5976a7194c29aa335446df8d67063a3a52b2dd1d708813f461c0951910762c04b1a8eb39ace3a541848e6c87233f4468383911d650b8e15a8ad9051a00fc1715639ac72372a887c36906c628d2688c28d07360a52535cd1108ba106489a435186d20d8c1a88a6a9a23117420c93271a221e6430a88910c760a04acb910f0ab657dab2ccdc128de3a5a688c45d0832547a116d36f15ea3444aef84510459595e96a95ceacab186430e907d2389594e3518ee888bb117476a56518cea1a9a9d3c04521fa4e9c89e564f9cc23a32b26d3a106d20d8c4c18a83093e29eab25c4a319391176225845d0f72589295fd2bf0a111176686845d1d61591eb2386a6ac9314b47885647a1b619ba8ebc61923ad591618e8da4ac87265456884a7159d55962c2843ea9470a04ab2480da9462032aeec04729b13dc632d8ee69a5b34b422a8f70aba7574c25284971399574e4e98499180556f6ae984a3094226826a8cd511a9a50761898d78a1e35074ade89d0a05740ac50d4d4f83a643c2566cacd159e287c6a78ac8a92b308424a8c029b27364c6b74eafaab62242477ceaf1b923b744778d6ea1cb57749ff90e49cc30dac730903fa8b252545764da79daa3b247198ee51b963b049ad903f1b4d08b61168e2eab8b57141f54a0f941e3702a87c1292a1d59062458489242206ec0e08f74a84b011487e8201284958fe30f861b2381581e76a96071dcd58e64b68d70ac6b0d8c1b48a7c86bf0d7c52b562f894e27cab16c617112158ae35e9554ab9f1b8cae756279dce3b2422b8d0cac4b3b5477384631a19548ea919136ac3f461c76a560b8b1a582c8af561b9a163b1c22a8ed69a373fb468d519b8e42466ab09c74b0dd15816aaa8634abef3ac468684671dc5577e6788dc308a2371a9e4d5db2bed383e310827f2bae4c2a406c80d0e6523fe14a88ff1c1e3ae474b80091ca123fe6e888ff1de91c06a51843f087a1c048e047fb81aa1fea707c469184633c26edce0f24212cde3a38dda955b09a4aef403f966e2ab201cc03f0071380e9e48e032c09571606d941106de461aa91d2110f392cdea918b3706ba28d2a12d5c5012923fea1288feabef4c2caeb92b68d031cc439786811eb9559689b828c918f163c4634fbd89ae3ef2230c4612aca30b41ae8a7c95c32b8457383bd160555363cb84b0a1733ba475884e31dc540c66818e951d0640c4736499baa9a266a43bc4a710ed1d6e3ad954a95eb57dc75a499b9daa233e4cd8af5133642e446756119eba123a01cc03919e1480e90186a8ac1f3014a0655f99d5e39d476e877d1add57de716822d1b8557ce3be8dbc87d73a241f58e82abcf019c10e80e310c9577e10c859ea97747947e150c99122185c15848098b2a2022704c011219121d6a0685e510e937de26a94ba99eb3a84774831b1ae133ce67a8df71bf611546794df7889a114467c4cf599ea37dc2338e08ab9f1b74aaa9040ab833a1c68184511d054fc60dc819e929349744a44d8f83ca363a46fc10511bd1e5611c879485c30c54170478f86261e3a6fac4971be9376e1b98dda80130c0c00450e98a9a43a20d7c54b035d258692e89609243125c49043618e6e0d82003d25d000d1d4e04d8752a5b718c49f844478926111a934c2c925b51df601e877ca167153485945978e86165a8c0c55b230141269349048896f161425b4fa1a4ba3e826d8d25d1b610e7e33e839ea3cf0a7c8f3503b854240ea89cc49f2271497692e8160a93f14b427685850882007c2c384d0a3a70244045809302c200a2005c3e1001508260ed820886c30d848e9457f82e2527a1fec57f07f956ae1e495aaa6bf07249af51258e7e4492202c40523d11d6e308875a94e7079c53955ad9ace3a0c6df88ef1d2922062e88880ab3b064c0c386aa8897343476a844b1d91562e1b5958aa91b0dd44f742e39d0236fc6818e831ace0c5c17152e5a91a3a827a1cd0d1d62117476a4f3980824b9404a4445888a116c79c44459e7a11147a142eb82ea0baaacdcea12ad33b9c73c8ee9001239625edcbdb2ad13e1e98e90769ef73dec22f8f86ab2f3ac46b88dcb11de3ba2ac8c5070a12156c26952819d72370c18e8d6aa26b) (ReplayFast.packedGroup 6 0x43c2fc85ff083a105420d956b07021b9434d860f0b32026c0b0894b07a21cbc3828ed52b9a4014ae2460f806e007420e841b021e0e0436d86e10bfe17e482091d7082a1a6c11896110dca55ac2fad5c51da90e0600e803708360e0404d819727d90e0601b89070206022400e841d0836081c804860e821f00dc087817d82123ce2087c01d02fa231c94880371e72022400e841d238a552c118960320da106c020866d20be0e046a88ed5021e29ba118c1bf02061aaa0bec037120e040c00e841d2c06231c8e28415083608c42dc96111f4a05f2118c01d006e107448381030112580c20d8207201205f61c28e6107d5023e35e8f5a803b00740be9511011200dc085808f0d9617d420787e7281257341008231230e3b647188e890cda37246b78d9311011f9e01b817d011219b42fa817d006e040c044810b008208043f381e71a1e25d445647e7a0be0dea336c10302122b7232ec197013517d60be8037019205f401b810b0be9183e31d89668beb18ecb0342e99ff614ea0bec037159a00740be9409006e010404a806900c6023cace924f05d2106424793a713350ba601b8041003a05f4ace924f012a01940318175011e01a446986ef1a82382403b841f092649e43778231298659947878f271be20c446c5417d806e2b3401b8041012a0074032890700c63824047817502fa4c3414f956f242e0dec35e834b2a1644f20bec37b011e007435e803700820254032834b00d2350435f8e0902fa1064ace82e900c605d42fa934302e24584ad8951a8beb05f420c890707070a04acb42e98a0614249bc896f11861c14b30417d806e2b340be837a843b3a7476e8e751caa002476d417d806e010404a801d00ca023c35e834b006e010404a806300ca56740ba801d006e0104a128907012a01a420f80651a82382404786cb02fa49fc8ed858705660bcc1d29161043905f600e80370082509404a8069083e01946a080631c12023c365817d268617d40b89257043b56c46d3417d8a0a4f7cab7896f1186123c4a0953682eb06440c281c2811f019c01b8041012a03240474133ac125032047c01d006e010403380950216023c20f81330dde4a742e281752bce05f49898037021639720bac067006e010404a810b020622ca099c0370082019c04a810b020622cc1bd408f82060424085806700821d84a068133067a0544a04808e826750340f180a3038600a40ba813323c1077e6a88d04803b00dc59b810301120e0c20c840f008201dc1c2801d03be57fc0608fc30e521cc4896848f2c3e080411841dfabfe1e84118863b03be029c72e41df9f861cb482f888f1fa61974455401d870a00dc59b8103021202241c1841903c6077c1408db7000604bca7182e90c1e0874af390c51ace3a2c7368ddb053e0a9c3ce85cd0cda36fc9d08e931d0e00ec00e42e9806e2cdc084810303c602246db94e301820e0c20c804105d234ec69f91df0d8a1f9c8af89491cb9077e0f18385006e2cdc081810901120e0c20c80410f422bd4307821d2bce43147488dbf1bb62b5c052858d0b9a16a4014886b04fa3e9409794e31d260e1c7438e8b1cda4e840ef4af5806e2cdc08183830832078c0448af4966f00dc020809500ce0e0c20c8385040239841188e89006e56749cc95bc91b71cc4a0348078b0643d2087c83b021e236a1c1ce6107062cdc01b80c9100e2cda64fca17195e12746494c999ad23aa45a7c3091cdd2296a358d4c900f00dc020809500ce058435f8d3b1c120a041c28e61100e0d0c7e18e8305e61cb41e78037008202540338acd2b3a485c6b38e8f114a1394118946f1b7d2cde1c28907011200dc081810b2126010403b8b3703c6026c11883b7111d2cde01b810b02062bd6020905e95bb000c0cb809b2a912b5e08181091eae4f4209fc03d027d230624a8b4e917f55a4773828b1cb122de32d8e929167078c82f488fa846417c46088bf111e22dc59b88b2959b01040bf818b23a929ae0e68b78944335a474b8ea90efa39ba483cf39006d23fe2c2827e8d871bbcb2744db95ba241c27384da8b131d2c351445d8e96454221dc38506f61d2c35e86e886bf28841a78a22820f05cc08342e3ac7e4102116cfed0b12346c2268d1c821f0dd41af41078ab64c5a04bc36915ad00de535801f001e025c0a2845d083208b4b348a6b002e007c04b845d0d7e043c0078145045a13f4a7383b7006e3984083422d812e00dc22e841d08325464377883b1cc243bc08393271fc1041e6818e812cde066c7474097806e29ac35f845d095e104c20e8419092601dc04b822d2ce244443778fd10a2a041a116c097006e29ac35f845d095e104c20e8419092601dc8f49671020f4444a8c86ef193e32646518a9510762c043a2814b2c6a43fa04bc03708ba29ac35f84ab083a106400f84d508761b0c04b92792cea428434d8107125e1e74171410788ba29ac35f8419083a00dc3618097087649e4b3a869d2532041c116965e8d87117453586bf0956104c20c8021001e23fcb3a869d2bc21b0c2778beb26420e4247fc43b14d6007c22e8413097e0bc426a8037083a1064a8c86ef1cc240c221dc03708ba29ac35f8413083a106406f801f23d2025cb3a869d0d361af489a88910c764b5494c800729c23992083d60b1121025e00f95190dde141c284883b1aa24c9c89e858709a6)))) (q (q (ReplayFast.packedGroup 6 0x30feac18c5b06ea30fa6bdc193030e585229fcffb0a7d0bee17d831505fa35ea17dcd8d05f63c1256ed1bb15b93956a2b8fd895eb04a49c74a95952a29f41b38a5e9117222c4e3437186e22bd271ec5bd2121382623e81c28f2b17443ca4df195d20f1c58a4adf95be4ec26f4c3c92429376e5a5894716c936de7a88f530e1e3d3a6d4c73d2681369eaeb855e956f2adc4a38aae9b270d447464d559d523a9c3858ea29a6f02846aa4d35844e434471e4d3181624f22696d06521d9343e2a9859a99cb0704a664adf95be2bbc1e28ad498f333945fe4a9f9a1e31e454f8a8098f30db41b28c789a3b485c98e95749a373424a184d0f90762fdc1b98a62953f0d9c54f4ce5950e0db46404c8f99ca323c2328f3a9a0b05040bf806d0051339679b8f4f089a3cf2660c4c520052b7e1e583c9159121165648adf07822bba369c8450da532f606580c31f85327e95f9076991f3cd42298f2e988b19dc265437186e20dbca46437193060dc44c84c3fab0629ea030c669024201824a0c47d01e122864508ee686a30d446224445888a3cdcaae8f3083ff07fc4a047a1a7aa2ae20ffc63b03fd0d5e4b58a1e83ff30fc1ab964f0dde1d2c37881ff11aa11743d08c8f188a30c2647d29d249d1e861ab964f187e1bbc3a586f103fe502422e95110852109425485e10ec2003400b801920920334a51892e83ff1e840ff8429084a0034646c4a90bc1311604b927a987f1f8461f8c4506ae0a3464684a9082e412a646cc3f188a0a347e4840d2a4634f2622d64f06ae06749274c3f987e41b49724c3f8fc20a52600c5bb07e92f9ea7182f092a7104475f49079fc2241c4a98ea892d73a344b58d70966f372466a82351d112c0e8518e88845308a471e4af592ee506c4d14adda35a167a56bcf17197918262ed86088d931ccc83386c8956b47941a24ab19fb65522555d17914af186c30f8dba943704cc21347758102071c3ba49f386323c92493c3131b9518f63188e9286af0d5cb27435d895656621abc94106ba1bbc34183570c7a2b3c50f8ad115922b5431783c9124d22ae1858d8a8c7b3a341ae86ef06ae18f44f9868306ca2bac577862f0796249a31ecf7d15d10d7e1fb851086bb0d5c1ae835f159e2b445648ad5079212848a5435f9d1a0d742ff8357012e1af41af86e10c7a286c1b28aeb23f22bba1afc3571d1a0d743f088aa812f025c1af48ab9156286e51389f3944628b42a989f291570d945758aef0c5e22aa4e8c2f906263c7a455c63b293515de2bb865e86bb242c1ab8ab714362ae42fc85ff0fc233946f4835d155e1a0c55b8aab11562aeca2783c7265e2acc86f93e7156a1a6c2a08ab102e610d21aecaab1e9a2abc18e85b306321d1416f935f00b640921abc9d10fc208be1178e8c86a30d441ae8a5b06ae295a1aec36f06ba2f5a117ccd7046a372a114c229045d2b367ae84ab0f0527464e886ee94df3f6c8ac49fd83023f6a4f9c3c521a927460fe88d493371924a8a497585fa36f2117c22f1981255e0719456826304c41d94953862637024a7d4e305e52506746890bacc6443c81549079fc23a02467c2f1206a3e4a45bc631276922ce92b90352bad22c625289d0915f3d7424448ad97ce0ef4612489998fe151c638488f987e0f0463d486b9ed221ac7b348819c2e36a41828f1c90d7196c7af47e78aaa22c2223c4a5191900fe2238d31007e34b235fc497094a27ca355c26923c919b6aaa95308937327c24d8a13093e323a24dc49b094e27f22c9cc450b264dc232ec4971905183e2508497180117d624d893e873b0ce41ce81c28b27126cb174381877a311a118c957129d05f64ce8b0315ce0e3c57e41778caa532a084c89101131d34aaa403f88ce34d201bc1bd27e100860ca81890385007645b8e90803700dc01f801b02c219b401f801d006e1074010809b055e05dc20d960303ce078c2c9808920ba009c4a98899115d02260f085990bea53fc4b3403f804200dc044817d0212040c001803e82fb022456680368113007401b8415004205dc0be81030112107420d82310dc21b6c1c088912c0d0e06aaa91d712cd08c62dc91c5118e4b44b08843f12cd05f601b8041012a018c03380651c12007404485b90042107420a817d0dc21b94469913129860e040ea81b71daa183c2ca866f04624844471819111220aca307d61104610e0600e808902fa1b9401b8041012a019c20e91311daa382403288d329861054031956b23aa08c44a0848a846343c4b2688ce82fb007487b8089806e05f40c5808882fb00dc01082310112000c01f8acc811300dc00e804121fa02220bbc0c10d7d043e0bb853e8113007420d8383004100fe0448db68043007401b841b008241b4087838102fa07940f180210cba17d437086e50db63f0ca078e8d024600fa2fac1e72222499c485417d806e05f400e810f0bf217fc01b841d082a106c020956b0462183c3728907011217d4a718fe91daa1b948368fcf0d564144a91922b07a20a0c01f89528d57122cae245f5803a105401b841d01124024245810f0dca55ac20d85f48c1f00dc30780890cda08c400e841d021e55ac1c0906d08365524a71812f1b3a499cafc8c0d0942302a307c0370462007420e810f2ad60e04836841b008202549bd8acd00ca48648888ff31d3a3aa46e096451ad10e0601b817d003a) (ReplayFast.packedGroup 6 0x9540fb85c32076008431288090c6a36c4309921725de367c1a68429092612a40788fe11d4103c685c91110f1a051400c812501e23f9a6cfc1d524a240e42ae8f2e87573d1c1d546e9915a305a1d5c0210876008470386e9075608f415895fd004210a42bc90e70952075406180cb1b3d0eae01086e9054e185c21484250af2439c25792a109524aa4899919517d605642b6856f0756445a374c6e91e8f57f47d546e98dd2399e21d80209c0f12bc2144db98ada5812374d5fd1f561996010820d06fe1d2c37486bb0af33e1c214425f8cca15e201ecf47007a097a6c8cd5904be37e47c58e67106e3dca12fd46f07de381c12f8db89ab33564a378d909c0b1e747024e0f9dbe135c7584bffa77e40649db4ae18ba62ffc6de83031ba51c1657096588043008421446c9a56e02c4404930b1c1e1c1481b833b0d91417612a837925510086010905d2542109282fcad1159226549028abca0bb0084153951ea08f202496a85bf2b9253e42485031818640ae0658028a00b3ac47d3d46f1b95023e19b92ba8043008406480cb01860abc04d82ad05023e9c12a8429084a12c42408403070a0dec0478fab0316565a7d3c02125aa032406580c3055e026c15686251f560d34214842521ce12c42408fcf180a3e9c72581930316142477d4fab90124b547d58eae9d3337047528ccd1d323fd63ab805f2555177e245848901da177a7f6cfdb067a51827f4c04f25623f62329c04f238d111e32984469eaf4c6c18d89249a0f33c4a378d069e87083412a4d81844a0de411040218042170c33dd2992a3d05f6963946d06fd042616881bf038246a201fc1bf0376067a010c2810562008433d803f0212565c36e92ed0dc619c47ab41098562008433d8eaf27be0b540dd8108807f0ac4010867b079e06340c0803f02fa4fa46cd938d1b023c2612a83791fe936061bd95a325aa51a20bed2d502fa27f612a83791af905f696a89fd02f900fe01082b10f1a06340cd8c052a8212c4988803e8cf757f4312834d0e9a0e14351837f04aa53ec19f8213041a0cdcaaa8d8100aa3f3c77d939503a64c5c9c68fbb0cf654944b24efba222499c6d28f389b030e1412a837f041a084ca7d819b031a06043c681c31b0246d45f54d8181e214be2148481084901ae12a838480430ac403582551b0200841bc82b12bfa4b54ae78509248206546be81099e1210a2010c3cf04aa0dfca7d833f0e9a555410681090a12141c010852f0e6619ec2418f429b0301ac12a82b11b020de40c68141028606047ed8fd31c3b4b541124d81856201ac12a95fd06fe53ec109818d0282050c0c0819b038600a47dd80ab1b0200fa035c06b05623fb41c2902b00aa57f41bd86bd079e568c70e93e9020e0d2c83b96570a0d38761bd95a30d7a10a42128e1d0a12141c0c481950ab64f84404806d09a6120400f8f5a8c9f1204258406b9fda0154158837b070a0cf43278efb00d63fa277dc0211c3a1422327c64f04323f4c16a95391df53fb6afe838506f61af47f6903127d20d2c0949004a06357f46c08428a057193c1695019828240160a194829fdb05040a18fd3281a10927f4d2d5044138763718e1c9eaf3d5c2144fe1915a3ce27ecc2d31b620b44398872f125204a4a83417d99b60edc757819b217205f24fec9fd04413f4e327892905a93f466e68eeb047233627dec0ab26213ee63c681451a7604a41a54d81896210942018d809eaf3d5c2124f09aa823c221d4c33906760ea43994fabab9e1e92797cfef1e5e1ca499d4f878952404253cd55307720f1c53c4d81828605047e78d8093f33d7c24849f78cfe1402223c44713ee125c4fc4f818c92208a7beca13094a32ba7b4d4bf0e761d14658467b8cf61cca7afc0e9223d3d5eaaa91330e653d4e7c388c29c13538c9714d43a3fa40644204cf78e56179a61ed3811c1124e6324916a88a3533c22889391bf111466a18cf708a20c647d54c17939e30342528f3889c32ff460b84e114d11e36007878c8cf7430c32b452f8cf65862289d0cd0a5e144c61e4381870232927a8d2d5253214fa6c0c403090211e46c04f39939e2fc45b98c0d039a3ce27a7ca5f17e2256c6054f3d901212c4aea90c08cfb47ac7fe867d242d1dbe6088bf117ca0ef43b74f238a9e50e21d4c1c30752253a643cf230d1a319c6518a0511fa321a79dcd3b06951b6636c88d89e4731a46528c8911fa281a671c49f18b92ffe17f831919c608e4791476f97e230343b78bfe9e0b00649814c3d8cee4302401c80324b1138e2718fb89813151460448ad987a31a41dc8c4889c722b42718f04915b3ef47c5488f915a223c1e383b9189d296652c8a69077a296a456c8ad17ed3ce6324901a9e6f17bc32f4f358a363092655c4a71955312e2a58c4b1416322c47e8ca89e6305cc29c4c4b877a152c6254c198942251a2a4c54f0a923062797c1a7217a4d52793cbd918162dcc5658c0d208e273a6f0c1cf20b121b66f0886c9e43590c5688acf132a2af432496369e3b191c4734f0f8e4e15d21d9c3b305de436cadc43b387660ebc0df90db17cd210e80c88429c3b1b74b394de19bc2387417f8f209c33174c70c8ddf8606377a70ccf1f05fe3862782c4d91f0125664ac929a916322c4ac24e658326061c7ed8d7a9cbb18747d24a5d907629741b98bee9b1b2dc45d2836d148d)) (q (ReplayFast.packedGroup 6 0x15f420c840f013e21fe76a82b12bf60b022bec0210b8218d430b805107ea15f49a387b904aa0ab4abc476f99ae3b947198d431d811ba62058ebe8d93111c76a466b8d5208922bec23d0a430ac426cc1410ea1121666a8dc91d7a3b5c73a8ec71a163b4c018805f0a41114672c8ea11d9239e40118ede80733ec47da84d91f5d008601080390757093c00d42c182c2202494c88af088d05de00892ff0b1e4c0a01ec18d030242b201cc0390c2222449ef803c8203499c458403d8042006c113803929f2170c1408e490072184496a80210036090c0bb841f277a040415782a7012253e42e185a111221cc404981610c4a0d341bf8fb923d236e4048809302c23ee41138281057a38140a894db1bee36446ac94d5007a37e2080c02102ee00e430892d5083e006c12180931e8e12a432b84852a3d00e6010801b0072008465b880925aa024c0b0824902020e0a01cc021196e202496a809302c200e4080d5cf25d900e6010809302ee107c0b08cb7003620241bc8ffd02020a940cd924f09620634021808b04860b4c1578249044e1b2c140956f0d920eac0a08f5f09223c0c94c850b0b420b0477d946f007237146d742c19c7e341c43f85d1058215f43358e731b7a4a1c73843ab80864a0caf690030f262faa080c809196e008400d83791ffa022c121824901260584312834d07560ac416980150332030c8e9810102823abc27186e88757008404981610086006c0458177196e0924121880906f23ff47e78227083e0a04312834d054e185c6988451112218d4ab785a107623cbc9f0878d25063f8415e8e1907561dba799cf7d0942128c50b4cb780423e9c65b4eb59ebe12c265bc8090f4a0e0c40487a50042006c0488227050232dc9418e4989aa401271fceb528de373a228c08b01261144a738fe303aa3afa65bc0210036090c0498625069a32dc15382af05a6030c0cc91d31c92138c09480150dd31ba47504cb78042006c1218177083e024ca8f8451196e4c443c693e10a0132de23e8cb70336140265bd20d2bd511461588451016204a48e944519a620ac21d5c451196e4be4aef41778042024c010801b04860eac308889127be05dca168e3f1c0b02448e985dd84ce308a242ce051e6505de1d586111122008400d809104921774034828102ee1214a8f901920ca565a80cc3ab0042104c308889127be40ea1d5c3ab012600827d3c5c326a50eae1d58f7382c23eaa364c01b04921354941878d2bd63f3c27181291fc10eae010801b04920a04acb880925aa1b24ab7802100360de47b982811ffa0eaca7284d50036092411390191f4e52da1d5c02100360244121824902c201a4941878d2bd63f3c7c983ab1fc2400c3cc8d4a9fc3066c0cc96168d934b44010801b04920e0c7b98fe12076008400d8091243a1b24832c16101863412364c74d06fe008400d82491ee6351469784f11bda066c36482b0a077008400d8091048609241c1837f02c23ee4394833b22aa3ba473c8ed51b960c1c4584fe18042006c121809120920dfcafa92d507553dce20980209edf57b40cf4f399ebe40242454cb7996e3dba049c09300353c1e121801a887727f421d4efba5023ff4a5b4e458a0239242694db9a22233d460b4c879b6245bc61144e190765144270428f9962127c64a40219df6008406492ee804300842db953129f2184c83e8efb02c239147d583cf055e0aac01095310c2616dc94c94fd101207541408f99048a12dc643855d23da1404179828f09a5321e7cc822702c23eac1db95310c2616dc94c94fd101218941a68db9273244a425484110e52510426584e31a0e305c64382c09b7305847d595310c2616dc94c94fd29f218941a6819b06fe34bc24984111b7215b48f4833b188a499c6ce8f389c8b0084a9886130b6e53e483e80212a62184c30b92171df616dc94c94fd101205843128f99048a12dc963824b0562032c0618161069a391481c921d0aba392439484110a0248e42694e459d421ba485c8199222138feafa837e9b8b51bc1f793611b89345e68b84551e0d1afe35f8a030932321265bccb71c8a38fa77dcf7301920084a988efb0dce1814b15837a9df73dcc15782a7004254c430992170b6e53e494c80cb0186026c15682810c4a0d343a6837f070a4b1c122866d096e0cec04d8fe108423bec26a8d0504624066458954e9a0b062c6824efb9df60664a534fe18136124c20884b109223a847af8fe10282565a7f0cefb1fc2066485c4f8ba56e59027c3d0b9033644427b9c0210b6e19ea242c4850cad3926a74850890c316cc4304e459c9213747224f2fa3c60ac496b8f2f186730cc95b4f47896211eca8f4f2f81521242733ccdb066e499a703d5bd088e583c66d4b4f969e3dac6d583011e3d308e49482d094032804509854b14152dd63248b7490ff36bc6118e2c8ac721fc2b14b4f9c0e0c6c5a74e079b060c0c6c54207840e5642332d5891d41144e33b8512875741cc16b4021abfa3eac01040f19d823b941cb8cd68043008470380f085830eac75c40f181e20aac01082c104aa10ea160c021058210ea1d5c4671ddd0b06332822701e20abc1558021050218941a684250af24aa472582c102b20f3c0ea83ab2222499ca8f876f257e4c821d5c19b030242e47f681c31a0e02ac8d740f19e8e0eac07882ad04aa399a078ce670756) (q (ReplayFast.packedGroup 6 0x68c15085c30c6a184c90b9299055a202496a82810c4a1e643d59329009e4d5441b883b00463f6412095188047472401188451fde32da011c55d219a05140928cb71d163a047268e87004639b241bc80903460a842e186350c26485c96a82ad0f321eac027929910124d540ea88371fde06940b6814520721ca41a389f8906f20249aa89488f5747240ea85c30c4a069c01f80372452157400382f309a2433c1d98cb71a8e305a3ccc1a30542170c31a8613242e53e494c82ad101218943d5935513f6249441d88b1106e1e649a395c093f720240d182a10b8618d43099217055a1eac9aa804f02c228046028fd9186a286a492c9491fc6217c49289fb0dd23bfa4a4d347124b217ca67830f12491eae40492d50c4a069c01f8541000e0ecc4588cc30f56223c74048459d023a54747870f17fa30a44eb81cd094a3a2480d84a90c8e301a3ccce811d2a3a3c447870f0f31068e0d18e8c8f331e645fe47aba09e588c5b88c931395068e0d1862502c2241c41d8e6129d6280421d8451094a1cfc3d58837040a094c12886030836107494c95fb2aa11146228883a906f22c441d8c91153e154c63c879992b629a2153c5451535068e40492d5050254bc41d81a3141e0754af290d70f32211415e8949054e36fc74a8d671d0e20dc7264949807e2524ad6484583aa0a0468595ad108a0b748ed4a0faa5e0a0450741a3aa5e20ec40482810c4a05845ef94eb087628042528cc303aa435c68582a7019634ec65b8cbd129e0bcc0df8019034635ec2ae84a923b623ba65ed0d702c2032c69d9219242e05c41728f5f0e5a068c7328cbc9a17435cb104cc3a9d620ec21d8c91153e15042a981a716f602d41984cb790762f7ca75843b0686129439f82050f561142649c6492c753246458883b153e53ac21d81cf224258ec36887210c92343c5bd4a1b8962111c5818f251cc63be477f83891391283e4588845908a56b2500ce610ede2f7a4fdca9f094653aa4fccbdf10bd25f64b58a4314ca1eac4be49f3839e272a44ac8951ab60c3c1898dee80d3107c21480691f211246208849092df23547df8228912b356c4f98de6908b546420b8e888427022c10981551129179e8f2859f1eba17f410a84010bcd1dbe42290b72b4a477439687310c2e180c95643b38ede0eca17dc2fb1b0d23ee17882eb05dd2296212842909521022289c4f10a25217e7408e95060639b2422d0b7041a099c15082510692024469d47918bfa085412b476f8ede35e41868ea88edf0c3c18a8d6888a336341b98a4288774f345fc43b39d023a5418d8d66832b283c69388a482df1c848b540b3894a1264649409f82de02ca023c04708a2493c02384510e960ecc155802125aa027c0ca855d22aa062420b928d087516ce25488fa813f00843dc83b3054a0abc155809f057a550a228c021008e0ecc15582a508a216cc3dc85c1088e0b043aa840f081a417470345b38042011c1d982ab054a3b54228c7b90b8210642588417081653e496a8471180a12440df81bb01da27f4110837b06461dba1d9c04708a20ecc92744518042170431a861329f21ee41d98047013e05840d391db055a013428284510b6640d44b788c3026a56ec8f4840710fd1d667bf82d488a33dfc37443b3804217041d986351012185c2288759243a476a3acc2b126d2367c86745b3846215f2228c3b3013e217a1d9c0210a82011c04f85c1050210643dc94f90c6a4b5440486130c2e0ecc8ed82ad009a105c27685b30e9656ec1d795b908a116ce205849305020d3425886e90b6611c460281bf037607041758e99026e27f44479363209e336c42243b38042170402386350c2e184ca7c87b9013e058414082b104024da497d875906f212dc3a5856f09520ecc2284759807e1ba2075c63525aa202425b80eb000d139e6b88ee909ce3b8a2efc755281a177a332cf5f1eba1232225cedd0e1e3b5a023c385008e092c12282270042027c140840d082e1ee422582af1daa35c47608e331b9633d476492650f224d6a225c021008e105c3dc844a89c3138425284991921138650a849713f5011e023838482f356f476a40478042027c02384e106fe199415682ab049220240bc921d10bd05e61918d9f0eb101d68d68127036e06fc0bc833b00ea3d6a43fcfe50051217e67a857c8eb3102c25884710edd19961bf84e1008e027c01085c104aa1064207921d0cc919b66ae831d1b5d199616080890afa0cec661457d91623b52270c23d0486089c04f837f06460cdc66b8ee91ae2372c73c8485805e4bc2044c0890c69011e1c28021219e17041fa804704aa004404f8625069a0dfca7d8337041a0cfc3dc86351012184caaa874d29fa13449338c170a32138477442899ae2372c77487591dbd027e04f838506f61af414486e70cd90a260108485013e0e143dc93df003605047b684f5265201442e082810c6a4b5430b8fd30afa336cade82890b67058420589f9096115f650d940d10be3afa28bc57d1dd512169ac802085133b6466a8edd1c6237242e885b30511027e01080510b820fd426a809f081a145c20b859d049e4d1c33282af0f7220241e78141243a0bcc16084848ccb170420684172a62185c43f44518cca1142354c20f0d5121f643e8a00813f027c1578021268e1ee4abc457d99b237341cb8ec2813f00842e086350c2e) (ReplayFast.packedGroup 6 0x3d9443e85491fba21dc625849a827b223c09e887d0a923f742a188ac827b13ac447403f92c200fc09e41a3800e04c46d180eb135e164c0b0809f0ede0a840fb8eaf027b18144b0869b1fa613fc0df81c1214232ea098c0eb135e18142c9813104b60244129809f0422001c2df8161101253e475782191f42330c0d180ef2a7252249f08758826303ac4d7859302c2027c00382a103ee301430285bf10123abc6d881a3047e54e450d409f813e03ac2c98007026226bc3028253027a085410cc5bf10123abc6618520827b181412d808b1c3a094a098c0071d5e001c04f84fd055a16fc94c9578824f0e8c12c409f800e3abc2c980eb013e04c444a8161000e368c3dc85bf09f20fcc40492d50c6a4b442b88cc30a6e181412d82530116103c11282c12c563a7409e85f3024d04f64478ed71b923a246b783110a3504c61568007013e03ac0fb8ead034d027e0038eaf01d6089c1408e49000e4b442c980eb0c0a16fc31a861310124b54661929909aa18940b082ad03ee00dc0d38a01013e04c49a186bd2c56353ca6e811d0e6a08145078493043225ac7528e97027a35a210cc96b14f225f204fc6050432027c1d1808b1225086635e834681d7001c7578219000e16fc07584f909fe202496a94f919861d62075c01b135e058400385bf04321a6c78d92d50c6a03ac66186132c5630146dd874b24b5087e00f82eb04fd086610c8593000e006c30892ed266619d4360821f06a208a47408dbf1cda0bfc563905f04ba426a308c01b000e16fc0b0895309fe218c02492d10d364b542cf86110c2636ec832842492a708642c980070b7e202496a94f90c6a4b446618613056202d46dd8952935f4b440034863843243240034219800e3abc0038593054249e42df8201135e4b44821800d0432058482086110c2636ec22e84288433163c6d8821910c526be00385bf20860034100907b055a164c96a82210b7e4a64968803711a625fe1a895c0842317f4108825292b3476c86782b092a7006c46a895288bb202496a8cc302c203ac602845d0961254e00d896b145a2874511897714d628a244ac4170832096a277c253083a094204fc4ef013d03b60768403208d027e01b809f0e0921e63948cf68b273dcc00344eb925a3ec427585928e271cdc389478f868a2f7a382cfcf24e5199639b8a368b4f151463a451b8a36151460f4461878e2f32225cdf1159d0d5e4f98bf681e303c46e540238046282c2a68a128047154c2a28a0c800f008c00392510b4e18141ab82010b4e18141ab87050b6e17e44048cc32a62001c225804721a2184c2308351232d11862838037242e230caf7444b8c0a44321abc5a70e0a16dc2fc880919864a6400384610836103416080070c0a011c44a844b166e0d5a225c4d509ea13ec7448e9d1dba33546e48ed308961e3a230c2b10502008423084d5009205040b08665120e111caa747058b4e001c20b802124a210742db85f91012330c94c95310c0a18944a48d5b037e06ec0e08a6f235a234c38290d1221a067a382cd1d04523c822d3c0470ddd001e02380068afb15f46058555184915f62a7855318211186a9788b111dd001e003857d19561bbc2db87050ae211848ed81a688c30a042d3913d08c1169ea9785a68e0b105c20e84608b4f23bcaa28da48afb001c37785b70afa4d6494c8d4a8afb1bbc20b85f90b6e17a443c8cab2652001c40492991986493c90b8d5b1292359c9aa89070382138caf78f2688c30ecc888896b14bd00fe1649194800f058400392550e9632ac37788790d7a16dc4b480eb2a0200fc8aa8417083a44444b58461144a34d4ae0403f99561bbc2db880925aa330c88681990561001e96a880902c2157c984897f0b4e1bbc2db860522f217546618f51235a1c142be90cf21a200fc003848d12b226ba2bed52f0af91c160b0801b101217549848281082e254c6ad81bb007e29bc156822922221c124bfd3090abe4b5440481610b4e1bbc2db85d51ea225fc6b3959f0d91359e404894903823cf22d3c9690ddd04f62d3813c9ab71044aa64ac7958e2b541de8ac89ab313e47574c4b8a96150c6258c6e90ff13e496445f385ca21fa04fc03f013d07be2d481ef0be5353e67288d29957181437745438a8615446554c9199224cfa433cd9b10cd3476905952e982f1e7468e47e98fd240fa59ec727182d00261458008877f0efc59e4d438ac23da2660c55b1981349e39e90889a1f03246a74d0b837e49a225bd25d096d0b3630d82cc83cf079c6d64cc383ca46e265ec1d325111dc63a287708447078c111497f9ff625fa65bc1c129e5324e0e994c099230aa493a4c1583a6305263cc1cb225531861e39166985f0d948c74c178e5e54ca604cf2318c12a6e32186451039256626795f112b1286e808825890ef4dc443b91f48acb1594617493f98a6319449f8c62935f0ecc4d74a0f848230d42144a01a4d6485a4fdcfcf034927e69ee81c124250efe1e283bf0796310a178c143028200a2098c2f102620bba4d7d0f12bf10d1e6728346935b3d7c246494982c217544a94929894653c2336c66d1c7524965ef837f1d190b3616694568a9315246048c0a8047008c31d4845908a128425189ae908b26b42528b60906f392c12a47ab94622cbc4ad8b288f330834a1146c18b1e1b04a3f41a392523c6c16a4023808e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd412a81e309260d34212804d030a4b847ed94fb06fe55bc9ef863f22824e6c4a98029033a04bc28280f324ce225c2be92db0a6518fea7d89fd0b1a163c9b292eb2751031e255816d021a041401a825503c6031c060897700e6179420487590c7e04bc78894d292ef00d44bb803504aa37940799267292105b60b691188f5709546f282310bc71eac41d416d82da038c9ca416d806a09540b68de5011e4174688882c82db4fa40b685e301c625422f1c9af06f205b49df803504aa27cc0eb89fd0bc6584a4f9d26727d2124c1a689eb051a342c4a849eb9652251c59740dd96522c745988b2f01ba2caa4d7c16d006a09542578493044220ec91a87aa82db00d40b649778d96258614080f0905b1b2c078453397f250f4610416d856a4fa49df825503a64e5498b88831a1e037c4918f7512c216346be89fd067e14cc3994035806a4a4c0b642078c7e52f20b6c16d105a014c214416d82da00d402581e1020a043441680532026161c05f85091e1a18fc103482d819200d20b6c97702da47448c1816d28fa00d402580c900a6404c2c28f0d236a259a26dc02f29d905b64bb8035219e20b4064804b2026161c2c291831fd605b40b9817109a2136c7f9876e905b00d44bb80c9095e012c0c392e12026161c867810d020a07842af80bf0c7e34ec4168be72bae36747f98a2092ef25dc01a93a5231525de4bb8035274a142401a89772132161c2c293a50552012c0f0810d020a25441e880bf0c7e20b492b90552a3525de0ce803583c225dc01a8bfe8e1f1c3c68f8ef4932f3bb43868eee820f3b8c686846b1dcd01869a283ac806b00d4155863a806b25dc08a93bf047a4c5c030805309da102c14e80351a1901864bb8115020e265c9ca4035806a39647748d711dce38cc76f8ec10c1a02642d58060806b00b401a8cb4933316ac2d18ef292ff12aca344977a19e25fc4bb49978f2624ba4cad623184125fe010863a92fb475c8da4977a19e44d24b4cc0d0c5a30424b0cd0f22c9254e1cd82ec929f335c0998dcb1c66408c7734495990a125464e4949a8ae431c97a492381be4292488c5f92a4e41f2481c09b2bae332429f48c1882e433c911932d04a917ce2d785f2913f08f414f82d090c735a474f84df1d2d1df66b08e4709be39023bcd43504b51dde04d82831f7643e4172928a8edf3a8c74b844d1d351d969b290f90b2a2f9a2d8c5b11f2d1d660f180730051037632480dc874b160c44f40ad815a0e94931894e8e6b0e9417646c192064f9c488467b88ca3ea2335c5871c8914ce2b6874c815f14cc05746119a4634a2307c1bf2cb918262c385851caa2b622f9c5df1c3e16ac71045df8b5216942d18e228b7f183ca4a45b3924623045b045938e5e4cc209ec83f0279130641f84c1038e27aa2b8ceb71dea39f43be8d768a872c443168b148a6f268431689a48a433ae47288e7100123ada09bc1c1026e3d7a28dce271c7238ec0048e248a2b3a8c7778eed1cf6002472d44eb84da0aca260c83f027a2a0222cc4591d6d1176816877688ab4a0c2714383803e1304a2f4347a3d2145217fc6050851088611e8220858308348f14023a4ce008a110cde524cd08667218764842333b468a83091a010716a818a3a8347154c2d3413d839e490a099cee91cf20c1c6e541319d623c5c6e540eb95ae333a011c0231b8635ac3bc8e7080473c5c0118dd2813f238429c409196722d5c5ac8b2d06aa2cfa023c0070c75008e78b95f31a99001e00382ab004603ac023920f0262027c30287b90dde096c0488ead0ae2170415782c12c3504c600380eb0556008c44a804782c23eac02340eb800e0abc07585bf0cf503ae011809f004232aa04fd2d1000e0aac011809f01d604cc9078ed50b82058409882c12ba635449a39398826703ac04f8007055e0aac6a28d2f12d2546441d819b1aa104c64049299115d03b62e781ee813f4b4400380ed0556008c04f8895044e0a047c39004821f089c1409004813f027c01040ed800e0aac01180eb112a4b4400382ab070503ae0109567258e011a04bc51b1e69008e00d80eb000e03b4011810f054a025c3a5857102620aac11485b725320abca7c85b31a5e4d1c76a896b12c628a2098c5b72a6253e4b15860881db001c15780eb012e03b4011810f0b6e56f4a9894f90c260aac6dd93911f6a382c79f8313132903b601180970b6e03ac00382ab04522cdc94c85df088d025e01185b701d6001c1578417021e025c3a59531253258ac4bf4097821e008c20b85b701d6001c15782ab0c4a202494c8d5b129206fc0dd81c114de234c1148f21012e5702011c01b01da043c00383cf01d60aac46a82af054a18940b0880925aa1bbc75795c9243a109c2148da31ab20fcc79881330046353c1a88b0281db043c00380eb0556235415782a502c2202496a86ef0b7e3abcae4925108ba12c40768221026204f41a886bd196e0d2209ecd031d0e11547474023934a265c4bb89951332008c37c8c2e82630edc2a0819b12d6288c4bb8a2922ee289a087d64f01d700842e094f90c6a184c1c291c1008d027e80e8046807f01240a2400781d6164c00385bf0d0618940b0809f0ede26bc302813107da1ee46d181a3112a084412d8253214250243aa808b0122043c3358ead05d615c401f92ed23b619d415882c9034e04e400181c5027a) (ReplayFast.packedGroup 6 0x15403880dd01d7180436f86e7082e5554010863881bb00d403881970c7600d4992805506f20a949df93e904aa05b4176407180aa181406e8071085103760388115006a015403880c90b224f0c1104071806a015407580710432113404d81a50306074c9f4833f271a366c212804f202617843b580dc834b01c40e982190349113610c807100aa00d43f2956f2a22113427d910b260e1e342559564889b074c0d2d3bf0349086610c80350302074c038954101d601541bc956f089a013c80993e90b0618246cd812b1f2625fa226c0550432074c038833faa823c2210cc03503a601c4aa080eb00aa0144ab7821907ea471c0a285852752515c9064219aade252c028948a8107020c3b3930080e303ac0e98035009204140bf80bf032e000c970809b005201c47ed82550b221092075c1d300aa0de401a80c9295a52d444193bf27d2037c07280eb04322304a57833f056e05ec15d879d009e232494189030abd0cfe06493bf006a074ca5693e901d6220c02a8379118252d407280df0336109482e804f04f34a0c97b4219aa22015206ec58312fd02462998a6303922fda02ac0550122045420b80dd00424144a8f40dd8122015408a84172269024602a8115012218ec06e42159a2e119c2268d1881bb024401a80dd0f1a4b0410a823d009e164480981e70b0612141bf421584f212bc02a803501ba074c3c68091277e4fa412a8295034a4e3410c85cb06fe379419f82151b4e1d345a084ac8433015414a82270816086213cc6c10b9609540f1803503a6060402a93e9095e5504048837f1bca0cfc10a83d10e9a09e48fd46c1806a03740e9818100aa4fa49c6819b0f1a1f9447095788c23187c13d44ad901a184206ec055006a4efc9f484ad03c20372256c05527d24efc01a825503c603766cd80dd2729024602a8035277e0244010934726b205ec9f493bf006a0aac12a81e301d5024602a803501220aec7eb82b7009e12b486791c71a62547a256d4ad17fd1216700897e812301549f493bf006a12143c692c103a652d444183cf271a0dfc257874d012208f4867885525b9024612a82b5124623740484485806a01549df93e9295a03aa1cecd1508d23ae2075cd9b296a037606f82f081231ccc19f949c80ab0a1c07580dd28fa474412280350b3a015404d80490192219c0e980bf03324f0c0f3954905e24e3487c8f1902562384141860307ea0d2c27180908697236c1a540eb81d60a1e064863a81d7037402a809b006a0124064817f03a602fc0cc947d27860464433938d1f76079c178812b12923c6404f80eb0b22462a075c283168221ac5988b5516ba55f45b440dd80aa026c01a8049020a04340bf81c3017e4fd202ac197006b00d43028055006a0914125822701e603ac08a8287073a414420884171d423e3c8888f5701b90e7601a828701d6015412580c78562031c0104287806a03ac08a849300aa092c14a82bb050e06542f14287a5de03ae02a80350c060e7414380c901d6026c8289367159a3b5467a85be850f0a1c1ce8055006a0914125822701d612b424286c105061d642df941125020f1422d8ea68eb303948f187588d8316cc0e99400895b1034972821881d700d41258227082e03aa242cdc91db63a7414888ee850f0a1c01a439d806a0a1c31d803500aa075c257917100e6180c06295e5182a157483583f512cd0a1e122824b01e60a04118cee91b96335c4308e3281d744446e58d711dd20c740984055850e00d41258231022a105c02a860527d2091431d837f12a20f4497e80eb12964c62143c03504620454255824b082e008482582b4846300d4302837f0462091412583d1033a05c40e980c5017e5004256839d28fa45c482d92fd129600a4143893322d2499c04b8484873b0dfc1db834d09260414970839d1a76499c36044ad83a606741e884af28fa55648b892fd0e52252c143834a880f02fc69d8174850f0f441729548846300d411882810496565a118c035055e0a0420680350496089c10cc0f31d82372c66b805f28e24092075c0f3129d03760758e43043252c2039c1d701ca12b408c403580e60454039803504aa4f0c06e92a9084d037606e807303a604649e1947d23a200d412a80c90c76031419b87770462101c4a483ad164d037603993c3006a0374110d05d084d03760ce803504aa01cc0e991d1278651f406483b7271a081431d837f07a2379419f95d90e9a09e411093ab012e0a1c06e4759814a4732242c5bf1f61101e19182271cde33346b48ea9090a3702103c407040d1cd62e080208e3f1c7c7ac427984f223a4399463f8c6231fa044c4ed07e901ce039863b011201cc01a80212ace185c7d645338396074452d408980e618ec2578073006a0abc01082a504aa4efc9f485c102da0bb41bc833f01110bb66cd8e1c82db3d0c9fd9140818f185cab340ad867202b40e14073895e05b401a834d0a66031c31f83792ade4f7c086810504aa078c24984ab00e609540f180f3084a013439a820f22823f3c1769183076208c42a0899525b6225a39ac7350eca05c49534735840a0a0c90b92bb168208c406e463f818e14cc0b6803504aa124c1bf87ab1e860cfc14194751e161d3439942ed8e6a0bb41a38fdb1a3514ce0b6810d020a00d412a81e3095614cc039c0730bca24642044533818e0edc0b6810d020a)) (q (ReplayFast.packedGroup 6 0x251c2d34057849208f42ce81f9044e0a7c15682a900920c8c1bc81990316030c8b682f11a0a3bdc7af805700ea076c2e8820b0976407c66c8cd108ca0cec1a540759a76135471a844100ea05f428d44418b2a130c22084531c5d12ee154829f0186012468283230b4613542ce81db0ba247f43cd901f0fb621241a580750cce19fc5a6833b103e1834729434b89aa0a7c1568049033205fc0618d3b1e760d2c394873111c24c7c27a852086770f7c1fb829f0092168c2ce82a900ea199c40f860d1cb101d619c833b26aa01d42c99216801312ec38580c30b0e002414f82a902c2012405a84d726ae217c2d08b6f17d227245358bec8b431684a4c485f97fa2dc45fc89cb0edf296c0e38b788b430ef4534837306b220ec5f08d3b2bdd135e2c3829f05521dba25dc2a9043a07e42c38049250a1c2c80e80c3031605fc0cc82ad02c2135c26c916d1cd6096448985fd212a4b1c29d88cd088212ea26bc049250a40740cc82ad238e168464882f7115a39ec73884d71ced1dbe00a876f19211c2e2c3901d03320ab41548ea71d46119474b458780120ab415480b50b0e3a047538ea90e1639bc17e81991d46347c4eb8c2917fa2dec252874722e91c2e10e81f9053e0aa40b080492bc61c2c094821d0092217a2c3c0490b0e471c2c3876f82520874024876f10bf47ac17980c311991dbe10e81f9053e0aa40b080490e1705fc061867d09b246b4a5d4587853e0aa400a82a9055a0a7c2c384d5061e22fa2c3c2a9061e161c383cbe517e20ef46084587843a07e40cc80cb21710026154829f0e0e002414f8049043a07e42c38fd88013087414f90b7180a07e415682a90092090411f91c7007e4a0c061819902fe032c09288e10ede1c2c5ef86a300123a52385cc05084a3c44871453b82c23fec0cc853a8e0f062c0cc804909b245b461145a18186062c0bf819900924a0cb3580cb1419161e0249285053e3014156819902fe030c80e88e1191e087414f90b717be161c61a824d28120b4a2c3c21d053e42dc5ef8913043a0a7c85b8bdf203a01249428c0523861d447c98a1a801339347498e6d1d063a2c26e8008843b441c14f82ad0552572c2c3821d1ffa06641d6837b06a21c2c42f949917d9087610082ad043a1c1c73085a1009206640bf818b01861364b359283141916863838e61043a0c8cae585a10402443400d9107053e0ab415480b528463fdc5078ccb1d2a3a4c7488e291d061c348fe80330f361f6c9618b088e0f087488691070ddd087610e8201221a006c0b0804901863414212421d870a1af4ae585870b0a160c1009107053e0ab4154828102c201248e3803f2506030c9608fb9033205fc0c58015024a22a4602809f0e0e43943a584e310ee12c410e430f90be0bdc1878f1e941f33347408ea51d5208ec3688b1715da268c7ef874722ea510c5608c0515ed28366478bdb08fa2382505c6e506fd1c2e6db8f2d1e521c2c79540f5846603d48fe42cb84ce0b2c398942b03ee3f0a272c347099d00960718024878738e467e84691c590efe6b884e51dc50eee1df83c317fa2cd41dd8bec87872d041e183c917c528067388d6b06123ae2175c3cf05d527ce0269414935f13e4b0649958a8a153458a49778a8207d458640a981520b34308907c875b05c433e83ac92a702d407d4951806a096a4a7c093129700d41c2494992d6036a3d0c093006919e604987a0875319e41d449438e520cec4ff4933885a44e483091249247028c05283390cf9243e05a825d0571236e2a48ee29017007c007827112850d2667288db069113a6274880a8f1716a411c878b0ead240e2d4823900be0212477c24b21f91f16124801a8f47092401a43cd8f461f141e646a5847a0e120d4d1b10d4a06a4339945e91d3450c49848dd8f1a435a464c42508f210a2460cbe324122fd2228c4511b1a0d9c1b28a52916f03246bd4867952a219c7a0956c90cf20ec1b98bf090c3026c5ff4855812652d2248c4910919213607e893509810e0e1c18f54907f20fc1ed47f79fc652d2065c0cb07e91eae0b0801100324bcc89f44bb97be323a011d545004510c61bf8ef70709055e129801a8243026c0ab8fee81b3048401785cf208a1fdc54d881d108212ec21880d908e91e063c09592842b33cc11682f904291e8601a8d2b07091ddea3192e08ecf349474641df8dde077a1d4c3a917cd1d962c385831e0a4bfa247c25b03fd097e12f848e8eb31dd462a46d9a71238020add5bb02b51b063b687ef227118fe21691388c7317a43774609836648022f0c36f07b5172e0e486ad06e621322c8c01b19ad14ce655828689e31af447544ad8e7218b4ad3448f89520ffc9268b33091d12163238497121d11361b986d887cf1ab437b84b5256a491a19fd01b0fa21dcc3fa93fd01f90bb6a428bfa84bf12a41ff872b04bd0a9665581fe850f006c0ff4261a2fe006c08a402580360462009c013004a0512110c4f125050866a3b83450cea167a0d2c60d04c105b6a8983e6826f050c0d0804d0a0503ae2ab84bd20f215d43969448810b00c404240dd837e04da063c199225101c6319863e80ab22dc3d04035806a04541438070806b01c402a803501d6037404d816d018e4c8c1508bff12b20082063c055006a01c407580dd013605b4063863a82db0414086929302fe000c558825481bb) (q (ReplayFast.packedGroup 6 0x2ee411386628ec721dc01a46639496081c1b98bb70e8e07241ed87cd0f9e211c41a94670ed2191c24b866281b303641038a4b16e617b61b28e8c81b3081c5258b7306ca024c47688f1176e089c079814f048a00d437291b10b72481c5dc837f28da3804a3e8bb1092612bc06c8bb486bf59ac021804902210d76606935d1945081e0a78b9b040e0d7442a8b4286bb0a046338c6517e21a8c634868d0c5e504a103c2072a22318a103c1d310aa2d0c071809306be0d74aa080c5017e164c107820686bf319431884a114fa072c2b08c5f029631e449f872309560d7a1aecc651686038c31884a1012629f40e5856103a60d740ff8c5306f6191c0ac9123038605cc604435f86be4842288c62f224503660e5814b0d5a1cfca1d851121fe204c407805f108e1fbc0a586ad03961444569873f245a469c43990ff0cd217b401780d90ec5210604993f68ed31da412f8af120fe2ea23b4cafb20fe2ec229ac84100be1da20a9c6bb0caa40bc1ff879702a614d4af04967866e0e7a4abc4a7229525268ff84bd2a8d250e0eb874c923307945554911a1b619da47cc1c92a7d0cfe0e6864701ae0cfc498430386020c0c6d545b58b6a006a42ac0e310a91aa6007801f0d51177600785dc85230f3c1328291056522fe1b994d09153024ca154291847a07e40fb82908d2f001c15946018de2180434b489f83aa157486b916d2056069a2eec01f0bb91aa6354904891231aec8ff42e580220b9469f40cb819620ea443c2b7256e24ba43ec227003654b237fc1e5005209ac809400383164adc61982c900061d42308c23d0eca410a211c5b9112253e43098dbb25a1087e04d859f04fe1bfc10f430f84823efa182c09300e50a461328c8684ef0db4a0541bf84da09aca5d41bb98d218b46324103940e18b450140f58ba203d2072c1032692039401a911a81cb4d2415481e100963eec07181bb037e50cc9d2909904ee160c0728d7c8407080c064829104ed080e064933881970c3c06540e58206041421180e52832438a054c2810152080c148c103020a424c02982410851080e14080a90096080c13bc103212642442de87a304b107ce1408e3c81530a44140812312ae038c08180e501be184418281f304a202a401a8595220907ce6e580e301ca040c140812312ae037c3088291060a089c070810501e6342c122887d1d56221c13b8cd51db63af47448e750b5e017c17c81f284ef0a44140812312ae038c072810301be1844182824510fa06fc13b8f19020a06ec0cb819d0ae6252243ec0e30502048c4ab80df1a1644dc13b80e1020a363c0268966860b16142c68607122207fa148c2810246038c89b8105052221f46e44291860a038c0818281024644dc082829119ba33542248cd2860b16bc2d48ef08523041409188a90522227c76d429181c60a0406f827702060414079829111f23a741cd88bf1cea38c4a948305032e35ba47cc03101e6196c6ec80e3050244dc45f84491c5d22fe4ab858d01c606ec0df860f12a2199c96348a981be038c08180e10502048c45f89570b1a09dc072810503763bc41488ea5073622a402f805d1d8a38dc204860f11f24b1c4a848bf844e4c3c66d48a981e607cc0cb8e14913f048c773828101c644dc148845f08923b2c0ce8e9a90fb37442248dc690ef5324214485fa00e2054aca48499a660592421c5c91fa9207e2eb86f08fb71b4411d93008f3f0d1c7a9452f819214bc98b479b9ebe122a3b8d5cb056d08262e882088ad3350c2b4409581260252041c05f01051d7e6b4828b1ac51c3e12e931c858f1924163470b847e006a359d49f09da0fd40078011274519fe7c98f8c8cfb4894913460f804a440a2f0c05125b116060e485e08a37154428d45278e62250a21bc379003503a60748436836f06dc30744c1898204f62b0813c87c74df44079063211e15149c38815106a1d1473f875f215e405431486490942198c2d190bf03b617443cf901f01aa43648fe881710461acc22b88050a4e0f8c2c0417da6ea05f2333c9fd04b5078e0f18cbc8cbb073c3b84635844e25ba30cc6192779188e0208f388c2f0124682401380263ee22d3d05d04b5168604d8adc8b27074c48c458f813627ea2c3c1e51559159e31d84af000d14ee42190ec85630aec15082b08a5f299c9df45218ab20f3c8b0451b8396159a24ac4950942197228ac03506f50a86b1686170c760a8431a95310e6a024c4a886c289af1cd431a44bb81c63e8224dc69d0bfe1bba221c1cf231a2132220c877093615442a5887d1916127c65443ada1425024311434ba0a610d20f8d21d2b8e43ac1fa40858472017c018808503e240941cb878b038e1e2439f92cf204d0cee113801a85fb0104a0a42a794f22962142c1bf0376068210ecabb01f3355438789968013002402480cd014e4a4c02988a0819739bc75482fd1d01015e2a982a6801308740fc80090b3a092402b80f9007e4b040bf818b01960494001852f2c29082e7078ee281f3015c10e8009047a07e414f889f180a3fa425b8db124da06fc0dd86730b1e14ec22181990d46561c06584b1088e52aa02bc2ad00ae3b9a03ac7d7050a1f6202bc0090b3a3b9407c821d001209242ce829f055a0aa40b08057069a05841bf84d5009206640618d050cfa0eb4928888f084a109c27f84f509261454ab787112006) (ReplayFast.packedGroup 6 0x220c0e986ef1956105c53788d30312066c99482b083130d44064828122320aacad640c1a5a2011c96a95fd0192074c255809300e604449df80e101be3ef406082f10336157c15885c3009e088429f40c1808e032404980890502446415580c1112a565a060cf9903bd022602384ab012618ec010808910fe252a044c4d70c26024c44194a9004203248e0803504020ac496a809311060a040e980f30312555c1184073808e01cc049912f095e075c394872b084e10a4aec85c10f72559c3c1858d0b3218ec049811522e2013406084090112517a039c073225e011a039c5b70e9618ec02388090ace250c7cc8a330976024c039811528fa45c445b4a33808e159caec496392c62a2c24c898e944b48447c54a2194ca18b45344a1d945a18b45144a0f86be3b9a506c36d18b527f61a78a3293f7378c516837315dd26ee0a594468b1f074c8b6809b2a92069c0a1858e886b414c4dd85ff0bf210d24ddc429084e0fc4a90462ba83e4282313c62b0c4e449a4cbd3850796422c919487f901221fa4b7c2a1228125b665c8ce719d12196432887c92833b2422b8ee6927f2d848a58b468c3324bc30c8fc892134ecc43b40658aa62c2a031c06500c523c683488e091db10942e280bc8cef140433b8e44915b0efc75848a99e760dea444c4b7297521de3998ffb2cb505d63ce82b32829018e03181748c130c44a0e42fd85fa30cc0f14375894e1d0404083750c124882035cde500d502b6056965c90ab1814948484186f209423f1c0d508851da60ff834d2a564b9455b476384a6096c033949c8eaf0a340cb82828e0f5354a408dc288b319ec76d84591dd919ee7bd845b20e1198e6b58d6d089e35da2f7ccc51ae101d62e88074815702ac7ed8254815750dca7d81c301562502111c2c9044516c693383371aa1080e1018008889b113448440eb81d61ca43938948834315640b981d5034116be2ac81d51e1e400a2c9c2930ead15261308006857f1d2c15f44cb8956001a226c67b1eee3e221afd2db166218cc61442fb98620bec5818e93199636fc87785af081a409402f8e8485f7105c87742d9a55e132a168c8ad0e0d081e0e6957a83c74ae415a41679a8e384417c896d1b0504662aa8fcc81b31574351409f9496027c5cd836516e5027e5cd8119011a26ec52581c701b20f4c3e5882f013e1d2ca828bbb176642cc5db4119976a02344dd80d912ae2eda089c021057502f67ea8424813f2ee45db8b9b011a26ec5dd81cd0c5a51345b9408d813e081c5db811314960dbc0468b7f017a544460c8bb4817b081c04f811314960dbc5db88d90f9a211c5dc85ef10f5023604f80bd1772023404f8119281a081c0898a4b06de2edc46c87cd108e1d1c2f7946723d22ec208cc207011a027c0898a4b06de2edc46c87cd108e1d1c05e8bb9070a17bca339423176102f6103809f0226292c1b78bb711b21f4440b8747039254445da856b013e54445da84a1176d027e04f80e3011a02f2089c09f011a2afc07180bd803652d204fc08d040e027c05e811302320f14565411995fa28940e48aff0e8e45143e88817094215aa089c08d017a210455f40bd813e081c046811302320b440b38bb519420f2405e8a9106de23643e587a7194218bc1e480e3012612ac90886550802100cae880b5017e078c14c825d05b1059e089809f040e12840b383c92295059ea8e8a968233024c25781d7022a18ec054c0a90231044e04f8207176e0bec65283c9152607240b387cb0f4e12bc071809303ae044c05a96012abe303217dcc9d040e2a4c1b78ca50aa61492168c1d103922a420b3cd271949027e103808d16422acc04f81d7095e009204fcb550e8e28e42c087d1102e2d4c5aa84a123390236103814f011a198c04f82d10126059c17d835f048a083c071844d215114d61419658889b164c9ca435f847a089c8a082a1285247043b192611d4e5804b2c42fb8126038c2e28fd527290b460b3809305a256d412a42d181c64cfc9ca41679d1a024c16881672a810b461a680c5041a4cfc2264167869a28bc062409f829e081c0468663013d031629a8a6d069e297a05ecdf51905027e3b180e303a602f4049907f28024e5401a93c3017e03146ab8493041a083c2c995491f9e0df4a71812f02ce027c1688e8f1d661522168ccab10cd059e0e9954929c603147e7859306fa15040ce82fb1816297c29a943c817b0b44107820d040a074c07192190ec6089c079835f01264e549e185930c76342425590e302ce222420b86050b6202f20b3c4ab006a096c8678a1a817b02f40b342d181c60b440499395006a5192168c0e305a209c4789872f02e2074c1d894e30fc64e5401a942b018a4e7c80947638ec60f141e48c108ec72d641e38b2c8cc72154046453586ca0d645ec444d81c63c4c45482d082cf297c41d889317b10236046820701b32dcc1e38bba811b081c52581c9176e45143e88817011a2ed48a78bba811b54442268a4b040e2ee41b98bb70e8e072411380f30cc62ed4046849707b61da43e6814b0efe1ffc0b2816724b200bc29a408d8cc62ed42578a4b040e2ee41b980d9176e1d1c0e48227011a2c8431883db20361f3432086470ffe2ea43b495092b9902362578e89012612bc04687628cc7292c1038bb906e630645db444d9496081c5dc8bb70cc62ed4250844c8cc7)))) (q (q (ReplayFast.packedGroup 6 0x30c0648d3b03863d7c2234025831601240908039004a1b7c02488ef0316080c8e381970136028c0bc92c106f6004c6c082230c1e005402387a30b6105e636f91c70bb622a2012c203007201248e381970136062c01286b90242028c0bc85e5115105e600d842682430704b3540258072080cafd8197033205fc0c58049004a1aec090817925063c420bcd3ff10fa05e2090c09b02421daa012c17f032e01248e3841f0332062c10182d70192122c31d80250036555c87c8cdb0506087216bc41f031605fc101801b00721b2c02491c7032e002416b95571c32372c7198cd70f2a3b9216bc41f00724f7c0c5817f0406006c16b9073084d0b5e0e193ff05ad107e0c58203003600e402493330dca1b74941966b25820dec48a80131b020b2443a88ec840700e40cc818b00924a0cb3581451f26080c99986e5203a107ca4484872a35080e3c681970136080c2da8034840701240cb818b2cd6080c8e395fb1daa110470c8da488833b5401c80492506065c0c5966b0406471cafd819902fe138c34b86052ade400c22080ef0b4e109a34bc24f081e3a84ab783b120060eec2208a250d2d00e602492830092471cafd81970332062cb35838504061e943518e1910761c7445880388f4b1e340cb809b0b6a1a8c01a4441888221b48784303860632623d1c2b3032e0ad23ccc4b10d911e0e5fc83bd17d11e069f18e8c80c3587403047799bbe3bf219fc497067d000e00190ba8ec316943ed47438d72207a090c1b9024108b63a3822c85cb007c1724735839222fa2c0c7470b010e5627b8394851b07a414640239f1e008a38ecda51e9d197673388d483e301340f846518316248a0adc15b0e6512de9f58e088243070409042e383ca0b8a182c65d096e268c5768651162628ac0e48b17163618b418288fd0d022bdc58087178952487225bcaed0ca22c4c51581c916360c1458b84af243a2c0425b86808d3318b433c46818c5a155433cd19b2a790c163288b13162e129424b89a3060a2bda328c65116362bb451587e9107919b62a994c68cbb2bb425b8b1a8ca3128458b464d8e76535a21ac093095610d2054c0a90229184e69b84b08be35164553836714d1179e18888aa8a9307340e38a828847108c1c844cbaa564012044c049099602240289134811302242a444cb80a201240078d4507222fac26593108bbb1a6c48c44239f92108c49745d7ab1e27444ba8dd28bab0b5c19e81c28b870d945a545c188f621da2dbd307109d16c61dd8ea08b334f7c3268651208116363b092032819159e35e8fc28aaf052c4ae44d192221342273d101025d135e26a94c909cd12ee2d69017104e18c42f844b7878e20ea1fad21d07e9122e849933f0f4511d62d8866c88471e743108c3c87a705048e9439b915e122c339867501b90e5633995b287271a044d64381a6aa202c0f3430f96ea54f2158c65d2b290abe15e88a6855716f418742798736241a073ca9318ca039c1a68c3906e60dbc65184f115fd039e25480e7076e305c1c040e7895232142578a0301ae1e74215849305561f443fa84750e3a19048de919322e6027c5aa80b5000e41a454988f515fe039c35482b50342156486781f704f10aae2578a03039a0f4a150d06903aa5794835819e82d705c41dd40eb8aae03aa0a7c20d057a053c0b580e30f661cc49ee93931926024c9f4416b8f3208344e9816b16620aac157416b82d60a82155cbf90f320a0415582b1107623ac6108393181a37a4614439391d6308430293dd025a2fe415e814f09361bbc9ec8c290d364d0c4fc871704e6179c60142b194ca304c5fc878108763084039835f1e950aae5328c1317f21ca435e82aa855f29946098bf9068a009c39482ab90761e040ef903918410a865fc8a650392083415e814f216e12dc614825d04ca2fa41de90870f921f041ca82db23e62ad4702939e82d7274c1608c0301ae2fe40e690b704ca2fa43cc8c1304ba08342ee8c29077a10ec150883b02d61af40138c1b223a230c39795db26090a86532843b029620ec0da80270f860e4a118c9cb17f22dc48378bf6834f36540d3422d8e861cf465842218062020a10ac33712c907b605194fb2355077e6068bf914ca52e46094065932a01945874189aa661cca06fcf33020618b4b25409d9aa62c542aa8afc80b3016404e81ec818318ec00380930112030415682ab0fed03060ef8189000e57f440480930996022410a82af01824fa40e988831b360f3c98b939526aa037c7de95ef05e21de41a89359045908560448007012603243fb41df800e077c150809301123eb415687f683bf20243d2800701260abc06082ab00e61d340c495fd1012022424981df044216dc20b95310baa4a64309853d012e0f3c98b8af50429088615583b711aa2544730951916362c4c34c8aec83bf0aac0c48007012602240ef89511cc23d220efc2af011216dc20b96668313008403981890e9a4b4420b8679000d062600380212bfa024c0448189055e03049f48d9b272a4c5c06f82f126b10626010800701261cd4a7c84d70c2647044b7840b25aa022428a81891b0200341fa80c910c1062600382a1012652cc2c7895881c3175c833842481830abc9df40898c76011c0e980930192202496a80c102224fa40708089135e4ba42118f1112fd0226023809301924fa49df80c10112) (ReplayFast.packedGroup 6 0xf4c51443ab87562baa02ac0551dcd0eae20483ab0609102658c8a2906e62b441e3921b0f9a1f2c423882f00ca516a1d5c3ab282e28a21e9d04d15a10e0e35d83828757544458880650a490b160e4880325cd085e831890f058900360068017042e3f0a1c9c5850b2a185445742d78c8e1d148f842cba23a1aac85b4277859642da130d3cb09422a7a121c4a529d5088e0f68046840742dc133888883db18ec06080c904c1062e324953c82ef1844006817682cb2d1c9e28a3d03da2d9c0b28b5b02962da439e818b16c249445aa94451091062e2a9818a83db05945ad8a3d029607b45b08b690e6e2d1c0e494b90b960dcc973884916aa1a0c3e681390aba1ffca3d850483db2da43a08a3d02ca2d6c3ee8813108e09dc5984165947a088c0b28845048505965a380f3044607b45b38b612b26256c3e6877f0f76211c0b28b3b0d8e056481785b282cb0dcc0a4887b0b2e23e491f84db02c907b60f6822316c2181455c8b4706de080a0f6c2d7044607b476a42d78926090e1118b69168e4f3c49f422396d2088c2ae80eb16ba15347714223968e2da45aa93cf16d21cf40e483d90f9a1f2c423882f0446090c5b3874b2a0a2d749d781f484870dcc38f86ec844715545b4421d8a9a07d2101c18b0aa62da20f6c8450926024c21383ff0b65062e59893c721bd02feb008b552c0218b45ac40ab89ce1342032c54100ca02fc04e818b0aaa26940ea8b192b0e2bbc1828b0913f6097c055418b817e0274032854115ce2674927958b15fe0cfc57884a9273102fe03280bf0aa60504574873d133e073445e88b92b7a150c5888acf089655fca9e87cf0e42190c322883518c236a432f817b8d121a44893414182824944a254179839a12946308721203505069288e60817f01944d280bf24a20c1457789fb16320cfc38b8af8817f01944d28b1509462bbc0a08a2d017e2bba0a0c1cf0e92452205fc36515a902ae19f8af880cb15040a0806502e602ac58a8b19094202fca4940ab8282019404e85410aa62c4439c8a270a8622ec0b98ae9017e07240558435230e2bcc323953c81570c1439a87cd0f961ffc41780ab24ae2b8c38a8869159d05062a084af273102fe1db817b15bd02ae25984bd248e2c12043c373067d01a611388648093024c9774039848a180ca364021831605fc012803900d200240108243048a012404394fb041a028c2548fec810f0664024924f06fd012601c8021048a062c0bf8fdb048601a40048025032e026c024808705e259ac055837f233e169c1128583017902ae0c5817f00423f6c0cb809b010e0124178928303ce00e4122824300d20024012819906f202ac3518e191e62236a043c039004209140c5817f1fb6090c0348009004a028c0f694fb014a12c460283ff294a184a010c087018601a401281970136062c0248021017e185c327966a817f008404380c300d2002401c8025032e026c0bf818b017e12c48f18605028216641e98d990ccd05060cc80bf0072008403480250c0a12c48f1818b009259ac241847d1b32546c012803900d218140bf818b0012106433340bf80d2002401c8025009205040bc8c01017d05e60a0802100d200240128493032e06640bf804906fe471c1a6801325061a8c70c872d09c60ec416892528283008404380c300d200e40128197013606640c5804922da0bc41e9837f1d6a3bda085cc410f0500860348009007200940108417017f106412a4021804a12a40cc80870042062c2ba872700d200240cb804902ea53f40cc818b0aea1ca49278087018601a40048039032e026c024837f00263cec30b83d3068e095483b858b0a01021e0438025083218ec0248069282a06642264087804a01240349415001200e40cc82550c76105c2264069807200940cb809b02fe062c02480c9017e122c970810b006a049469d80291fb6282c12a4039804a065c04d817f009200e43bb8385004a062c0bf801b00d206649278087096200e40cb809b0092109480e956f0282518c0e14141809203340bf801b018200240cb809b1ebe03bc0a081290f4602f41d888fe810f00e40128197013605fc0c580490c2e01b48e3803f2cd64a0c09284811f261024670924b06f501a61c280250072065c0cc86e70dbe105c04d80470bfe17e4484844c80730e140c580a300721f7c06180bf0012029405380170036065c04d81990092493c372875b0bfe17e48e7875701f208745af8b650a8a3e0a01cc0c3017e00240c580a3014a029c050801b004a065c04d8199070a493c258878d09aa011c2cc86511a6e1ba400a840127fe0eec66d87572cb1009676a80250446009401c80870316006c0cb819922da57ec04d8049084e080c03440878072065c0c58199004a45b4afd809b02fe021c00482d702f239aa16bc049031605fc0cc81972bf6009401c808722da026c21384290407185c2f084f507e219440538393088d021e2c7808700da109a01cc025032e06640c5820300720eac76a804911de065c0c58199004a45b4afd809b02f20bc430b84471ebe1814218417981860294422863b0ead00e676a804911de065c0c58199004a45b4afd809b02fe0dec01c822302f2185c05288450eb61d5a111c1970332062c101d1710b1d05e6024818b02fe065c04d8199004a45b41bd81211daa57ec22341218f363d7c0538f9e8073)) (q (ReplayFast.packedGroup 6 0x5584656441f869a07b4049894b0d060e141bf8221082a4b1c01784af09262fdc63b84ab18ae191c4cb854103e91056249883d083e10d45fc841514b510d6249883d083e154c1e5945c883f154c249883b150a31f41e581cb132e1c8433642218926107c110883b287e320220fc4af092632bc63d8c25078a24e48b58bcd083b19043d94221892610744ad822118fd1076543943f14d1088624981cb12b6088220dc4af0926059420489eb1bb6106c5b1883d1691106e0b78b45082a28d20b7cc61078e05ba20ac55310ae1c8c6bf440982ca12bc249862d1bb500ce01983ee880f00e401a43e5aa26197a1cbc6310aed08ee3168c80844312ac62e80710be9023600383e5011907ae24981d10316154c52a41e19c3633e42348dfa8387266c2fa8b9881e72bbc5118ae915ca2abc03281cb0c8e1442041cabb00ca413c513840715e500be0178dcb082e3b940498cd7081603cca478093082e07b420581c301060784365894f1d1a1b441b68f9d244a240a0f0c6cb12961e02041c02f0386102c0f68417012603cc0f08fc719d63e6c70b88970bbe0e5c01881eb010507860e1841703da102c017809301e617cca958cd71dca3b041108dca805f070c0f090cf081607b420b809301e63a3426a8ee71dd23b9466b8ec12a3216ac11d8761010620ac01788251ae213ec27a8ee31dbe19a434a41e18f4208020e1c5c5081607b420b809301e6070c7ea90cf246a56020e1c0f30126105c0f6840b1dce407425584f903861e747728cd71d82168c02f840903c2080429780528813335ca958123204a372a0e1c4f91dc6114c764415b9c3633ec2338dfe815f1e14057843d222a1e4c0e18017003e056a203c1c909090fae3168ee6879b17947c990731b010d8612d8304834b02640d241e78112079a1aec4991855090e76a8093083617249a98e8d06ba1bbc12193ca86bb433c1ae936b0b924d4c0f081e50b924d4c746435d8b92487427c84ff03c21a6c20780930d92584414293a51efd0bee31a82fa86430d9c546430f945a0f1c50f42c781aa4362138cbe92412306a122cbf7061e3082117ca0d14b9085e3b882b2840f065c6a84131882e10741038131007218140ff80952269081e0988039082e10742dc86e10db617e430281ff012a030c064816112122282098c0391d1a081c20b841d007216e4155822f26ea1a8c26a8dcb1cf20be40984207807216e473084ef03c207920dac1b50f5a0b1a0f2d375258e0c820a8cc3f15c904de2fd86db0dc200e40f28a570c01036606a8bfb040e085c3e4409b81de124201cc6e50072036444682450bfa1a8c27c809b033a1d349fc82230c31026e01c86e5111a1a8c27c84fd09aa16e43508671258e4dd43de82450496089c111837f02fa06f40aa8151006e0ec4818937f077614d201cc5b90dca026c3508673258e1a8c3de937506fe0e1401c81bd037207040a8813704e2140c9cb840d082e0fd420381210d9109c6372809b0d460e143de92c70b724dd41bf803903721a8433981bd026e05440aa8029049619c411184ff004209c43d183cf04ce4adca8f427187a24ea413891370899026e37285b901360e14122817d1fde0084b144321956a2f7a10fc0d7093a110a073c7032141001e54983cd193a001c1ae8c65194a303490d87cb105e0f1c10e8c9b0ab25414ae3872701ce429a003c21f07d6001c63283cd193a3294606921b0fa21fd43e3832102820d844af874b29ca54142548c9b190a46fc6f9809f188e0a44315950c87d731946068365079a3274652821f1406071c0b283eb0e9654148748c9a879b319460683cd06c3087c501964b194a319410f8a03092653946518361192e1ed460643eb86ba594a1f4c55320190f4e0e783938e76154c38c421f952631946068365043e0e4c0b2421f8126032497781d30192087c6328a93181a327424a83cda09a32921d5d47b20050e4e0e981ed012602a46528493095e20f464e43218642280c040836f039a46146524321940602041b781b30296325c1908c9d194a0fa41b0c25f0d7d0c862518f6285fb0c7477442eb826a141215fc62f23dd069631683cd0349093e2548ed4848f301404f421f8126226a0fac44d1f4a0e420f1c87d060902962e395ca812b07b400340738126106c20e81f503c6025400d824f00e6093430286030bfa45549cc87290e4e067410f80a7014a030c1f582831a49087e02091d327723f0c1758bdf05fa111204ac04100ce091c04a41f580e6106c89a407380e6078e0fa8093083a111c20a821f03c6106c7e4421f82c2001c1c9954a83c710740498447082a058420d801b0116180c12685fd0c464bcc0038459003e48440ce81e3144a13ac10f41f5883a3b520a0cb1915a22f745758b191452050457f82bf15b60524568835326962c441d589a1038e04ec1b0830506f636249278541033607d215fcb1902822bfc5688693145204ec1d589a1038e0f4c575873d24360d943e687b706420b6c15f8305070a1a3c7558b06857f0afc3a58a2916322b44575921b0f9620bc1e9814115fe1a4c927950512ed0f4e58c8bdd15a10afe58c814115fe2b445148b110a36206c3e9921b15d507d658c8a2902822bfc1d589a1038e421c3e888170a362c443e5882f0f9a1ffc7948559161a07d434182bf11962c1a0a0caeb07560504ade8b111632) (q (ReplayFast.packedGroup 6 0xbc21abc02506ad18be0178ab48c5700944224623804a24a230bc0250dd1185601786228c230094799460f804a22c20bec02f02f9181e0128fec8c0300946eb453f805e14fa1b8c02506e1111e01284468bf70094ae945f5804a56f22f9c02f0e0517860128e688bbf00944e345db804a479a2e1c02f23c916fe01791788b6b00949e045b3805e43822d5c0252c29169e017869e8b3f00bc8204597805e40222c7c02f0d6d162e01294ea8b0700bc7ae4577804a276a2a2c02527c114f60128a108a6b00bc69d40cd804a0332297c025130d1496012898e8a2b00944da44f5804a273a275c0251391139e01289d689c700944e54029805e00a226dc0251361134601289a8899f00944bc44b1804a26aa257c02513bd12ae01289dc893b00944f04495804a2602248c02f0b3d122e01289bc890f00944d34483804a26ca240c025138911e601289b688cf00944df4445804a26e2221c02513e911060128984887b00944f14435804a264a20fc025140d10760128a04883700944f24415804a27b2204c0251399101e01289d287ab00944bd43cb804a270a1e4c02513190d3e0128988867300944c84335804a2862199c02513b10cbe0128a14860b009450b4261804a27020ebc0251305074e01289e682c300944f74115804a12c2080c025142503260128a08815300944f84093804a262a041c02513d101260128798806b00940808ed4805f0584012c0252a2200d2012c035010601240eb8093005e00941309152809300bc024819d2bb100d60178093022a074c0648223006a024c01780a886073f7c0b2426183ae024c017894f0072247435141d78606075c1308e8c86070c14049860504b6024c182802f0606014c17f422f94ba0d9411740a9a8fa4744054938d0b6508d611a8e82864f081c48342359b8608d46674305850e0c0e064808281b716fc06d836528210986130803485c316f430341d78106032401781d7012618ec054802f03ae55ac3b342bf90a22e8a152d2370a790a861c48e70848b3a348888ee51ae238cc73c82e11dd1090e20c824283c7546437781e284070d8c1b3830483db05c47b040e585524a4c029819d01ca029c22640e5855248ec049802f022a0aa40728093005e54ea062c0c514fa30b41a98bf08107024c04141eb9ba2116c6e141c589520a820d6c83b06b62f520d3c04b11dd05de2e29374822308f40bb410581aa1c9485587af064e42fa079c96b147d03a61ac8334808f024c02340e383ee07e410682028123508c2678026811b13fc2e2955b0f1a15fc13f4083805e045201aced5005f00d40f6802f226900d606481ed006a020c1af8e9301060d7c2578091006a02340748bfd184a30a453485f106de0d6456a8be10d7a4e4c071863716f5038e0f6809301c642dc517810523dd03a6046808306be00d40f684af0126124c07480e301e60f241998fa3110a2a7c5318c210d7a42dc0068a2f057e041646f811081e7020c1af808d01d207b4257809317ee2fe452d855303a6550415f81991dd903a62578091092603a45fb8bf916e2154c324851081d30f241998244811b12bc041809102ca2ca45978a31166a242c7a28b250c8219243d98b1c810700d40f68083011a03a43198e9281d30234041803503da03a40388e9281d3023404184af092603a4a1f8cae81d3020c046803503da18f2046c083095e124c0468f8501d20d941a783c50cfa28b45508aa514ea44ec437841d03d503a67c284af092601c463d8aef18fe2a1c0e58353186e545463f86410c921ecc5d3408d895e03a41b2808d1f46221463b80f30c8219243d98ba081e703a41b284af011a31dc39c8a9f110a1af47d180352726251404183cb0c66124c846866118de20cc417871b18c600d40f6802f0ab6163c1e882e501e50236074836506d2020c1e58633006a07b401784930aa6072c6ee915d2462023437a8721065e14449e58a7118e22bac35e93930ab63304079d549072103a604183cb0c6612bc24980e915022a0c07987211a7103ce54085530c6635fa074c083079618cc01a84af09261cf41998fa3110a2a7c45186bd27262a740799385211a54f441c8833153206b43fa882f0e362a442ad858f07a24534172842b2a9230740d38a8905e211ec23c80e881e7190432487b3149d020e257849302ca020c08280f30d0604341528a35147607141e3913a854b0d945a29535039608862cd87211e8904365a58365148104160b2867d0c5a170a079c0831a4a00d404982a4810700d40f684091d2500d62578493069a0f544f581ed005e00d4226892f033a0664082810d09163c040ca94e329860ce4786403581e612ac11081ed005e024c01a86e30dba1c048eb8753084a005c05381f5082a532c3c291c0806b12ac3ce80f307aa05941a681ed095e024c24980350a2a020c43e833708362b8424581fb06060772079c4ab07aa08841a684af0126124cadb80390dbe101c37389eb01e659544be8fa5272903ce0f6802f089a24bc0ce81990329020e04180f288370f449d493ab095655d21eac4af07aa046c20d43d587aa01c420dc1ed1dcd10560f6802f01264fa4b24892e87ab0d34249894684430d3425780930926252c341841b044201c408d943f06bd0886049894b0d060dfc1c2834d095e124c1108415083e0f2411683d50f9620bcad58a9d1842) (ReplayFast.packedGroup 6 0x98e27184a504c6403c52d426389c62fdc52d808101f61db4254825f100a4874a624225830a2fd45fc8bfd165208945b884e30176153437b862d0e7212944808c0504ba4c2c3aa8239039e1ec41c99123063a4484110880f102206c406980d10c86191400085a514b620143d387eb0a5212e480782970de611ba11cc4a917ed089627180bb0edd00c65fa8bfd0a9a1bdc316873909c612941db91f7211a464442e885b0c8619245fb87730f8e1fb43d488350cbe089459483d101763ffc14d8299070e03ec2178031047220648408262844b2dc41e788c1085612a43aa418589c62fe45fa8bef0c7e1fbc41884ad17f905de06b8f1c828b0d948274127a28e0502046c2f71b05019eadd8733075e09b42c7403d8d3a1a6c248861b14ae0b8c134803d1b26049c1128067122e494404641278d3a497c34d90d305c6124452b8d9304a609642ed8243125d00f634e869b0922186c92881770e521a7434d84910c3e0b8c8698223123200f41e8933d050e049c1d0827505ca3aac9c982a51a7e134c17883f30a060674497403d8d3a1a6c248891904de051427f82f1007a01242018424824f0f441438273024e123c129808b044905de34e869b0922187c171891902ee56ec0c2861f07a209cc1438763024f014c9a88126851f0a3c19a42c586e60b12194c37909e10c7639d83e880c3575c03042eb844633fa174c223056d026e32a809a8563088c77342a384461da2119c5610cf901d61198074852321c41584059806201620bad2cb02e90a162e0880c84fb08cc25d422b894219b210dc28116d508661118290842b127c49941b58e6e0f9a0c8c5c30431061685082871d420eec0b583b104e6530c995876282ef177417190a12b76167c1348185011a229c0bb408d8d36167c13682ef04d21a7486982231a7a221c04681151b460fcc06e8616830b177417190a12b76167c134829d02ef1d8c6c9414585460f3c0bb93970d361a74afb8da307e60514619930b256e434c05885870436400c1cf821e82ef088c34d89af0ab64c2c4974145a4a21a6c34e81450e56160c223864f1da9051614292510446140c30b8d3c826b556c13e83bb1c9d04be106884106f200ba090c329065606d2087c4a710be24d2065c6ef2a32032a05ec25b0d8502860448144813b177c34b836506a60cca04bc4970879023e01182b280df03543ae406d880221e2034c8a500da1092031ce1112da08e4115877c80ab239427540238046008401a819d0a12140c02a81910446113422c80a700d2018c4648701258e07d2034d1810f2604ba011c035033a008445680550446113422c80a72766008c9a4955b0d461b8c36e870120aa40dc46483d1021e006a011c223033a00d401088ad089a029c02a81850322008c47081f50b0a01a403180bd00da1a2404e406380c6165a034c19d0322190409a82a90ae2499c4b44023844600d40ce8459089a0154010819108fa23243e280630036165c11394e30045015601a819d0446113422c80a72766015430286df0dce41f42fc85ff2caa596c37e849080ab088c01a819d0042116422693b3014e069c0c28191070a088c01c850908b2104422682270c0617f401184e505d223843c984a90e9a0ea201ac185033a00840c8804d274a015401c92970b76105c206850507ea3b5401a8447026a048481a4055a74a0674010804d09ae0644111805500c610642078ed50ae6111c30a860f00d201bc06f83f1011e0bac01a408f87364b1c35084c320a901be6bb8dd111020c740bb8ef480d306440ce93a500aa10642b98ed50042013426b822300d2037c7734069a74a015420c81911e0e10dc0ce85731daa00842078063088e1854320860f079e06141f88599091236641a590550b2a187417791c124cd01560ce8021030a064402a82551fb601a414082a30d12023c9b684f3042a0dfc365924f00de03c2047c191030a015403482551fb6067434483cf05460a04050837f0d96493c0478c050091023e0ce80212552023c28b92670afa025c26285048143088c01080551dce06440c2806904aa3f6c0ce8689040a013426b8f4329f6085423a8ee30b5625a42628717012d01a60ce8021009a135c1118069013b02fc773406980aa0644026860129f601a4928837e80d301540c8804d0c0253ec2da85e104aa01a4037c40b25523b54602844680d3064430084270c2619440374055844602747b6806900aa02747b680690bea3b542058281105a0e12034c185033a00840c88fd110fa3f6c034868906f621f410a84f3098a197404b406990fa01342f085b50c02028419e8068813b067404e924f070902760ce952b013a3b8a071d57319b900be01780e2843f00bc3824025804a087a174c02f05d11a5e012888a83cb00bc0f240e7805e039a1c1c02f07051a5601293b88c27009430940ab804a02aa090c02f02410b2e01782ca89c30094270439b805e0e6a2e0c02f0b81166601785988d2300948804231804a08c2347c02513e5037e01280de82eb00940ba4689805e40c233ec0250fc519c601289628ccf00bc44f4103804a040a0dfc02f037d194601293e48c9f00949474009804a00221a5c02f0695190601287aa8c7b009442641a9805e06a231bc02f1e750d2601783488c67009441f44c1804a130209ec0250279037601780dc8a6f009429b42f1805e))))) (q (q (q (ReplayFast.packedGroup 6 0x60e58569102a401c07e80fb00023ba47508edf0ef635c20dacee919ea3a8438684e6821333d45104057882e02940fc840b01be06a402482ad1dce090c14f804b0552002414081090b3234dc7bf8617038613cc0e290a112d6485c80181b5054e015c75141c5a6e61b743718d99050906d6550862d1539042620582ad01be135414f82a900120a0408480a501be06a402484f32942030c0258009055258a410f8213124906a612180a501be0aa400481a9081606d47bf8667249e3bdc49241c389aa0426282879f021106d60d484a90a8a037a0d4d21d01bd029610080a4832325aca8c86ef154d029675882a900960a7c06f8191055a02940d48ee708b63b544508193814e14c490b855b03261e4c82a94e31e1a165429a82f4835300242844191855a029406f84d5053e0aa4004828102132d3cacd41038a6a0d0a06fc1b501be064408181870abe171cad993330ce614fa06fc0df001204220c8c1b52ac6037c08182ad1dce171c14f82a90012442445685410abe005429688630322070c0d48389019d06460c88e50819f02d46268c51095e128c39d8ed50ac64ecc06780d505aa2e4a0e1c1c31ce106a6758819103520e240e1ce7709be35920d4c0b50c5a116c627849d1daa043c9c393b3019e0b545cb41919cae137c6b140df836a558c4218191000e040c1568ee7053e0aa405a801501be18b42328c49054239420c8d0cf055a0aa414f81031d2e3b9c05a846501bd040e0e180090206042686788ac820706d4025810311de3a3493b858901fe090442a86050e6219d43c74103836a4a74081829f085215bc2b684a90b8e012c004927701fe06449b995b32ac6591c339810883233a3450d940903522f7c0ac80a28207171c3e2870b00363a34126858901fe50245ef91b1074a064206fc0070206037c3168ed5194204549c38246836b0ab4773829f016a07140da80070206037c3168ed519420454602809f01aa043a0e2d0cf001244440e1d0cf055a3b9c1548009000e040c2528ed5038a22820dad0cf00124442066c7a3019906ce0f487792162174a00bc0171fb618da0d7c039050d03fe33795b281a7034c07f418599ae372c3c58ec082e7183499a4163845e29741908a7a811f023c34a415788861bdc6178408817707b41e8405b80b6017491e40598e6e1ab44dd81b5035e56bc3fe86590da500c605d84710446138c5fc849f00622fc45fe816300b249445fb81150c5a154c7db4059817611c441d818502c6055c0188bf114b602ec5fc84e320721c9ca7e900308560164400913882c700c45f880bb08e2156c0c2415789c62fe405d849f14b62fdca0288130ffe0b5c215803117e211c40c2817300b214e2018cbfd09c62fe405d849f14b6035c018963d0ee620e432387390c5a1982018c15717e6138c52d81c717f202ec323849f02c62fdc3a29403101e418c3f7938307ee00c45fe85510a222ca40d9883b0dae2f5c2fb851d044a131c264939d05e6537a0d9cac902c62fdc2718a5b038e2fe405d864700622ff42a8849f0a222ca40b987452806203c3f7938307ee055c5f984d50c0a35041a395e1037207042d981b317c61be411583b7006e3dbc3f2842483670f3caeb4163817611c40c28559249e15645fe945109aa1a8c2aa8fc482af138c52d81c701762fe432380d717fa1ce40ab84771651055e0ab8bfd02c62fd428584d50a422f8c37c8bf90e72296c0a580bb0c8e16bc25981b3256a143a0d9c16317ea055c2ac86ad249e20ea0abc16317ea296c27181c717f202ec323849f01ae2fdc3a282d7280610ac409880f102a1ffc3f7900717fa4e0cb1e85510a220fe45948157096614348bd927117c5055e56480bb17f2138c5fb8a5b0296071c24f84711202241456986b50a1e20ec5eb86b10c0a04bc0e18627046104be1bc820d025e00bc0ab4163817611c428f818481772fe427184a517de083c05d84a929c902ee5fc8bf706ae02ec5b886491e8a2ff205dca5b0d96058c5fe84e3165202ec5fc863106ae2fdc8a7831d0aa63d140188811010201f46f583970c8a1e9c8db83b707761c3c14b416386ae2fdc11186cb17f2138c1408bfd0c5a154c7a29121044219143418163044e478c65581ef047a37420b1c35717ee154c5fc862d04421a0c27191210b4a17a48a78815200e204c3ff877f1e8a1914321872314b61d14480890515920204807963d016e02e40d980d302c62fcc37794ef06f5058e0b193350a1d08965fc822509c5083e5f7824f17ee20ec5fc84e314b60dd4a028ac91026203c3ff9063041e0c8c1bf8786841f2b245f78bf909c62f5c10782c1044b56a45b8420f97de2f5c29d925929de2fca02cc4b3097a491c5f94031844a2fe40c28bf517fa1bdc271803107c6083a018c239016a08945fc818500622ff42718bf703aa01645b8832d1062418c847825d05d101661128bf9030a00c402c4239844a2fe40c2803117fa138c11c8bf703aa296c0e38b7916e2016632a80ef00b205c4a86826521e648643938341277508e61128bfd17f218b40c284e30662083e5b88c2700b30614112828117f2088c5fa8bfd0a9a18b439c84e3120a301498587550f2e09a41318ac923c6083c6898ecf0bb61a242098dd1023a337411c805907a509a60c28223180a4c2c3aa80ef0caa02d413485610c2e24ba134c2390ea9) (ReplayFast.packedGroup 6 0x60caad83b10e5e088c3c682bb04f64b0402385d506fa054c030892e808f088c0e08422807759442bf4035a03a57da016c223246900ae158804d0056011c01d803500ae168c312807108c6115c76a8ec91dd21acc2058b4d1dbe3b0433485cf014a00b402f80a31b9617249b48053221638cc6b885ef03b60a7472c809902e5028e14980a2814b106466b40a383b2173c2d185930f164af43c440718076013401a8d0c805700ec02680351a1a00eca6c802b09f2433caee804d006a015c2d1862508c6115c76a840b1b9648d4a958cd7030a3b2476081d925be18a435983df0b9e509c3c4881d1dbe02dc1fe4035a53a00d202bcee5009b00ec20b8ed508c63434038819d253a013420b8ed50b764a8c0ca83f50c1d00ee01d841700ad00ee01d80579daa117c771403b9dca00ec038840b1d8200ec02684190c4a028c02b8dca81470a0424785b500460a0a02bc625007600d40268419299213cc02b80e3016a3b8ca1389030f163fd422981c70d820d7202bc0a70d1e23c414084711fea335a01dc0571a1900d605180470446029401080351ae201c4011840b08323b9c05f868f0075028e023822300e2029420c840b004602ec0518281105a01c411184a908e2044424980c11dcd00d603880a50832102c05180350d964f7c69b89610bc100d6023822300e2008401180bb006a13b41444035814a028c2548471008e01c4088822309263b9c01a80c1841e288441d895b1849028e02380a5004600842058419009a04540ea80c124a215747bf962922da028c21880288183011c0528023009a01c40ba82230042102c20c8ee7069a35c405d80bd00773b9477389991dd2372c7648ea125ca03c40ec803b20420f8430581850bd61a1492240bd800e32240dd833f083d02ee7738ee90e1a3a82052c04704463b9c76a80bb0046111ca72921d017a03040528fdf0e1a3bca060c4e1000e1a2c77440bd81660c140528ee481773b5402380710222183c0388023004201340f894e5243a097caf291550eaa0b64395848d091203742078837070901c60008052806b011c111803501f1011e05d84191daa103c05e95190dde011c7738e8d00e214f410d844903e23b447668ebb062608dc07640bdab8602ee03881e9017902961118f7080e3372c12180711daa3b941118ee70cb61bbca8c832f014a002478a40a592d62a8a038cee500e236fc6e986d10dde106446a836080e3433c0608ee70dde54640388d0d00ae1bbc0608ee7048613ec4b58aa30c5a0642038c0c11dce090c0048001043603ca02bc46b1dc50146773819500ae3ba418c877919e2471c02884691b85015e15d80178446037c773801724a22daa00bc0fd04463b9c03883c50d960d9c00b8e81014a065c02b401781be03f41118ee700e20f1400b80bb00463a8205dc0bb1d41005e07e82231dce01c41e28ea101fa088c7738071078a0d9c66387cd0f6e04e4010811b063e0b6c06f86cb07a215740ea921d207206040a1837f09521ca439383b50f3a005c85382f125a605646e580530cd646ca08dcee703d20a4c1468295267a1c2207ec16501be088c77393d3023604fc5b583671d2a1a3407e413fa4a2037a08fcb2513f9046e06f834d04463b9c9e981650c5a03f626d84a5067e3b542548b5081bf037c07e811f0c56088c773811b069a4f4c82785410a12008431582231dce046c9e9904f0a820e4208fc2231dce046c03883c52296435456286108223008c010819481fb037c029822301fa008c08892350c55044607e80df0046014c111923502ca088c06f8ee70c5a0d346ed40fd81be012423880530446065401082950c563b5420b8ee90832102cb368e9881bf03f41118ee7120e037c1d940fd84463b9c05281970a662dac07e805300ae546449384171b0a18ac76a40fd81fa02940cb82231dce0444493839c8223088c87740fd814a088c77380df83f632cc655951916d502961118ee71aa23ba402980e50149015ea8c807319660bec30181fe802300441d980e505623ba402b8e8c814b43bc02bc31519dd004602b80a511de004412582230b7a56dc10b8b3d0222037c47780110496088c2de95b7042e003c0d39131084224bc59e85272caa10fc254847b20fa1d340c440df834e092c11185d905c2186483e40a5814a56dc14e8ee906363a82052c2b1034e33ba046c46919d9015e5a78a0128660ac4234821080970acc000c2a91d42015c1568ee7000202940fc80df053e012c1548009019e023475880fd08ca3b8a084cc250c5a308207ecee709aa3ac44508d710b5a04fc0c9811f1cf1033e2ae9251292d02360258009022a02346b58301061a0c6c7388e831d72528433a88ef0492166421283790dc60bbc20081b70b41023608a8ee70096002423280cf011a35cc1868e8e811b03f43318d890326023207ec301061a39b40c98432819f3b9c22788ef049223247644057855a3b9c00080df053e0aa405a8ed500ae116c33d845f210615742ad81870c22183cad8862d0782033a02bced5055a3b9c6d9800180023b540d482ad1dce0aa475080570e22184202bc057253a3b8a02bc0090352000476a82a919ea183a000c1a9055a3b9c12180df053e0aa400480b50926105c02b854109f213b4084896b069a0004ab792171d42223c8278cf5006100060da80011dd233d4750870d1849)) (q (ReplayFast.packedGroup 6 0x7e00b930d2ac64dac33a801d04860114a1080a5252a4b3400f8566814b0f3c00e40a38826036c76a403d802e011493b80170b8e4c3411f824d014600f40528bdf28121d2c337893a814b009c0f240a3a796009c538403d803a093411f82270002005c2e3930d0486088c03b81e52812009c04e8885094e3b542098d9901460adc01e809d2b6603143398e0f21b20b1c06b8e331a5a3b02051c23f002e171c98681e5004e221411f824d002e4c342e3801d03ca502414e82d3076e009c04e84a70002090c11180770786041c0ee8541064a44ec1638b7c803b4d4400bc01d002e400483a9518802f028c00e900120ea1bbc00b883a8147007480090750486028c88890b90ca6066c06540a3803a400483a86ef00122d5a00ed131014a028c121822300ee006c3e28cab014e4444a8c800710ce027c633841d003a1fea053c02f1249029638580a30ca601143e2801b0f1a32ac081892481470004121822300ee028c05287c522621bbc00d808b014e079c13580b104ce230c2808d210a8215749e58a9f0b160b1c22840a7814e028a052c0a3014a029e14e91310f8a032a052c0a304860114a87801b011607e437f92cc81471f1405282430002011411180a30a0e40d400d870b03f2508c64f83488147028c05282432842066c4fb40a58146088c05287c522621bbc0008243008a1c2c0f181f9124a0d247558345020618bc39487310872066c33b40a58f8a1c2c12180730489028e00082e8813300240b2405d98b2126420a40418a5a029c94f92a50c421a540ce804a80130a0431d804100124b92020c0410012026402e82071dce0a041af40418132002414080410146008c24740a3850202640cb81af0b721814015819d212d010604c8281008216d4004812280bb008c04c400980ba002404c405d8132017401180a480bb0a049498ee7015a24ac02e8d6b1d723a5c18d835e80bb028c052823d0502400484885bd0b0a089c9498ee7015a02ec0598cb51aea35743af805d04fa0abc6cb40bb8502337c7798e3b1d52017413e8d9705160af49b28e5e816713a43ec88290fae0f7405180a5047a0a0484885bd044e4a4c77385db06be0c6c7b38e2b1c9e174449b8687256502969498ee7015a029474a80e51d020ecc386804d1852139c61282df0061029698a8ee7069a029405695170dde086a056c09905024cfa052c1f301334c5404c405b80b6034a051c0012125023e24988e900ee020402685410446045416f8b150c0a00ac46480618056113202bc0571902516402bc04d00ae31ec1b28c2480af0d3402b82231dce0184047803106d22bbc63f84a71daa5654407881520c6401c0518077083203ec2348eb08147181463f94731226472c5d3408f80c230dc1a9803100c30dbc1b2835917c2015c0478c290e92452c1db82231dce247c48d8ad50c0a18c459a812f16f60a4415e8233005602d444340578152015c030408f809a1842030c5ed09cd015e0268101060a1d14054834d0c661f4440b81cb0c2250ea027c02b2bed0136027804d0146015c1168061066a32c42528ed509523254a2c90ca80af028c1118ee7009e31fc05480a500ad0186051808f009e013411681c906e60f6c3e6877f22ae03246538061014b129412740a3809e01345528a87086a1d1c2528ed509522a3c2f890ca811f013c026825f011e2a945438435154e2a3c338874712aa432c1fb835b23d229d2047c25f04463b9c027804d00ae08b4047833519620a3c64a895521960fdc1ac91e91875015e63f80a918ba015c0e3802b20521db43f7863f227231d42ac87f8811f097c1118ee7009e0dcc03083050c6200ac26d80990186000466b88a11d1a1e740474099805644d2030c04d045a07241b983db0f9a1dfc05991131ef1013e015804e80af31fc67180a8809f088c02784a92c0d013e111804f0aba11341c881f50f3a029c2c280cf02860024066404f84463b9c03b804d00ae013c030896b069a02f48889135114246c47d24061809e01347ca8a96809f01340308aa5150e10d40278a8e80c301847468071804244d2030c36d06e600c202bc04d066a32c46408c95009f17c419f404d8e965414a7281d50aea12a40578047844600ac450403582760d942ab402d8342008caf240158e9a4c7a002c00509fa13fc01095f6800b0084111878d0d461b8c36e8005249e1564b2d901d125d001600286a30dba1b8c96080390f8a56cc023866f203a42a2002c035000a00542e395630afe0b447504015800a088c7738021057602fa002c6a30dba00b40238035000a088c01087e507221f9493e892e800b088c35186dd008e008415d8ded0a3200140dc80150b61011e0278395122900d60c68181033600841118035056a0f4484e86a70b8a0e42016c0210072088c962804d0036441c016804705760a8a016c021009a441c016801b0072088c03082bb00ae54ac56f4061a58a011e0cd804680af0aec181404daab61a8c960878d004200e4111834d06f20014026819b031e060c1be801500ae124c22380ef04fe0bac15b8165077621aa02bc19b0a8204e402b8ea0802b008401d80150b8e00d202bc88f054e24b482788730ac901369628047a03a082a01ac6a30dc61e3412e8223006a066c15d8135008e001405683a7059a56ea023c035033609743c68223057604d480e86a30dc6) (q (ReplayFast.packedGroup 6 0x52c8ab94670b960b14923895d00be01f42f583fb08ba383200ec00d009a00740138c02803b00dc00e8971006e1cf400e81cd001a00fc41d843b07ae1f2c41787d10f8e1f343ff80d70bf6464c0b2802917d237cc60d87e70ab2001c0068a65207203ac39383ab182500fe39e8037001a00740e6874b29ca541492784930a8200fc06b805514ca306c47a9193085a05040b2832914e20f5c3e887c704e200a61e7802880ab00740e68698807f00740e68699180500de111803718060fac6034037801a01341118a0f04460ef41db802907d62fa2014c73d003a035c00681d500521d2ca729505092600fc1a6803714ca306c47a82ed028208645bb403f82e24764073950d29ea485c3a186572b7627fc34884b6806f0cfc00e4029803a035c0148647006e0cfc00e883b001a0734a2c945502ee045c05a91c914c100de00e800d03aa07342ae90bd016a239a014c83b182e1cf400e800d087617ec01490390aba46848a68b7705da306a014c73d003a035c0068a650bf623d40a0883b087605c48ec822303aa1a8c46e800728a23d341bf82190c0e2ddc32581df01b207e4202401d803a101a006c00d005200761118066801b003401480311262235c053400d801a029c0e7802900da0d3400e87210c9211445bd80370c5a166c89086830c7100de2a980a6803b007401880a712ae00a200ec00d014e073c014801d1e8a2dea00ec031014e073c014806d001200742a98a6912b6015a017c253002e0962006c223005200c4006803f1dce00dc03680a705be255c1a683b70e2200bc01e8be104ca0d64153403f806200a401b80a700da251c05380310aa601941b78a68806f088c00680a7005200c48bb83b7210a206c3e98037015a00c40148ac70b020a9a01bc037001a00a403680a70062413c1a6802e806f00fc01b8be0807f029c014806d0062413c1ac8a69006f00a4013c22307d50036018800d0012029c2a98b34801b00a400484d100da178c518803f006e2cb40539177209e02c41a68b25163a0eec35e800d041a009c173805502864f641c04055814e0024518802909a201b42f1803f01622c748278b250d7a0d349ee81b922ee05ac1db8223033e02d4805835f206500fe053802900da00244858946806f00a400480a701660154268908510361f4c01b8031121624c201bc00900aa13440598029014e00dc1db9177006100de01880a7016600a4004805509a2421440d87d3102a401c0378b1d09aa01b48bb8931069a4f6c41d816b077628c459286bd041a4f7404881b9038201dc01f8605006d00fe0048055069a0b945188b35014e02cc01484d1210a20443f581cf09aa01b411180b5007e402c1af815f08de088426e8da080ef01dc4a98f6e80ab02cc037802900da029c01881d12b7e206c3e980bb00aa120c228893080ab088c02a83cf0159015605d883b0062029c05f805509cd02fe05f80bb107602cc053802900da00c40e895bf10361f4c498834d06b600bc5f088e5035902fe05380bb006202cc014806d1cc2413a05dc0bb09ce02cc053802900da00c40e895bf102220bc05f83b7079e4eb427540bf80de02ec24184e70166029c014806d00620744adf8811105e088c01e826509d60ef49d640bb8166029c014806d00620744adf881b0fa601bc8bb893101762dec1de8b6f148616041ac8abd16da088c1db86bd069a0b949c98689015700f405582ba817702cc053802900da00c40e895bf10361f4c498834d22ee0edc3658223017600bc01e8265054e015c1ac83bd17a902ee05980a7005201b401881d12b7e206c3e9893122ee0edc26a822301762b1c1b782a681770d34a86826506a21cb4393872f05ca003434482b901fe17cc37540b389aa15f2037c0a70a9e00a40368009014e00c40e8904f22760074053803103a200a43248f4509cd0076adf880f20c6205c40d864922464cdc3a29387058e416484790bf034a0e2c1c6806f1f0200740ae86cf06ee1efc8fe40b1814e00a4036803103a256fc4079063209e0d3400484d112161924163906f13aa42fa056c265007900a63078029006102ae0fc81f70dfd00a653280a70e92101c0e7800902ca02ac41d80ad182615aca8e8813101e205440d81410ffe418c80389470fa6052c3a48407039e0d3453886bd029e4e4c5bb91a50faa55fc03780b500ee0edc0b486051852042c8ec82e50162001c65586f10b3e3f943c881f7005102c6203814f16ee035426a8037040a42fc161872304ba26ec98e8c1a815b02ac41d80a70e92500c407951d20c60504056834d14e2508c0ac814f040a2ddc77095d5180502b64a380a68157256c053408b8d7647fc25e894901163fbca3c8e5c814f088c0848ee6806f234c01382570ca600da052c649039a1d1c1ec818b02da1f242d180f50a4500be017820d09de3b52051c06d1da9022e25e8891037a14e2036c06d1076124ca72860e80db129430784e70926088c31684e70d96487427a86a328a23f2a033c3eb09cd012e62280ab099a0b3c43e4045ab42229201ec04b056d007e0f0846b27dd002eaf488110fd6448c321800b08d9007632480d50242041200bc017261a3a3400b803d2942005c986801d24f20934045936b0cea00042e38243008a088ca0490a12ac6007c15b80a5252a23ec033887900da1d2c05140a591a629cc09693552599) (ReplayFast.packedGroup 6 0x73c0418ba30946193440d87d314a2021e90d800c8107073c0148083094e0ef48a5408380521be4a7b822a81030de4ab8405d80ba020a014c081172a01745c88a45172e2e4c39f851517120dcc25280870c5a2e2c0b7825f00522e32040c00d011e02045cb408f97122e4c3a59251172e291404f83c724361a4c3e5882f243e54145c740818a2a2e440408b88810701ec5e9405d80f62e9c0418bd1094e0172041c48100f704f403d83cb001a09848a7881b0fa61fcc23c407b80f62e940068081878e0e3a03dc07b14a22e8c251895a80f7073c253800d08a232fc3918f4480c7002458f4049844e01240318027009901260058049039a002401d816517a20254015873d1dce006c528836f01020f6c66787d108b611a4b184063801600ec03183630019018e02480631792128c4a3800a80c7088c773862d0016012401d8611179a3b540318bd300f60dbc52a407b979a18441118ee7209e11ac0478a5480c7002c02ec95b14a901260048261090e0254773862d090100ee561803b028218b404a8ee68077002455440118446000c88690f700221e8c1434011a21a003400185d7221a0034463827926a9000e0398002801f00ac0088d508007003400185bf00f6020c02e4003801e18141118ee70056000c4b58d510d3619cc33a8a1d02ce58d49d04003801e018c2ff822301060c9c0cb817f0dc21a6c33a866f00761e8c00180c711c6026c024408380c6003c11182bb00ff066c083407b801e018c2df800d00ba0034111832712321e8a02ec00f0c0a088c773802b12d6354437086db23ae28743318433046a0c449eb400f8c0a17fc83d85f90c0a17fc111805d001d018e30281fe801f572c015800d2086004400786e12c4a0a14b13405d80561b6c02cc0110019015e13b82ca80ab3a34304800c80972f441e38ba2808f12041e38478804b14dc773400b8096188c00580550151002e012800b009624b411180910012565440788150fde201480380551696016463a81a30c7e317432a80570856011c05a900f150d015e0e7892d2412310ca868a870dea58f40d8852a80ab009c012404781de1e5c246840b125d0096005804b125a31fc6388899004a10ac02584150122011c8078a82808f088c4a04025809610540e79249102a401c4078805181e06c40938a828017088c02e800b07d61052005c055009624b411181cf00163b9c311856b102a401c02b893480171644048807b00fe020402581cf00ba015428f892d008e088c00480251506227451a8a7b2b2a129c087881101a21fac2a9862d08da11bc005842b07da04743cb892f08061a2202ec591012202a40408a8680af035415f40558096024402a805700b324b463f80a9174e56542538de080af088c77380570c5a105202bc59104460154773804b0122020407b8a83125a073c2b59059057d01562c8804b008e02440048055098212c4054939d09561be420a822b0782003202ac1cf01022a1c5418a35273a29dc37c82a70455012e0238c7b004e31da023c0910446024c023804b04be12a438b805500ae027464040578c5a3ecc2528161010600740e9841b0d16016202ac41518fe31f42a480070d16029a025c0470096380ca25404b808e024c0488055009602b4543404b8126011c02a804b012218b479b883900ae10f437d808280af024c02380550122015c3ac8a7e80af012c049804700aa02443168f37106620bc10a86f70a9a0544389868b1d1a3db46294055990208ec639816118b61ce402a404b812e0172023c2230e96024c0ea94e5249e12a4057962729ca12a49288093012207543a58047249e02bc058804b0446028c05a80010332006c02b802b0af2018a058c223082e589c05a819900ae04c48884057800e106c6348c5300ae29f2023c6bb01261d2c12f8753008d02b663f80a90eea317204bc4a5012d029e04884151c062a0c63f8c6b01021992051c00927a63b9a049c559249e024a04eca87015236d4636409381220daca25409195de088c1f5814080ef04ec006406fa90e28d2018c13b006101b66ea800c80cf0eb42cf405f979e2f445c983551709015e0e3817680630264004803080ab569c37d8838806318ec1f58a40803b1494006801d079200c421a805703ae13041e38055273a125437c822a80ab10d400e8054806310d4292862d003a0f2429284a1003a0f2404985470dee00741e4800d03ae13041e3915a803b019c21a800d0a4a075c00e852f24a20ce43168c60803b10d400681d7078e019c018801d0d26017c049854b1abe0d34ab8809c80bf156421a800d0d26493c02f4067886a149437c8495006214bc31692510b1600340eb83c70e420b748b5405f8a4a135435185590446046200ec5250c5a007401fc693001900761a7801d0e9600c424a86f9007e149439c871510ba1f1c86e95050125007601884950df200fc292873906721a2c356871510b2214c4238821003a191c32483710aee110416083d4806300c402bc009099d00c601883cf04ca088c01e4031807e075c29283d500aa18b42aa8057012624840188441096a097c1a74057879e156475140558a4a0f5432483c909823d1201fc1d7006f0f1c00640318a4a1ce40eb894d03564662006c00d006100763568f58801b003400e84a929ca20ec38b825f0146077a014c1cd07b61f3442387ff0efe)))) (q (q (ReplayFast.packedGroup 6 0x340f49280806b00d4006803700860014746830b1d41010e01a8041801a00fe75083171ae100ee2f38e8c806f00d400681e9006e088c750830b00a200847464037806a00340f48194806b00ac004833b006a010c01d8005006e51bc26a819b08a900de01b8035007607a400294b7001900ee01b800d1d1a0be473c403780120cec0f48035008639248e3403580120cec758946f1ae2137c11188a1226a0efc0208ede806700e4015859d00b100b643e8025805a002c0e48025006600d40058037006701340194035828201942528698804b088c0124033801a17d4016800b0392050403280330a862c54225867880670514005402d80160c3c00e81cd145a050450e8065094a19e2014cee519ae132c758823d006601d47194027804e00a401d9453057e018c04a934e8053009c01d8ba500522e9c006868d005a2e8c39c8479148e11440e392cf173a03ac12f8034807700ec3f88029004e2e8c23c94e5249e15642548b9f0c7e2e6201dc00d105e009c01482bf17462e9c39c803f0076156404f8b9f0d2656ba01fd24f005100b6013802d013e01dc5234035973e045c5cc402d804e2e8c0148ba70e7200ec5d28035005a2e74075825f173e2e6437b86470df6045c3668822805b009c09c8a4700762e9401f8029174e2e8c23c800d11a21c5c016884b17322e7c3fa863e806b009c09c803f00522e9c2ae921d005a00d42a68b9e807f00ec2288e8c8077494401440359f8200ac09885088053009c0148063011e011c0148035004e291c0138479039e018c041807b009200ec01f86bd06f24e4c1728688808f00a401a808300f6088c01380490076011c35e837927260b940558062808f00a401a813d004e291c01fc03f173e009c00684791746129c924880f0fde1bdc2a3807b16fa0d4c0a4934b013e012401d860500c6020c15f91910b3618fc18d868317324d34ab78b9d29ea0ffc25f88ce807f009c5be800d06a605249a5809f0106156c4594035804e2e9a014cba1004f011c01f8027005251640e4804b006a0f2c5e984a5067e1a045d68717013d00d601f80270052516402581c9006a1204242805b088900d601f802700525164025800d006a017404f921d092618b40b7405d80522314006405b8052003438b88c5013d00d601f80270052516400680350095011e01f802700525164006804b078e011c01ac33f175e1c5c12f809f006a2f0201fc02700520174025805f08ce516446c87d10ee61f343dd81c9094a01e405c80b7007e01f45c1805b010101f6013802900ba119c0259459067e021c5d5403f804e00341e3803e80f3009c014805d08ce012ca2c833f1756129446c87d10ee61f3400680fb0c7a01f403c80d1010e11840404087804e00a402e804b00be516446c87cd108e0034a778bbd11a200fa040c0270052017447b805f108e1eeca2c800d00922e0c357814d11262f3410486d480bf01745e5403f80ba2f32014c00d004e012c228801d14a629543168178804f00fc040802724a22f32013c027010200fc006804b00be07341e391450f9620bc92890b31785009e0408049007600fc006805f039a009c111804b24a2156c5278bcd01160d941e3862d177a3cac1bc8b83116649bc014403f807e020602f8081001900fe04f804b010e2954527803f0e965394a8284a9149a045c52440878096027c006803502760d9401380490076181411187471d1a21241bc814702922e1c5c18b81078e1d2c35d95a11a8214644358d8b2252556c89985128103012c4ab82df078e0d9452a405f80be119c0e8848100960074006921b0fa2205c8a7405f8902003402f869324a2027a02fc74b0902012ca72924f2a0a00742548541091618b408b8156804f009c0048487079e003402f809f004e021c2408467007e00a437c924f003a1504abb402780be027c1db804b0e8e55fc3e5882f0122009c1e78029001a1be4349909f0a82493c043809100be027c013800d0d260f3c01480490076012c3a383b72afe1f343db877f039a293c1b2813b21f64e2c5de8081170502460258747076e55fc3e487c1010e0024024803b16462f343a58329170e0edc1e795050052003481e8bc6810f0edc02589570012021a047c3cf0105017e004805f01060f3c047408781060f3c243405f8d9649441db804b00922f3423388f711e618b40e684a507ca54f439086430c8a36a40bd800c80972f4404c8a51010e012c1e78029001a1be490d87cd0f92211c3e0805f013e1a4c2aa957680bf088c00683cf00520edc5288049007649445e7805f11a22efc07595710db22f14011823d22c60e62025c08714a202449288bcf001a012c90d868d0f9a1f2c423882f11a22efc07580928123024404f8bcf0d160034351804b1ed5024604f808704c20734024803b0e9602441bc8b85001a11cc02586930f9620bca828093843a2f12048ca51001a012c1b28e80810f29445e48091013e146c40d87d3010d024601b807b14a2012401d8091170a0de42f6800c812301ec365809901060f3c5288261039a012401d8359210e1f343e8877f0f76205c3028f670af6209c80b8091177e128c8d192490a82022c5e2409186b205240748ff1245d023e5918027804e0262041c02901062e9c04783b90019023e0418ba717a2255c240408380521be4041826108f204f41de822a8107) (ReplayFast.packedGroup 5 0xcf4873858d02560f347f380210721001e04a80130056001c0278001002e00540068429084a439c00580350085002e04a802500160d8c02b4007803200ac0098095009e005c00080070dc64cccad98425085219cc337847f0c3208f46704007809e005c04a802b069a0064000911108523b9c02184a9000d00660158095004610a400b80191da9008e009802b0046000400b8095005b4944021402389aa00ac00680130d9602546fe805900a21c1c1f787d9105200b40208023007a3c0417185cd216a089c01d40418056014404a8ee708d20102016c04b012a141c3a78195004656344614013802600b41a68015040a0254027801700024f2c324858b217e1eb43fa802b084a10a41fb849322fa058c2548042805b004c1a68015001a398401f8ff8802b00bc01640139d1a005404a802b06fe0e14027801700021a940fb806925064b040098ded0e5a1b1445a88a50b6d01a61c2804f002e00ac00a80951dce0a043518999222200a200ac0151d19015e023800121dd00561c2804f03f21a941bf8057294205f470081bd037205540158807002e42a4034801480af02540278ee713320e1400b84d5050200ac01440438086589a013c057004d006600c81ea80cf1aa40134065857a221a031c2bd0745017e00c8e1280bb3e84013405ba0e6009a02cc0191b9d0156164802680a300646e1404f8032372a025c0191a99011e00c8dbe80830064678403f841a009a01cc203001500d664688ea803f006400f815a8033003400c8e8d05f200fa00cc019000a01040064019801a00d400c81e924ce00e470a4041803207a40994035806a003400c8041000a06ca020c041006b008c0238005006a088c006801903d23b9c3848469296d00d60118047000a00d4006803f060e337c02381390b5200241a6800d007e0c1c04280050096088c7e5404b9a923e74231840b1f69011e006801912e500fe00c8e78807701341bd401980560062003c0070c5a02f200cc03b008e00140068019007d011e00680191d420c64774403b803207a40068047001a006401a81e904b600ec4838675220a4d5c8c485a702e204dc8d640498ea20aea023c049120d006600c81970336013a01bc6ef00ce13dc6f688b4803300dc0238039009600649ba8765005900660258037008e00e433a8035009a530c1cf88cf003242a48e0404d866e00b2025c03703d2011c01c803504aa259c03581e9007200d412a9377003224f433a91c10cfe42a2023c037008e012601a81e9004a08a446a85b900063efa023c0370cea07a401a825b00064412021c8c9022900de01b802300a900de01b800d04463b9c17e808c806f)) (q (ReplayFast.packedGroup 4 0x4ce417f896b0926007451a890d078e0292001c001023e01ba000c00500e6002c0028011221a001c00182ab0b7a00040448095001e00f4015801317be009c0df80648023002c044800d001e00140038003012a415c00885b90c6a009400a8ff9119a441200ac007008d00460038005012a01b4094801100920942009c0071d19003e005804f012a000403f400b801a0014003800b001e001400380030b7a0aac0028007000600ac04a81e500ad002e0068005000e000c005860300264dd4b1c4013801a0014003800e8017001400380030072011a003c0050066013a002c095002600ac0038089000a005437790a121ce4a1400580a126663e4c00c8017114a22d498380608033004c00380050dde002c99980150056439c04491c701420494af7942f0272025474687a3018a01547f3805e8017001c002801509b2004c00380050dde13f434d849b00560054873940901120254005801724ee10942f2859f0032018c178826f006d0066033805d0706016a005c02b012a007a002c0070056004c04a80050016006496080210036005c8c580432ade1d2c070804480370254089819b003d00660038021012a00ac14080130016089c26a8ee70032005c016918a803301442348d068017004c003800527be02240158095004a006c1bd887d084a) (q (ReplayFast.packedGroup 2 0xc0008286801300040fe4007800207ea002c0010fc1000e0008003000a56dc02740058002013c0298003044601c47728001001a000c1118ee70b46013c0298017001235c401880288007000400480030c0a1d9a001ce8d0002003401782050012059469293f300061bbc191803f021a1924027801700a6) (ReplayFast.packedGroup 0 0xd0006013c00380091dd200146b8830900020dec0268e788003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32575 : (runProg 6 (evenMask 217) (s32575,get4 s32575 0) p32575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h78 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have good : Claims4 f s32575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z914 u90 90),Z4885,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1797 100),(R Z5562 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2688,Z7256,Z2688,Z2688⟩⟩,⟨⟨Z158,Z4030,Z158,Z158⟩,⟨Z1076,(R (R Z5008 u76 76) u96 96),Z1076,Z1076⟩,⟨Z2010,(R (R Z5752 u96 96) u126 126),Z2010,Z2010⟩,⟨Z2961,(R (R Z7501 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4377 u90 90) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1294,Z5296,Z1294,Z1294⟩,⟨(R Z2183 u108 108),(R (R Z6946 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4739 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5437,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z7100,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z7754 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,(R Z4924 u76 76),Z966,Z966⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5581 u90 90) u120 120),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2745 113),Z7291,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4080 u76 76) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,(R (R Z5053 u76 76) u126 126),Z1109,Z1109⟩,⟨(R u38 Z2044 38),(R Z5849 u126 126),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4420 u90 90) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,Z5320,Z1311,Z1311⟩,⟨Z2300,Z6980,Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7629,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4781 u120 120),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1481,(R Z5460 u96 96),Z1481,Z1481⟩,⟨Z2541,Z7161,Z2541,Z2541⟩,⟨Z3521,(R (R Z7798 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,(R (R Z4951 u76 76) u126 126),Z1000,Z1000⟩,⟨(R Z1922 u102 102),(R (R Z5660 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z7359,Z2806,Z2806⟩⟩,⟨⟨Z276,Z4246,Z276,Z276⟩,⟨Z1142,Z5220,Z1142,Z1142⟩,⟨Z2113,(R (R Z6759 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4534 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1381,(R Z5362 u126 126),Z1381,Z1381⟩,⟨Z2348,Z7020,Z2348,Z2348⟩,⟨(R u63 Z3270 63),Z7669,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4810 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1507,(R Z5498 u126 126),Z1507,Z1507⟩,⟨(R u113 Z2573 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R (R Z7843 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R (R Z4974 u76 76) u90 90),Z1048,Z1048⟩,⟨(R u38 Z1939 38),(R Z5733 u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2883 u24 24),(R (R Z7418 u44 44) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4310 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z5251,Z1259,Z1259⟩,⟨Z2146,(R (R Z6813 u44 44) u108 108),Z2146,Z2146⟩,⟨Z3108,(R (R Z7556 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z586,Z4668,Z586,Z586⟩,⟨Z1404,(R Z5412 u120 120),Z1404,Z1404⟩,⟨Z2454,Z7065,Z2454,Z2454⟩,⟨Z3341,Z7717,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4848 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5520 u90 90) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z7223,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z4893 u126 126),Z940,Z940⟩,⟨Z1817,(R Z5567 u90 90),Z1817,Z1817⟩,⟨Z2700,Z7268,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z174 100),Z4042,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1084,(R Z5032 u76 76),Z1084,Z1084⟩,⟨(R Z2024 u111 111),(R Z5822 u126 126),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2972,(R (R Z7505 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨Z390,(R Z4392 u90 90),Z390,Z390⟩,⟨Z1298,(R Z5302 u126 126),Z1298,Z1298⟩,⟨(R Z2188 u108 108),(R (R Z6951 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3186,(R (R Z7592 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u78 Z707 78),(R Z4745 u76 76),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1452,(R Z5443 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7761 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,(R (R Z4934 u76 76) u120 120),Z972,Z972⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R (R Z5585 u90 90) u120 120) u126 126),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u38 Z2756 38),(R (R Z7308 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,Z5193,Z1119,Z1119⟩,⟨(R u100 Z2061 100),(R Z5863 u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7521 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4454,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5329 u90 90) u96 96),Z1350,Z1350⟩,⟨(R Z2318 u47 47),Z6990,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3249 127),Z7639,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4785 u90 90),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1492,Z5481,Z1492,Z1492⟩,⟨(R u49 Z2545 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3531,(R (R Z7810 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1010,(R Z4958 u76 76),Z1010,Z1010⟩,⟨(R u38 Z1927 38),(R Z5692 u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2815 63),(R (R Z7391 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4258 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1167,(R (R Z5224 u90 90) u96 96),Z1167,Z1167⟩,⟨Z2122,(R (R Z6793 u24 24) u88 88),Z2122,Z2122⟩,⟨Z3068,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4542 u96 96) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1392 u95 95),(R Z5371 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2353 38),(R (R Z7030 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3274 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4814 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1515,(R Z5503 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2577 113),(R (R Z7208 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3614,(R (R Z7847 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1053,Z1053⟩,⟨(R u38 Z1943 38),(R (R Z5737 u96 96) u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2920 49),Z7461,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4326 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R Z5264 u96 96),Z1277,Z1277⟩,⟨Z2156,(R (R Z6869 u44 44) u108 108),Z2156,Z2156⟩,⟨(R Z3118 u108 108),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z618,(R Z4698 u120 120),Z618,Z618⟩,⟨Z1408,(R (R Z5416 u120 120) u126 126),Z1408,Z1408⟩,⟨(R Z2478 u47 47),(R (R Z7084 u24 24) u88 88),(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨Z3359,(R (R Z7725 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z4854 u96 96),Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R Z7233 u44 44) u108 108),Z2647,Z2647⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z4899,Z950,Z950⟩,⟨(R u100 Z1850 100),(R (R Z5571 u90 90) u126 126),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2727 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4056 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1094,(R Z5038 u76 76),Z1094,Z1094⟩,⟨(R Z2029 u111 111),(R Z5835 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2983,(R (R Z7509 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z400 u88 88),(R Z4406 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1302,(R Z5307 u120 120),Z1302,Z1302⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6956 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3197,(R (R Z7607 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z711 78),(R Z4749 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1465,Z5450,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7765,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R Z4938 u76 76) u90 90),Z979,Z979⟩,⟨Z1885,(R Z5604 u96 96),Z1885,Z1885⟩,⟨(R u38 Z2769 38),(R (R Z7313 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z239 65),Z4206,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1123 u88 88),Z5200,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5872 u120 120) u126 126),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z3030 63),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4482,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R (R Z5337 u90 90) u120 120),Z1357,Z1357⟩,⟨Z2329,Z6997,Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z7645,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4798 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1496 u95 95),Z5488,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7183 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R (R Z7823 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1017 u88 88),(R (R Z4963 u76 76) u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z5706 u120 120) u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R (R Z7401 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4270 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5232 u90 90) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2134,(R (R Z6797 u24 24) u88 88),Z2134,Z2134⟩,⟨Z3086,(R (R Z7545 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4550 u96 96) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R Z5396 u126 126),Z1396,Z1396⟩,⟨Z2360,Z7042,Z2360,Z2360⟩,⟨Z3318,Z7684,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4822 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z5507 u120 120) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2598 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R (R Z4988 u76 76) u120 120),Z1063,Z1063⟩,⟨Z1977,(R (R Z5744 u96 96) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4343,Z349,Z349⟩,⟨(R Z1285 u90 90),Z5285,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2169,(R (R Z6903 u24 24) u88 88),Z2169,Z2169⟩,⟨(R Z3122 u108 108),(R (R Z7564 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4720 u126 126),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1412,(R (R Z5420 u90 90) u96 96),Z1412,Z1412⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3395,Z7741,Z3395,Z3395⟩⟩,⟨⟨Z887,(R (R Z4858 u96 96) u126 126),Z887,Z887⟩,⟨(R u100 Z1752 100),(R (R Z5535 u90 90) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2670 u36 36),(R (R Z7243 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z4903 u126 126),Z961,Z961⟩,⟨(R u100 Z1857 100),(R Z5577 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2738 113),(R (R Z7286 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4066 u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),(R Z5047 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2034 38),Z5841,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2990,(R (R Z7513 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z404 u88 88),(R Z4416 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1306,(R (R Z5311 u120 120) u126 126),Z1306,Z1306⟩,⟨(R (R Z2238 u108 108) u111 111),Z6963,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3201,(R (R Z7623 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z715 78),(R Z4773 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1471 u31 31),(R Z5456 u96 96),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2536 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3501,(R (R Z7782 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z4945 u76 76),Z986,Z986⟩,⟨Z1917,(R Z5635 u120 120),Z1917,Z1917⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7318 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z260 38),Z4237,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1127,(R Z5205 u120 120),Z1127,Z1127⟩,⟨Z2102,(R (R Z6743 u44 44) u108 108),Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4524 u96 96),Z459,Z459⟩,⟨Z1370,Z5345,Z1370,Z1370⟩,⟨(R Z2343 u111 111),Z7012,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3266 63),Z7660,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4805,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1501,Z5492,Z1501,Z1501⟩,⟨(R u113 Z2569 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,(R (R Z7833 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1021 u88 88),(R (R Z4967 u76 76) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1935 38),(R (R Z5729 u96 96) u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2860,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z4296,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1181 u95 95),Z5240,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2142,(R (R Z6802 u24 24) u88 88),Z2142,Z2142⟩,⟨(R Z3096 u44 44),(R (R Z7549 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4638 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1400,(R Z5402 u126 126),Z1400,Z1400⟩,⟨(R u78 Z2378 78),(R (R Z7048 u44 44) u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3324,Z7695,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5514 u90 90),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2623 113),Z7217,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩⟩,⟨⟨⟨Z146,(R Z4008 u96 96),Z146,Z146⟩,⟨Z1071,(R (R Z5001 u76 76) u126 126),Z1071,Z1071⟩,⟨Z2004,(R Z5748 u96 96),Z2004,Z2004⟩,⟨(R u113 Z2953 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R Z4358 u120 120),Z375,Z375⟩,⟨Z1290,(R Z5291 u126 126),Z1290,Z1290⟩,⟨Z2179,Z6913,Z2179,Z2179⟩,⟨(R u63 Z3128 63),Z7571,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4735 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1429,(R Z5429 u90 90),Z1429,Z1429⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z7094 u24 24) u88 88),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3417,Z7746,Z3417,Z3417⟩⟩,⟨⟨Z903,(R Z4880 u120 120),Z903,Z903⟩,⟨Z1782,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1782,Z1782⟩,⟨(R u100 Z2681 100),(R (R Z7252 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z4886 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1798 100),(R (R Z5563 u90 90) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2689 100),Z7264,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z164 u36 36),Z4032,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1081,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1081,Z1081⟩,⟨Z2013,Z5819,Z2013,Z2013⟩,⟨Z2965,(R (R Z7502 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z380,(R (R Z4378 u90 90) u96 96),Z380,Z380⟩,⟨Z1295,(R Z5297 u126 126),Z1295,Z1295⟩,⟨(R Z2184 u108 108),(R (R Z6947 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3165 127),Z7584,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4740 u76 76) u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5439,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7755,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R (R Z4926 u76 76) u96 96),Z967,Z967⟩,⟨(R u100 Z1867 100),(R Z5582 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2750,Z7292,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),(R Z4106 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R (R Z5054 u76 76) u120 120),Z1110,Z1110⟩,⟨(R u38 Z2045 38),(R Z5850 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7518 u24 24) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4426 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5326 u126 126),Z1341,Z1341⟩,⟨Z2303,Z6982,Z2303,Z2303⟩,⟨(R u63 Z3241 63),Z7631,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z720 78),Z4782,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1482,(R (R Z5461 u96 96) u120 120),Z1482,Z1482⟩,⟨(R u49 Z2542 49),Z7162,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3522,Z7799,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z4952 u76 76) u90 90),Z1004,Z1004⟩,⟨Z1923,(R (R Z5662 u96 96) u126 126),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R Z7365 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u78 Z281 78),Z4248,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5221 u126 126),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2115,Z6763,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4536 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1388 u95 95),(R Z5366 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,(R (R Z7022 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u63 Z3271 63),Z7671,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4811,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1509,Z5499,Z1509,Z1509⟩,⟨(R u113 Z2574 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3595,(R (R Z7844 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1049,(R (R Z4975 u76 76) u90 90),Z1049,Z1049⟩,⟨(R u38 Z1940 38),(R Z5734 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2884 u24 24),Z7427,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4314 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,Z5254,Z1260,Z1260⟩,⟨Z2153,Z6817,Z2153,Z2153⟩,⟨Z3110,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z587 u44 44),(R Z4672 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1405,Z5413,Z1405,Z1405⟩,⟨(R (R Z2475 u44 44) u47 47),(R (R Z7068 u24 24) u88 88),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,⟨Z3351,(R (R Z7718 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4851 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5521 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z7226,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4894,Z941,Z941⟩,⟨(R u100 Z1845 100),(R Z5568 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2706 49),(R (R Z7273 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4046 u126 126),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1085,(R (R Z5033 u76 76) u120 120),Z1085,Z1085⟩,⟨(R Z2025 u111 111),Z5828,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2977,(R (R Z7506 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z392,(R Z4394 u90 90),Z392,Z392⟩,⟨Z1299,Z5303,Z1299,Z1299⟩,⟨Z2189,(R (R Z6952 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3194,Z7596,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z708 78),(R Z4746 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1455,Z5446,Z1455,Z1455⟩,⟨(R u113 Z2529 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7762 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨Z973,(R Z4935 u76 76),Z973,Z973⟩,⟨Z1871,(R (R Z5586 u90 90) u126 126),Z1871,Z1871⟩,⟨Z2764,(R (R Z7309 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z4190,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,(R Z5194 u90 90),Z1120,Z1120⟩,⟨(R u100 Z2063 100),(R (R Z5867 u120 120) u126 126),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3018,(R (R Z7522 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4458 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R Z5332 u90 90),Z1351,Z1351⟩,⟨(R Z2319 u47 47),Z6993,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3250 127),Z7641,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4788 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1493,Z5484,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R (R Z7811 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1011,(R Z4959 u76 76),Z1011,Z1011⟩,⟨(R u38 Z1928 38),Z5698,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2826 63),(R (R Z7398 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4260 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1168,(R Z5228 u90 90),Z1168,Z1168⟩,⟨Z2130,(R (R Z6794 u24 24) u88 88),Z2130,Z2130⟩,⟨Z3071,(R (R Z7542 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4544 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1393 u95 95),(R (R Z5372 u96 96) u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2354,Z7032,Z2354,Z2354⟩,⟨(R u127 Z3296 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4815 u90 90) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1518,Z5504,Z1518,Z1518⟩,⟨Z2593,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z2593,Z2593⟩,⟨Z3615,(R (R Z7848 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R (R Z4980 u76 76) u96 96),Z1057,Z1057⟩,⟨(R u38 Z1944 38),(R (R Z5740 u96 96) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2921 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4328 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R (R Z5265 u96 96) u120 120),Z1280,Z1280⟩,⟨(R Z2162 u44 44),(R (R Z6876 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3119,(R (R Z7561 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R Z4708 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1409,(R Z5417 u126 126),Z1409,Z1409⟩,⟨(R (R Z2479 u44 44) u47 47),(R (R Z7085 u24 24) u88 88),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨Z3375,(R (R Z7726 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z875,(R Z4855 u96 96),Z875,Z875⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z7237,Z2652,Z2652⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R Z4900 u126 126),Z951,Z951⟩,⟨(R u100 Z1851 100),(R (R Z5574 u90 90) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2731 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4058 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1095,(R (R Z5039 u76 76) u120 120),Z1095,Z1095⟩,⟨Z2030,(R (R Z5836 u120 120) u126 126),Z2030,Z2030⟩,⟨Z2984,(R (R Z7510 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z401,(R Z4408 u90 90),Z401,Z401⟩,⟨Z1303,Z5308,Z1303,Z1303⟩,⟨Z2229,(R (R Z6957 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3198,(R (R Z7613 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4750 u76 76) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1468 u31 31),(R Z5451 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2533 113),Z7133,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7766,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z4939 u76 76),Z980,Z980⟩,⟨Z1897,(R (R Z5605 u96 96) u120 120),Z1897,Z1897⟩,⟨(R u38 Z2773 38),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z244,(R Z4210 u96 96),Z244,Z244⟩,⟨(R Z1124 u88 88),Z5201,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4498,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),(R Z5338 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2330,Z6999,Z2330,Z2330⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7647 u44 44) u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4799 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1497 u95 95),Z5489,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2550 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R (R Z7825 u44 44) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1018 u88 88),(R Z4964 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1932 38),(R Z5725 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R (R Z7402 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4272 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5233 u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2135,(R (R Z6798 u24 24) u88 88),Z2135,Z2135⟩,⟨(R Z3092 u44 44),(R (R Z7546 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4552 u96 96) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1397,Z5399,Z1397,Z1397⟩,⟨(R u38 Z2362 38),Z7043,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3319,Z7687,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4823 u90 90) u120 120),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5508 u126 126),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R Z4989 u76 76),Z1064,Z1064⟩,⟨Z1978,(R Z5745 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4353,Z353,Z353⟩,⟨(R Z1286 u90 90),Z5288,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2170,Z6907,Z2170,Z2170⟩,⟨(R Z3123 u108 108),(R (R Z7565 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4722 u120 120),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1413,(R Z5424 u90 90),Z1413,Z1413⟩,⟨(R (R Z2502 u108 108) u111 111),(R (R Z7091 u24 24) u88 88),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3397,(R (R Z7743 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z888,Z4876,Z888,Z888⟩,⟨(R u100 Z1753 100),(R (R Z5536 u90 90) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2671 u36 36),Z7244,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R Z4921 u76 76),Z962,Z962⟩,⟨(R u100 Z1860 100),(R (R Z5578 u90 90) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),Z7288,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4070 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1102 u24 24),(R (R Z5050 u76 76) u126 126),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2038,(R Z5844 u120 120),Z2038,Z2038⟩,⟨Z2994,(R (R Z7514 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4417 u90 90) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1307,(R Z5312 u126 126),Z1307,Z1307⟩,⟨(R (R Z2240 u108 108) u111 111),Z6972,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3203,(R (R Z7624 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z716 78),Z4776,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1478,(R Z5457 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z7157,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R Z7789 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z4948 u76 76),Z990,Z990⟩,⟨(R Z1918 u102 102),(R Z5652 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z7319 u24 24) u88 88),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u38 Z263 38),Z4238,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1128 u88 88),(R Z5207 u126 126),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2108,Z6747,Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z475,(R Z4528 u96 96),Z475,Z475⟩,⟨Z1371,(R Z5349 u120 120),Z1371,Z1371⟩,⟨(R Z2344 u111 111),Z7014,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3267 63),Z7663,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4806,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1502,(R Z5493 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2570 113),Z7198,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3575,(R (R Z7835 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1022 u88 88),(R (R (R Z4968 u76 76) u90 90) u96 96),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z1936 38),(R Z5730 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2871,(R (R Z7407 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z318 15),Z4298,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R Z5244 u120 120),Z1235,Z1235⟩,⟨Z2143,(R (R Z6803 u24 24) u88 88),Z2143,Z2143⟩,⟨Z3099,(R (R Z7550 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z562 u76 76),(R Z4646 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1401,(R Z5405 u120 120),Z1401,Z1401⟩,⟨(R u78 Z2381 78),Z7052,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3325,(R (R Z7707 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5517 u90 90),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2624 113),Z7218,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3639⟩⟩,⟨⟨⟨Z147,Z4018,Z147,Z147⟩,⟨Z1072,(R (R Z5004 u76 76) u96 96),Z1072,Z1072⟩,⟨Z2006,(R (R Z5749 u96 96) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4362,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1291,Z5292,Z1291,Z1291⟩,⟨Z2180,Z6915,Z2180,Z2180⟩,⟨(R u63 Z3140 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4736 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5430 u90 90) u126 126),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z7096,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7749 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R Z911 u90 90),Z4881,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1788 u36 36),(R (R Z5540 u90 90) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2682,Z7253,Z2682,Z2682⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨(R u100 Z1799 100),(R Z5564 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2693 100),Z7265,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z165 u36 36),Z4034,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1082,(R (R Z5010 u76 76) u96 96),Z1082,Z1082⟩,⟨Z2015,(R Z5820 u120 120),Z2015,Z2015⟩,⟨Z2968,(R (R Z7503 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z383,(R (R Z4379 u90 90) u96 96),Z383,Z383⟩,⟨Z1296,Z5299,Z1296,Z1296⟩,⟨(R Z2185 u108 108),(R (R Z6948 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3166 127),Z7587,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4743 u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5440 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z7106,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z4930 u76 76),Z969,Z969⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5583 u90 90) u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2753,(R (R Z7293 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4110 u76 76) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R (R Z5055 u76 76) u120 120) u126 126),Z1111,Z1111⟩,⟨(R u38 Z2046 38),(R (R Z5851 u120 120) u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3015 u90 90),(R (R Z7519 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4428 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5327 u90 90),Z1343,Z1343⟩,⟨Z2304,Z6984,Z2304,Z2304⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7636,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4783 u126 126),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1490,(R Z5462 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,Z7801,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R Z4954 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1925 38),Z5689,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2811 63),(R (R Z7383 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4250 u126 126),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5222 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2116,(R (R Z6765 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4538 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),(R Z5369 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2350 38),(R (R Z7027 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3272 63),Z7672,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R Z4812 u126 126),Z758,Z758⟩,⟨Z1511,(R Z5500 u120 120),Z1511,Z1511⟩,⟨(R u113 Z2575 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3602,(R (R Z7845 u44 44) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1051,Z1051⟩,⟨(R u38 Z1941 38),(R (R Z5735 u96 96) u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2885 u24 24),Z7445,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4316 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R Z5260 u96 96),Z1273,Z1273⟩,⟨Z2154,(R (R Z6824 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3112,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z588 u44 44),(R Z4682 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1406,(R Z5414 u126 126),Z1406,Z1406⟩,⟨(R (R Z2476 u44 44) u47 47),(R (R Z7082 u24 24) u88 88),(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,⟨Z3352,(R (R Z7723 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4852 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z7227,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R Z4897 u126 126),Z948,Z948⟩,⟨(R u100 Z1847 100),(R (R Z5569 u90 90) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2707 49),Z7274,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,(R Z4048 u126 126),Z179,Z179⟩,⟨Z1086,(R Z5034 u76 76),Z1086,Z1086⟩,⟨(R Z2027 u111 111),(R Z5832 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2978,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z394,(R Z4396 u90 90),Z394,Z394⟩,⟨Z1300,(R Z5304 u120 120),Z1300,Z1300⟩,⟨Z2203,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2203,Z2203⟩,⟨Z3195,(R (R Z7600 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u78 Z709 78),(R Z4747 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1456,Z5448,Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z7127,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7763,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R (R Z4936 u76 76) u126 126),Z974,Z974⟩,⟨(R u38 Z1873 38),(R Z5601 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),(R (R Z7310 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4198 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1121,Z5195,Z1121,Z1121⟩,⟨Z2065,(R Z5869 u120 120),Z2065,Z2065⟩,⟨(R u63 Z3024 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5333 u90 90),Z1355,Z1355⟩,⟨Z2326,Z6994,Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z7642,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4795,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1494 u95 95),Z5486,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),Z7169,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,Z7813,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1012,(R Z4961 u76 76),Z1012,Z1012⟩,⟨(R u38 Z1929 38),(R Z5702 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R (R Z7399 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4262,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1171,(R Z5229 u90 90),Z1171,Z1171⟩,⟨Z2131,(R (R Z6795 u24 24) u88 88),Z2131,Z2131⟩,⟨Z3073,(R (R Z7543 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),(R Z4546 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R (R Z7039 u24 24) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7681 u44 44) u108 108),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4818 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1525 u14 14),(R Z5505 u126 126),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2594,(R (R Z7211 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3616,Z7851,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,(R Z4984 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1948 38),(R (R Z5742 u96 96) u126 126),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2932 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4341,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z5266 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,(R (R Z6887 u24 24) u88 88),Z2167,Z2167⟩,⟨(R Z3120 u108 108),(R (R Z7562 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4710 u120 120),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1410,(R Z5418 u90 90),Z1410,Z1410⟩,⟨Z2494,(R (R Z7087 u24 24) u88 88),Z2494,Z2494⟩,⟨Z3392,Z7729,Z3392,Z3392⟩⟩,⟨⟨Z885,(R (R Z4856 u96 96) u120 120),Z885,Z885⟩,⟨Z1712,(R (R Z5531 u90 90) u126 126),Z1712,Z1712⟩,⟨Z2658,Z7240,Z2658,Z2658⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,(R Z4901 u120 120),Z952,Z952⟩,⟨(R u100 Z1854 100),(R Z5575 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),(R (R Z7284 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4060 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1096,(R Z5040 u76 76),Z1096,Z1096⟩,⟨(R u38 Z2032 38),(R Z5837 u126 126),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2986,(R (R Z7511 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4410 u90 90) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1304,(R Z5309 u126 126),Z1304,Z1304⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6958 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3199,Z7617,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z713 78),(R Z4770 u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1469 u31 31),Z5452,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2534 113),Z7136,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7767,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R Z4941 u76 76) u96 96),Z984,Z984⟩,⟨Z1911,(R Z5606 u96 96),Z1911,Z1911⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z7316 u24 24) u88 88),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z247,(R Z4212 u96 96),Z247,Z247⟩,⟨(R Z1125 u88 88),Z5203,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2084,(R (R Z6734 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4502 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),(R (R Z5339 u90 90) u126 126),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2338,Z7009,Z2338,Z2338⟩,⟨Z3264,Z7648,Z3264,Z3264⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4801,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1499 u95 95),Z5490,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2551 49),Z7194,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R (R Z7826 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨(R Z1019 u88 88),(R (R Z4965 u76 76) u126 126),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z1933 38),(R Z5727 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4282,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5234 u90 90) u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2136,(R (R Z6799 u24 24) u88 88),Z2136,Z2136⟩,⟨Z3093,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4630,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1398,(R Z5400 u120 120),Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z7044,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,Z7689,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4824 u90 90),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5509 u90 90),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u113 Z2621 113),Z7215,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1069,(R (R Z4990 u76 76) u126 126),Z1069,Z1069⟩,⟨(R Z2001 u47 47),(R (R Z5746 u96 96) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2947 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z360,Z4354,Z360,Z360⟩,⟨Z1287,(R Z5289 u120 120),Z1287,Z1287⟩,⟨Z2171,Z6909,Z2171,Z2171⟩,⟨Z3124,(R (R Z7566 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4726 u120 120) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,(R Z5427 u90 90),Z1414,Z1414⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7092 u24 24) u88 88),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3399,Z7744,Z3399,Z3399⟩⟩,⟨⟨Z889,Z4878,Z889,Z889⟩,⟨(R Z1763 u102 102),(R (R Z5537 u90 90) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2672 u36 36),Z7247,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z4922 u76 76),Z964,Z964⟩,⟨(R u100 Z1863 100),(R Z5579 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2743 113),Z7289,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4077 u76 76) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1107,(R (R Z5051 u76 76) u120 120),Z1107,Z1107⟩,⟨Z2039,(R Z5847 u120 120),Z2039,Z2039⟩,⟨Z3005,(R (R Z7515 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z406,(R (R Z4418 u90 90) u126 126),Z406,Z406⟩,⟨Z1308,(R Z5313 u90 90),Z1308,Z1308⟩,⟨(R Z2241 u111 111),Z6974,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4777,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1479,(R Z5458 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R (R Z7790 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R (R Z4949 u76 76) u120 120),Z998,Z998⟩,⟨(R Z1919 u102 102),(R Z5656 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7338 u44 44) u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4239,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1129,(R Z5208 u90 90),Z1129,Z1129⟩,⟨Z2110,(R (R Z6750 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4530 u96 96),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1375,(R Z5352 u96 96),Z1375,Z1375⟩,⟨(R Z2345 u111 111),(R (R Z7017 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3268 63),Z7665,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4808,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1504,Z5495,Z1504,Z1504⟩,⟨(R u113 Z2571 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3579,(R (R Z7836 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4971 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1937 38),(R (R Z5731 u96 96) u126 126),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2881 u24 24),(R (R Z7409 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4300,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1236,Z5245,Z1236,Z1236⟩,⟨Z2144,(R (R Z6804 u24 24) u88 88),Z2144,Z2144⟩,⟨Z3101,(R (R Z7551 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z573,Z4652,Z573,Z573⟩,⟨Z1402,(R Z5409 u120 120),Z1402,Z1402⟩,⟨(R u78 Z2387 78),(R (R Z7054 u24 24) u88 88),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3327,Z7710,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4838 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5518 u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z7220,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩⟩,⟨⟨⟨Z152,Z4022,Z152,Z152⟩,⟨Z1074,(R (R Z5005 u76 76) u96 96),Z1074,Z1074⟩,⟨Z2007,(R (R Z5750 u96 96) u120 120),Z2007,Z2007⟩,⟨(R u113 Z2956 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4366 u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1292,Z5294,Z1292,Z1292⟩,⟨Z2181,(R (R Z6918 u24 24) u88 88),Z2181,Z2181⟩,⟨(R u127 Z3162 127),Z7577,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4737 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5432 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z7097,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7750,Z3420,Z3420⟩⟩,⟨⟨(R Z912 u90 90),(R Z4882 u126 126),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1789 u36 36),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),Z7254,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z4888 u126 126),Z922,Z922⟩,⟨(R u100 Z1800 100),(R (R Z5565 u90 90) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2695 u120 120),(R (R Z7267 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z173,(R Z4038 u120 120),Z173,Z173⟩,⟨Z1083,(R (R (R Z5011 u76 76) u96 96) u126 126),Z1083,Z1083⟩,⟨Z2016,Z5821,Z2016,Z2016⟩,⟨Z2969,(R (R Z7504 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z386,(R (R Z4380 u90 90) u96 96),Z386,Z386⟩,⟨Z1297,(R Z5300 u120 120),Z1297,Z1297⟩,⟨(R Z2186 u108 108),(R (R Z6949 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3175 u126 126),Z7589,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4744 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1447,(R Z5442 u126 126),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z7107,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R (R Z7759 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z4933 u76 76),Z970,Z970⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5584 u90 90) u120 120),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2755,(R (R Z7307 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),(R Z4114 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R (R Z5056 u76 76) u126 126),Z1112,Z1112⟩,⟨Z2050,(R (R Z5861 u120 120) u126 126),Z2050,Z2050⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z7520 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4438,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,(R Z5328 u90 90),Z1349,Z1349⟩,⟨(R Z2316 u47 47),(R (R Z6987 u44 44) u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3248 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z722 78),Z4784,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1491,(R (R Z5463 u96 96) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,(R (R Z7808 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z4955 u76 76) u96 96),Z1006,Z1006⟩,⟨(R u38 Z1926 38),(R Z5690 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z7385,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z285,Z4254,Z285,Z285⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5223 u90 90),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2121,(R (R Z6774 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4540 u96 96),Z512,Z512⟩,⟨(R Z1390 u95 95),(R (R Z5370 u96 96) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2351,(R (R Z7029 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4813 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1513,(R Z5502 u126 126),Z1513,Z1513⟩,⟨(R u113 Z2576 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3613,(R (R Z7846 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,(R (R Z4977 u76 76) u90 90),Z1052,Z1052⟩,⟨(R u38 Z1942 38),(R Z5736 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2912,(R (R Z7448 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z4322,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R Z5261 u96 96),Z1274,Z1274⟩,⟨Z2155,(R (R Z6843 u44 44) u108 108),Z2155,Z2155⟩,⟨Z3115,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z590 u44 44),Z4696,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1407,(R Z5415 u120 120),Z1407,Z1407⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7083 u24 24) u88 88),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3357,(R (R Z7724 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7231,Z2645,Z2645⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z949,(R Z4898 u120 120),Z949,Z949⟩,⟨(R u100 Z1848 100),(R Z5570 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z7277,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4054 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1093,(R (R Z5035 u76 76) u126 126),Z1093,Z1093⟩,⟨(R Z2028 u111 111),(R Z5834 u126 126),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2981,(R (R Z7508 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z397,(R Z4404 u90 90),Z397,Z397⟩,⟨Z1301,(R Z5306 u126 126),Z1301,Z1301⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6955 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3196,Z7604,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4748 u76 76) u120 120),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1464,Z5449,Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z7131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7764,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z4937 u76 76),Z978,Z978⟩,⟨(R u38 Z1880 38),(R Z5602 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2768,(R (R Z7312 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z4202,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1122,(R Z5197 u96 96),Z1122,Z1122⟩,⟨(R u100 Z2074 100),(R (R Z5870 u120 120) u126 126),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3025 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4472 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5336 u90 90),Z1356,Z1356⟩,⟨Z2327,(R (R Z6996 u44 44) u108 108),Z2327,Z2327⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1495 u95 95),(R Z5487 u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2548 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3543,(R (R Z7818 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R Z4962 u76 76),Z1016,Z1016⟩,⟨(R u38 Z1930 38),(R Z5704 u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R (R Z7400 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨Z1174,(R Z5231 u90 90),Z1174,Z1174⟩,⟨Z2133,(R (R Z6796 u24 24) u88 88),Z2133,Z2133⟩,⟨Z3080,(R (R Z7544 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5394 u120 120),Z1395,Z1395⟩,⟨(R u38 Z2359 38),Z7040,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3317,Z7683,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R Z4819 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u78 Z1534 78),(R Z5506 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u49 Z2597 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1059,(R Z4987 u76 76),Z1059,Z1059⟩,⟨(R u38 Z1950 38),(R Z5743 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2940 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4342,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R (R Z5267 u96 96) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2168,(R (R Z6896 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z3121 u108 108),(R (R Z7563 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4718 u126 126),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1411,(R Z5419 u90 90),Z1411,Z1411⟩,⟨Z2495,(R (R Z7088 u24 24) u88 88),Z2495,Z2495⟩,⟨Z3394,(R (R Z7736 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z886,(R Z4857 u96 96),Z886,Z886⟩,⟨(R Z1736 u36 36),(R (R Z5534 u90 90) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,Z7241,Z2665,Z2665⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z4902 u120 120) u126 126),Z960,Z960⟩,⟨(R u100 Z1856 100),(R (R Z5576 u90 90) u126 126),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2733 113),(R (R Z7285 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,(R Z4062 u76 76),Z194,Z194⟩,⟨(R Z1099 u24 24),(R (R Z5041 u76 76) u126 126),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u38 Z2033 38),(R Z5840 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2989,(R (R Z7512 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z403 u88 88),(R Z4414 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1305,(R Z5310 u120 120),Z1305,Z1305⟩,⟨(R (R Z2237 u108 108) u111 111),Z6961,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3200,(R (R Z7618 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z714 78),Z4772,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1470 u31 31),(R Z5453 u126 126),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2535 113),Z7144,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,Z7768,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R Z4944 u76 76),Z985,Z985⟩,⟨Z1912,(R (R Z5607 u96 96) u126 126),Z1912,Z1912⟩,⟨(R (R Z2801 u120 120) u126 126),(R (R Z7317 u24 24) u88 88),(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R u38 Z251 38),Z4230,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1126 u88 88),Z5204,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2099,Z6735,Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,(R Z4522 u96 96),Z455,Z455⟩,⟨Z1369,(R Z5341 u96 96),Z1369,Z1369⟩,⟨(R Z2342 u111 111),(R (R Z7011 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3265 63),Z7650,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4802 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R Z5491 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2568 113),Z7195,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3566,Z7828,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1020,(R (R Z4966 u76 76) u90 90),Z1020,Z1020⟩,⟨(R u38 Z1934 38),(R Z5728 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2855 u120 120),(R (R Z7405 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z4294,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5236 u96 96),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2141,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R (R Z7548 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,Z5401,Z1399,Z1399⟩,⟨Z2375,Z7046,Z2375,Z2375⟩,⟨Z3323,(R (R Z7692 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4825 u90 90) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1629 u31 31),(R (R Z5510 u90 90) u96 96),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u113 Z2622 113),Z7216,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩⟩,⟨⟨⟨Z141,(R Z4006 u96 96),Z141,Z141⟩,⟨Z1070,(R (R Z4991 u76 76) u96 96),Z1070,Z1070⟩,⟨(R Z2002 u47 47),(R (R Z5747 u96 96) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2952 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4355,Z366,Z366⟩,⟨Z1289,Z5290,Z1289,Z1289⟩,⟨Z2172,(R (R Z6912 u44 44) u108 108),Z2172,Z2172⟩,⟨(R u63 Z3127 63),Z7567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4734 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1418,(R (R Z5428 u90 90) u120 120),Z1418,Z1418⟩,⟨(R Z2504 u111 111),(R (R Z7093 u24 24) u88 88),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3413,Z7745,Z3413,Z3413⟩⟩,⟨⟨Z902,Z4879,Z902,Z902⟩,⟨Z1765,(R (R Z5538 u90 90) u96 96),Z1765,Z1765⟩,⟨(R Z2673 u36 36),Z7249,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z965,(R (R Z4923 u76 76) u90 90),Z965,Z965⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5580 u90 90) u126 126),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2744 113),Z7290,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4078 u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1108,(R Z5052 u76 76),Z1108,Z1108⟩,⟨Z2040,Z5848,Z2040,Z2040⟩,⟨(R Z3012 u126 126),(R (R Z7516 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4419 u90 90) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,(R Z5316 u96 96),Z1309,Z1309⟩,⟨Z2295,Z6978,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z718 78),Z4780,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1480,(R Z5459 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2540 113),Z7159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,Z7792,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z4950 u76 76),Z999,Z999⟩,⟨(R Z1920 u102 102),(R Z5659 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z7357 u44 44) u108 108),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4242 u120 120),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨Z2112,Z6751,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4532 u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1376,Z5356,Z1376,Z1376⟩,⟨(R Z2347 u111 111),Z7018,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3269 63),(R (R Z7668 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4809,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1505,(R Z5496 u120 120),Z1505,Z1505⟩,⟨(R u113 Z2572 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3581,Z7839,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R (R Z4972 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u38 Z1938 38),(R Z5732 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2882 u24 24),(R (R Z7410 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4302 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1238,(R Z5247 u96 96),Z1238,Z1238⟩,⟨Z2145,(R (R Z6805 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3106,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z579,(R Z4662 u120 120),Z579,Z579⟩,⟨Z1403,(R Z5411 u126 126),Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z7063 u44 44) u108 108),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3335,(R (R Z7713 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4846 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7222 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩⟩,⟨⟨⟨Z153,Z4026,Z153,Z153⟩,⟨Z1075,(R (R Z5007 u76 76) u96 96),Z1075,Z1075⟩,⟨Z2009,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2009,Z2009⟩,⟨(R u113 Z2958 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4370 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1293,(R Z5295 u120 120),Z1293,Z1293⟩,⟨Z2182,(R (R Z6932 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u127 Z3163 127),Z7581,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4738 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5436,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2522 49),Z7098,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3434,Z7752,Z3434,Z3434⟩⟩,⟨⟨Z913,Z4884,Z913,Z913⟩,⟨(R u100 Z1796 100),(R Z5559 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2687 100),Z7255,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32575 ok32575)
