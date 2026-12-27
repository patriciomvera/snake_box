import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 981863889644388368) (lf 1237135) (lf 1237135)) (node (lf 15638012101) (lf 8043744296414825070664) (lf 15638012101) (lf 15638012101)) (node (lf 66527500509225) (lf 8707691942095406694412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061833) (lf 102265050841116) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026216531) (lf 1062972116733624328) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242032) (lf 8707854076080038838292) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9346855575561) (lf 1335363) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598262853778) (lf 900812291967615016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 945863680263340100) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 11408900138) (lf 8255332443) (lf 8255332443))) (node (node (lf 10330320810210796666888) (lf 107214061273134) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16912957596) (lf 16912449612) (lf 16912957596) (lf 16912957596)) (node (lf 1153045214564941984) (lf 8560036922513145774088) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105593) (lf 8560181070686570725444) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 1843361) (lf 85769423388696) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 1008926169741606988) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150634525732254580904) (lf 127552744914956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812293645844612) (lf 3473761) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936279962468516) (lf 900805692481929244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206034056162730178) (lf 1004411578487455764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980582643) (lf 97867541135396) (lf 16980582643) (lf 16980582643))) (node (node (lf 10805715081) (lf 10469269532) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 1008898683024703528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 14966931530) (lf 51133398294557) (lf 51133398294557)) (node (lf 1711438235534573660) (lf 909834881834975280) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 12550643867) (lf 1117009268907638868) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 120959835799626) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 15033171992) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468941) (lf 1135020364117442638) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 882786895388868628) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3342701) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578863022218) (lf 7896161312436369653788) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916693) (lf 945847187588923430) (lf 14295916693) (lf 14295916693)) (node (lf 7986896983) (lf 8117477209723059650596) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 109963377180726) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 15839518828) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980484317) (lf 1062977062656868400) (lf 16980484317) (lf 16980484317))) (node (node (lf 86322065875085) (lf 7822122127965194256400) (lf 86322065875085) (lf 86322065875085)) (node (lf 43435608825863) (lf 963865985285799982) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241477) (lf 6051198665889813790732) (lf 15638241477) (lf 15638241477)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 138546787221528) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714383) (lf 666607518017028104) (lf 16040714383) (lf 16040714383)) (node (lf 16913375460) (lf 107762072190996) (lf 16913375460) (lf 16913375460))) (node (node (lf 85771571798154) (lf 3219847) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688745) (lf 113260972589096) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917328870719638) (lf 122609640030256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259417144) (lf 97867675353126) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 13422395464) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794719) (lf 8559955857719852957704) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 129754318340146) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 116557896908816) (lf 270351) (lf 270351)) (node (lf 8486430125394151096454) (lf 1116992771199991862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8707610877302113878028) (lf 16040911047) (lf 16040911047)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 954876376337989708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487591464) (lf 8117450174931155845132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582280) (lf 116558702215196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102157552558725185994768402) (lf 1004418175020449804) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896947) (lf 7453232293481722200100) (lf 7986896947) (lf 7986896947))) (node (node (lf 26940249612301) (lf 927831143100301328) (lf 26940249612301) (lf 26940249612301)) (node (lf 8929061901273685835922) (lf 954855485617045544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 990899676537126980) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 8707755008982864412714) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345582600) (lf 954863187500105782) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515681) (lf 13825343566) (lf 1515681) (lf 1515681)) (node (lf 876647) (lf 801715503818473480) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 92364077334552) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 1117015860944044108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 6125057704176870785044) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962452104) (lf 8043681221830785957916) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582613) (lf 101166076067876) (lf 16980582613) (lf 16980582613))) (node (node (lf 1812111379) (lf 878301993364799516) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 102266258800686) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 14093639762) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599021) (lf 13288128560) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111115) (lf 702640708586242064) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 15033303136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 8707745983091911983112) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 8707908148962381332554) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 927837185984806936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601103884) (lf 9298122900026426048596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722712141) (lf 1044916484390125588) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 9298113862040845713436) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295802005) (lf 122606955397162) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 120957285662756) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 12483584058) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 117659958689846) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 6567671468958578475016) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 7305793456577180106802) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 92368640737296) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 7822257256844736544822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 7453151215494289850380) (lf 15906676901) (lf 15906676901)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 136347495825432) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181585) (lf 122604673695752) (lf 13893181585) (lf 13893181585)) (node (lf 7449731119) (lf 108861583835156) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 1369155862660497448) (lf 123156577386536) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 51133398278219) (lf 122610311200816) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693423836756508728) (lf 7453367402570055188518) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 5838675991) (lf 15033172003) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 119860189937736) (lf 12550824107) (lf 12550824107)) (node (lf 1843423) (lf 6567779555349635563528) (lf 1843423) (lf 1843423)) (node (lf 1153058960071049438) (lf 7453367412465659838520) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 778267) (lf 9664593936) (lf 778267) (lf 778267)) (node (lf 57729259987013) (lf 1116994970222952506) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 882782497342357516) (lf 15503777959) (lf 15503777959)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 2214797329) (lf 981863891120898064) (lf 2214797329) (lf 2214797329)) (node (lf 43435877294091) (lf 1135020364117164108) (lf 43435877294091) (lf 43435877294091)) (node (lf 128108608430249) (lf 8560181039900245147660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111943) (lf 3490139) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335497) (lf 10469900316) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 1062926485121654796) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 7231889378995314442276) (lf 2056435) (lf 2056435))) (node (node (lf 10035244966473436872716) (lf 1116999919636250640) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3825508373) (lf 1116985074618302504) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 1062972120760156228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 127554758180906) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1116999922454822970) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 14227996756) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1062924286098276360) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 12214255640) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 1135043453861691468) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 8560027921910960783380) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 963856087936237596) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734814781461) (lf 909817291058266148) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110080740) (lf 107763145932836) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 1044950569250971730) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599005) (lf 990902974870536240) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069837) (lf 927820693310210064) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026937276696404162) (lf 16912449648) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315726437) (lf 8707773004689676255240) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 100063074762776) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920488879339946054) (lf 1008923971792142422) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110016824881924623630630988) (lf 97866467393556) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9887797112474236461066) (lf 3252619) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 131403384971407) (lf 1008892085954936860) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 11409285162) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 8707854084876131860516) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704491029) (lf 13422362691) (lf 5704491029) (lf 5704491029)) (node (lf 12416639145) (lf 136351656640566) (lf 12416639145) (lf 12416639145)) (node (lf 139103053717661) (lf 8707493781512778776584) (lf 139103053717661) (lf 139103053717661)) (node (lf 974943) (lf 108863597101106) (lf 974943) (lf 974943))) (node (node (lf 14832378013) (lf 756683909751963664) (lf 14832378013) (lf 14832378013)) (node (lf 118211393167559) (lf 1008906378532192310) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 738667307924226060) (lf 7047274567) (lf 7047274567)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 6420223628153316507676) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159128375440) (lf 909801897895477256) (lf 123159128375440) (lf 123159128375440)) (node (lf 16040911023) (lf 8560199058696801173524) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 8264925063722461151272) (lf 1466419) (lf 1466419)) (node (lf 67626206978075) (lf 1062972119552196658) (lf 67626206978075) (lf 67626206978075)) (node (lf 17249018089) (lf 7748542329347709157414) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 917539) (lf 14429642899) (lf 14429642899)) (node (lf 16845856939) (lf 138551887888456) (lf 16845856939) (lf 16845856939)) (node (lf 1843297) (lf 7453223270889304653832) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 111063023042616) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 7600842263873569800208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687620) (lf 981894675969966152) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66527500755017) (lf 1062926485121531916) (lf 66527500755017) (lf 66527500755017)) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 1319069) (lf 10469212184) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 1135023662652096588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835670185) (lf 8117477196528920117260) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160357) (lf 819740899189112860) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410819158163) (lf 81370236190740) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 801730896981262372) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 1597464) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 7896161319033439420456) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 1062972120894373958) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 882806686598234160) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 123158389325900) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 120959567364166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 13825064984) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 8043744299713359953998) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 129205167055019) (lf 1116978477548535836) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785989) (lf 11006631972) (lf 121510330785989) (lf 121510330785989)) (node (lf 138555109966036) (lf 108862657576996) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 12013723795) (lf 107212853608476) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685179542) (lf 11677859886) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556701) (lf 14967079004) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050861) (lf 14764703792) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164982626875818004) (lf 6198808649475800924176) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026937276495052932) (lf 8265069182209072152622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 116553870311448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714443) (lf 9298167939321234718810) (lf 16040714443) (lf 16040714443)) (node (lf 138554371817700) (lf 8560117993903508357140) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 130853629149326) (lf 100066832859176) (lf 130853629149326) (lf 130853629149326)) (node (lf 118211661586583) (lf 122608700391472) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 11140464678) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 13825761358) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 116560715481146) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 6789068426640514777096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 8707773027779420438578) (lf 2105591) (lf 2105591))) (node (node (lf 14832345229) (lf 102264245534736) (lf 14832345229) (lf 14832345229)) (node (lf 127008023109831) (lf 8265069186607118663734) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128485) (lf 8043537106642709839900) (lf 57727649128485) (lf 57727649128485)) (node (lf 15034024080) (lf 990866691188293640) (lf 15034024080) (lf 15034024080)) (node (lf 62129856913457) (lf 120956211920916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 32439284424723) (lf 900812289551695912) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1062972119954849848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 127554489745446) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 14630469708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695200) (lf 747672308155727880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 127555697705016) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 9297942718657935556624) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1135017065582264392) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 8707664920497642422284) (lf 66527500738633) (lf 66527500738633)) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 1008885487811264528) (lf 1826967) (lf 1826967)) (node (lf 13490495625) (lf 8265105225299742343240) (lf 13490495625) (lf 13490495625)) (node (lf 108807751488355205487820872) (lf 7305793435686459179020) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 109961632350236) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618214931) (lf 738667311078342668) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209264) (lf 8707908119275567382548) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175854093) (lf 10939924496) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 9150485872852442087464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 1004418178778546244) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 101166478721066) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 1008913530592428078) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 116562057658446) (lf 516155) (lf 516155)) (node (lf 843877) (lf 8707610875103090622472) (lf 843877) (lf 843877)) (node (lf 2105569) (lf 111063828348996) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 11274616856) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 119854284357708) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129196200) (lf 129751768203276) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 900812294115631238) (lf 3490145) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1044928033423917192) (lf 7600959364060951412764) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8043744303020015894674) (lf 909808494965243924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712098005) (lf 8707664933691781955620) (lf 16712098005) (lf 16712098005))) (node (node (lf 720655664502898824) (lf 10940022812) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 9150593959243499175976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 990902975072010314) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227553884) (lf 13153894448) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698127515) (lf 117658683834454) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 14630649946) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 7453367386077380771848) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 127556905664586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 917528) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 9298276019115222040654) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 909808493555744788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 8043735265026314502172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804037) (lf 11140849702) (lf 14832804037) (lf 14832804037)) (node (lf 7986896951) (lf 8560199067492894195748) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 12214435894) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 1062970465587028060) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 101167015591986) (lf 1056891) (lf 1056891))) (node (node (lf 10537361557) (lf 8264843985735028801552) (lf 10537361557) (lf 10537361557)) (node (lf 56630687948871) (lf 1008901981559586862) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 666609713886167052) (lf 15638241445) (lf 15638241445)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 1008919572671741976) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 1004384089891045384) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 8117450179329202356244) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 3375485) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695688721) (lf 116559507521576) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553951382) (lf 778288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693423836756623416) (lf 8560090982201348735014) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1677910035) (lf 14362894422) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957909034) (lf 113263120072776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778331) (lf 6125057697579801018376) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 8560280139982768406578) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 117657408552976) (lf 778273) (lf 778273)) (node (lf 8486466154191170060422) (lf 954865381221695546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8560054939110678544396) (lf 16040911015) (lf 16040911015)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 9150512881256066826256) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 963883575726948428) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 8560172032700990390284) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 79791760605869320014209028) (lf 3539287) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 117658213859356) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 9395757068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 91270471270436) (lf 8255332435) (lf 8255332435))) (node (node (lf 26940249612297) (lf 927848735286345744) (lf 26940249612297) (lf 26940249612297)) (node (lf 3825623077) (lf 981877083783921704) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675210) (lf 1004423676336767044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7748542331546732412970) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 136353267253326) (lf 2105529) (lf 2105529)) (node (lf 942115) (lf 828737101985349640) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 92366493253656) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 1135030259721961548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 738671705970737172) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3195235) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 16711983317) (lf 8560118002699601379364) (lf 16711983317) (lf 16711983317))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 14966997074) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 1062958370958917680) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698373275) (lf 756683904919994384) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 108860778528776) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 127557442535506) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 1008901980485435416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 1062930883168043028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 8043744272225569259548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990909030104334484) (lf 882798991828877354) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893637) (lf 13087752250) (lf 1677893637) (lf 1677893637)) (node (lf 8120639529) (lf 119858981978166) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 7231754255613330292744) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007727) (lf 107764085456946) (lf 1007727) (lf 1007727))) (node (node (lf 10805813397) (lf 756683907336044560) (lf 10805813397) (lf 10805813397)) (node (lf 98531217785703672605851654) (lf 954863182198439990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 81373255860236) (lf 1876165) (lf 1876165)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 138546787516440) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101190289) (lf 882780300131205128) (lf 15101190289) (lf 15101190289)) (node (lf 16040943823) (lf 8560181044298291658772) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3473789) (lf 5301739535) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 11275206696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 67626206978131) (lf 1004410480989077554) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130793) (lf 107763280150566) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691175955) (lf 15033720928) (lf 3691175955) (lf 3691175955)) (node (lf 12550824091) (lf 123158724870216) (lf 12550824091) (lf 12550824091)) (node (lf 1827035) (lf 6789140484234552836104) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 107764488110136) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 136349106503696) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 8265096210403906191418) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 909804095509233676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 6509830169) (lf 9150566924451595370512) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 981901273039798348) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 8707754992490189996044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 92918464454789) (lf 3539291) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 136349911810076) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092925651) (lf 1062926485121916940) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990867) (lf 7305676355290286866468) (lf 1990867) (lf 1990867))) (node (node (lf 10035244966473436872712) (lf 107212852920344) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 169328549183524) (lf 1134999473396219944) (lf 169328549183524) (lf 169328549183524)) (node (lf 9224371956382669815962) (lf 13288333382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8707908131370195288106) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 1008916278633300040) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 136353669906516) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 6789203534629336137736) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 7748542346939895201862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 12482723864) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 7896161339924160348238) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 981870486714155036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 945846088077295652) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555110080724) (lf 8117450188125295378468) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 10403094675) (lf 963859940924637212) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 117659421818926) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 1062964968028889170) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050861) (lf 1062960569982206000) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237020685) (lf 954842291477086224) (lf 51129237020685) (lf 51129237020685)) (node (lf 954873085387358340) (lf 138555109113976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 115457848393736) (lf 7047258181) (lf 7047258181)) (lf 3490065))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 1135007169977434136) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 9298167937122211463254) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429734148749317144652) (lf 8117369114535909539860) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474035109892) (lf 3375481) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 9150593952646429409308) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 14966669354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 6051198663690790535176) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 909407) (lf 8560181060790966075442) (lf 909407) (lf 909407))) (node (node (lf 10537312397) (lf 9297915697060171284496) (lf 10537312397) (lf 10537312397)) (node (lf 113812943986823) (lf 100063074943030) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 13826064528) (lf 945830694914506760) (lf 13826064528) (lf 13826064528)) (node (lf 16040714415) (lf 8707773011286746021908) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 3959873587) (lf 7379517376979811090472) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 882806688410271800) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018041) (lf 8117477210822571278374) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 1335408) (lf 12282159239) (lf 12282159239)) (node (lf 16845856923) (lf 13825065036) (lf 16845856923) (lf 16845856923)) (node (lf 1585337444088922204) (lf 90169080578056) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 8707773031077955321912) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 7895990169053459496976) (lf 1319067) (lf 1319067)) (node (lf 1477220814650114056) (lf 1008916274136842312) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66527500754985) (lf 7231925394598193938444) (lf 66527500754985) (lf 66527500754985)) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 783712100156669976) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 981902372551442508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 8560199054298754662412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 7822239228152575868956) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605361377491) (lf 122605479002132) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 828752495148138532) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 119859854393368) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258023) (lf 8265096200508301541416) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 945866978798223434) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 12348489776) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85232590957988797898440714) (lf 954876381639639118) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 14362214486) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 8560090965708674318344) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 92370051022980) (lf 14227767320) (lf 92370051022980) (lf 92370051022980)) (node (lf 59929625468997) (lf 8265105228598277226574) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 8560036929110215540756) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 837765199679471754) (lf 1134992876326453276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832804051) (lf 14966620196) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 136351119769646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718491165) (lf 15570108511) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980484317) (lf 15570108464) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 85771570872336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 9298086850338686091310) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8560280116893024223240) (lf 6778560549) (lf 6778560549)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 117653516156952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197967) (lf 9298276025712291807322) (lf 13893197967) (lf 13893197967)) (node (lf 15906717924) (lf 8707691946493453205524) (lf 15906717924) (lf 15906717924))) (node (node (lf 702640716170477700) (lf 3473785) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629116558) (lf 102265856147496) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164759) (lf 122608834625584) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 1044926379994775590) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558232961156) (lf 13826023502) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 7231790284410349322248) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 115460666966066) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 109960827043856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 9298086854736732602422) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 7231871351402665394188) (lf 16577798375) (lf 16577798375)) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833158153) (lf 756690506821730332) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 1044909887320743944) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 127553281785876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 7600959370658021179432) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 891820484734795844) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 129753513033766) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 16644595832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532061) (lf 15033172044) (lf 1532061) (lf 1532061)) (node (lf 1585337444088922144) (lf 6567788562548890320904) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 129754720993336) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 900799095412162576) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 7896134315027861192776) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 7231952416195958210572) (lf 66528037642313) (lf 66528037642313)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 1116971880478769168) (lf 1826959) (lf 1826959)) (node (lf 128106595131529) (lf 8265123239698251857992) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 7453367388276404027404) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 10469605404) (lf 57727649128457) (lf 57727649128457)) (node (lf 63227757748243) (lf 1004400582834143244) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 747687701318516772) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 13087408144) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 9298059825442386935848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 13154115652) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 107763548586026) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428896601853558792) (lf 1116999921649516590) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 876645) (lf 8560054936911655288840) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 8117477227315245695044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 783718697226534936) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 1135026961187029068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020815994978472) (lf 8707854071681992327180) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 900812294115631236) (lf 3514795) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8560118005452542083208) (lf 7822320292945868685340) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8929188018558074372242) (lf 9932890132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980533461) (lf 7231952429390097743908) (lf 16980533461) (lf 16980533461))) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1116985074618597416) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 1004423676739420234) (lf 51133398229021) (lf 51133398229021)) (node (lf 1711436586065690716) (lf 990899676335603760) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943860034904130) (lf 136354072559706) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283)) (node (lf 3260685) (lf 129755928952906) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 16643981336) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052438445024641036) (lf 8043744303011894837332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 9932505108) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 14966636582) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 8707773020082839044132) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 113261912113206) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 1062972122370768988) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 8560118010396182773810) (lf 1056887) (lf 1056887))) (node (node (lf 10537361549) (lf 702640714223419408) (lf 10537361549) (lf 10537361549)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 6567707499954620760076) (lf 1941733) (lf 1941733)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 1135020364117164056) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 738665112055087112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3391869) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695639569) (lf 117659019165736) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553853078) (lf 1826864) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693419988264484920) (lf 101166210285606) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1677910023) (lf 14631067738) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909018) (lf 116561655005256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778327) (lf 6272631650169745866760) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8707854092572713254962) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1008908577555447866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 8707628891700623392780) (lf 16577781959) (lf 16577781959)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 9298113855443775946768) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 981897974504865868) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 8707745985290935238668) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 92918464454791) (lf 3359067) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 119857237147676) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 9396019212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 8560036937906308562980) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 954852740864573456) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825623061) (lf 1008898681950797864) (lf 3825623061) (lf 3825623061)) (node (lf 8191345281055680184474) (lf 1044942872669577284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 111062083518506) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 927843788759089210) (lf 1946378251) (lf 1946378251)) (node (lf 2105505) (lf 119860995244116) (lf 2105505) (lf 2105505)) (node (lf 106994141370981130044981282) (lf 9127198728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 1134999473395925016) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 136347495825484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 7231862348601457147924) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 58827831894059) (lf 927827290380402716) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995625029) (lf 1004400584444756004) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980418773) (lf 8707691955289546227748) (lf 16980418773) (lf 16980418773))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 11677564974) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 990907373118521426) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072827) (lf 945866977925742640) (lf 2072827) (lf 2072827))) (node (node (lf 8043618171440365453450) (lf 9663873040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 138553498501216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 111059801817096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 127558113624156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 95665028186136) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 1008922872280514644) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722662989) (lf 7231925398996240449556) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 8265105201110486532124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 945849386612178986) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 129753378816036) (lf 16712130775) (lf 16712130775))) (node (node (lf 46730922074117) (lf 13422362659) (lf 46730922074117) (lf 46730922074117)) (node (lf 8120639513) (lf 123157516910646) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 76974940848136) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007711) (lf 8560172053591711318066) (lf 1007711) (lf 1007711))) (node (node (lf 10805813389) (lf 7822176171160722800656) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821732469624815622) (lf 963870381587398710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876133) (lf 8559955859918876213260) (lf 1876133) (lf 1876133)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128487) (lf 1135043453861691416) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101141137) (lf 1004410478170505224) (lf 15101141137) (lf 15101141137)) (node (lf 16040943791) (lf 111060607123476) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 1369155862660497424) (lf 136350717116456) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 67626206978123) (lf 11946156082) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130745) (lf 8560172046994641551398) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 13422690376) (lf 16845856947) (lf 16845856947)) (node (lf 1827031) (lf 7231862342004387381256) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 8707746009480191049784) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 138548129792016) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 927851479636213832) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9395634188) (lf 1908841) (lf 1908841)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 1116971880479064080) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 1008922871206674508) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899561) (lf 7748542315054057996300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110510650499205) (lf 3178845) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 138548935098396) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 1062972117002059788) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990835) (lf 93469494558756) (lf 1990835) (lf 1990835))) (node (node (lf 10035244966473436856328) (lf 1335320) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 169328549183508) (lf 8265069178910537269288) (lf 169328549183508) (lf 169328549183508)) (node (lf 1810525) (lf 14966898758) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 11945787440) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 119852807847971) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 13422362648) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 8265096221399022469198) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 747678905225494548) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1008892084881031196) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1531274456545771540) (lf 1004418176631062564) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 136355684057300) (lf 8560172045895129923620) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 119858445107246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556749) (lf 1062972121699680338) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050845) (lf 14093533232) (lf 17249050845) (lf 17249050845))) (node (node (lf 10477894764999764770828) (lf 1008885487810838544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 8265042160611307880494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 120955406614536) (lf 7047258149) (lf 7047258149)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 102259682131992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339913230) (lf 1008926170815397978) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788191944845590604) (lf 8707664924895688933396) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797112474236461060) (lf 3408249) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 96218677297294) (lf 9298167905236374257692) (lf 96218677297294) (lf 96218677297294)) (node (lf 12618104422856248573974) (lf 990885382885965866) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 7453250308979743342630) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 1335372) (lf 117108525670533) (lf 117108525670533)) (node (lf 136901614297257) (lf 109963645616186) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 6124985639985762959368) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 111062620389426) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 95667175669776) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 1116992771199696950) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 7453223273088327909388) (lf 7986798631) (lf 7986798631)) (lf 3440927))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061861) (lf 756690504405811228) (lf 31339370061861) (lf 31339370061861)) (node (lf 15034073232) (lf 9127583752) (lf 15034073232) (lf 15034073232)) (node (lf 1076488969238724782) (lf 115458653700116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892722831) (lf 3408255) (lf 13892722831) (lf 13892722831)) (node (lf 7717969971) (lf 7896026211044618059816) (lf 7717969971) (lf 7717969971)) (node (lf 67626072629275) (lf 12348809272) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712016057) (lf 8560199068592405823526) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642887) (lf 917571) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 14227767372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348640) (lf 8560027915313891016712) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034785) (lf 115461069619256) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 8264925050528321617936) (lf 1319063) (lf 1319063)) (node (lf 1477237857281687560) (lf 109958679593032) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 57731273269289) (lf 97865930522636) (lf 57731273269289) (lf 57731273269289)) (lf 3522857)))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1204363) (lf 1204363)) (node (lf 1319057) (lf 85767007469592) (lf 1319057) (lf 1319057)) (node (lf 99740291233316286277107722) (lf 1008923970718318668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425576) (lf 8707773006888699510796) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128105521160329) (lf 8264961085922410414108) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 828743701672427540) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 11006246948) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 138551552344088) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 9298113868637915480104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 1004418179181199434) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 1044936275599491120) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361555) (lf 963883580894396494) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 8707664918298619166728) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 125355601207458) (lf 14362001432) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132458639373) (lf 8265123242996786741326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 8560054943508725055508) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3244397) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422562) (lf 7896134290838605381660) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916741) (lf 1062972118612672548) (lf 14295916741) (lf 14295916741)) (node (lf 8121147479) (lf 8707755005684329529380) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 11275624488) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 105180088500219139439820828) (lf 15571083368) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2072813) (lf 15838576688) (lf 2072813) (lf 2072813))) (node (node (lf 10478164980977407000588) (lf 6420169578360718196752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 8265096203806836424750) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 8707854069482969071624) (lf 15906709733) (lf 15906709733)) (lf 3473689))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 119852807847960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1826879) (lf 16040714439) (lf 16040714439)) (node (lf 16913375466) (lf 7305793440084505690132) (lf 16913375466) (lf 16913375466))) (node (node (lf 702640716170477700) (lf 3506553) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 109962437656616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 111057050353712) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1062940778772693030) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 14227767331) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 12483166266) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232471708) (lf 7305577260705321746440) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 120958225186866) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 9664299024) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 7896161326730020814902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 1062924286098399240) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 129752305074196) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 8043681228427855724584) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 909834883244310596) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 8707908129171172032550) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072763) (lf 917580) (lf 2072763) (lf 2072763)) (node (lf 17248821469) (lf 7453232278088559411208) (lf 17248821469) (lf 17248821469)) (node (lf 2105597) (lf 8707908139066776682552) (lf 2105597) (lf 2105597))) (node (node (lf 1269903) (lf 8265042144118633463824) (lf 1269903) (lf 1269903)) (node (lf 13490512009) (lf 8265069196502723313736) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642281) (lf 7453313345080875483148) (lf 66528037642281) (lf 66528037642281)) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 999887088542466190) (lf 7896134284241535614992) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638012041) (lf 1008916275210747976) (lf 15638012041) (lf 15638012041)) (node (lf 108807751456828358694338600) (lf 107761535320076) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 113260167282716) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 909804095509356556) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 6567788577942053109796) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175837705) (lf 107212048007184) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376418857106) (lf 927833887450169384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 14966882372) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 8707746001783609655338) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598984) (lf 927841589735833654) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 123159127523406) (lf 516143) (lf 516143)) (node (lf 942181) (lf 8707628889501600137224) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 8707773037675025088580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 900812289282998296) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 123152819290188) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468488) (lf 7896107269240841109532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 14966489108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582629) (lf 7305739405685070168100) (lf 16980582629) (lf 16980582629))) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1062960569982378058) (lf 68725718605853) (lf 68725718605853)) (node (lf 1711438235534458972) (lf 1062957271447273520) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 12550627467) (lf 1135043458626453624) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 138553095848026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 8707854105766852788298) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 16912449560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 8265105231896812109908) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930667) (lf 990873288056373268) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626571) (lf 3441009) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941189349415) (lf 954848890426392604) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832803989) (lf 1062972118746890278) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 115459727441956) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 13087719478) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136281) (lf 116560447045686) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 6051162634893771505672) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 8707691962986127622194) (lf 1056863) (lf 1056863))) (node (node (lf 14832345243) (lf 9150287701274697891856) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821735768226848834) (lf 1135002771931398190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 7231790286609372577804) (lf 15906676933) (lf 15906676933)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 1008926169741606936) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101190345) (lf 74773166424072) (lf 15101190345) (lf 15101190345)) (node (lf 7584210991) (lf 8707745989688981749780) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1369121227842846736) (lf 119858042454056) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798001593970114710) (lf 120952655151152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 7305793449980110340134) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 117661166649416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778319) (lf 738665108900970504) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 8707908135768241799218) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 102262098198586) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 828739301008605196) (lf 16577781927) (lf 16577781927)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 58829174317131) (lf 1008919572671742028) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 108861046964236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110510650499207) (lf 3391835) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 123155772080156) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020456222074355730) (lf 14966423564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023667) (lf 6567806592340562624548) (lf 2023667) (lf 2023667))) (node (node (lf 10035244958226898321416) (lf 963877532305375248) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3422855189) (lf 92366493548584) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 1062957271447494724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 8560199070791429079082) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 963872585778118714) (lf 3959660571) (lf 3959660571)) (node (lf 17181376672) (lf 123159530176596) (lf 17181376672) (lf 17181376672)) (node (lf 1892581) (lf 1044909887320358920) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8707854102468317904964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 11677319192) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 138546787516492) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 90169885884436) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3309923) (lf 5033385995) (lf 5033385995)) (node (lf 10994520702000933650442) (lf 954848888547278876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995624981) (lf 882795693293994020) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461781422292) (lf 7453367401470543560740) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 5570453523) (lf 954852741669879836) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 1004423677276291154) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599021) (lf 13556596784) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 79169937670160) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 16643981424) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8560199052099731406856) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 129757136912476) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 1135002771930857496) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435743043599) (lf 8265123247394833252438) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 7453286327881157722132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 8265123215508996046876) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 1004418177033715754) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 8560280132286187012132) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 13423108168) (lf 5704458261) (lf 5704458261)) (node (lf 66524279021593) (lf 12214730806) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218653) (lf 8559919828922833928200) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 8707746006181656166450) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 8264898028930557345808) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 981884780365316150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 8707529812508821061644) (lf 15369543845) (lf 15369543845)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 92369446043676) (lf 31338833174537) (lf 31338833174537)) (node (lf 15034073288) (lf 891787499385962504) (lf 15034073288) (lf 15034073288)) (node (lf 16040911055) (lf 8117477200926966628372) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660448272) (lf 138549740404776) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 51133398212635) (lf 14966734898) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 108862791794726) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 136352864600136) (lf 12550758555) (lf 12550758555)) (node (lf 1827023) (lf 7305649318299359805448) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 108863999754296) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 6715398548333900709904) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 963880277192048712) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 990868890009862156) (lf 66528037642343) (lf 66528037642343)) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 756690501989793816) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 116555749425228) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 128108474212521) (lf 111060070252556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261111941) (lf 3277149) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 7600842270470639566876) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361361107) (lf 1004393986301149204) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 8707628904894762926116) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 548888) (lf 9731956877) (lf 9731956877)) (node (lf 169328549068820) (lf 9298086847040151207976) (lf 169328549068820) (lf 169328549068820)) (node (lf 53332555817045) (lf 1004423676470984774) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 1044932977064558640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127819) (lf 123156241842252) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 7305712368694143107080) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 8707773038774536716358) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 6778331173) (lf 622616) (lf 6778331173) (lf 6778331173)) (node (lf 51132458688525) (lf 9298113889528636407886) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 7231871355800711905300) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 85769423781916) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531274456545656852) (lf 11006369828) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 138554707312852) (lf 8707745998485074772004) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277846) (lf 123156980039726) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51132995575837) (lf 14764728412) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105597) (lf 990907372917112880) (lf 2105597) (lf 2105597))) (node (node (lf 85837127537679366701088780) (lf 79172353589264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412670170696942895236) (lf 1008901980485681198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 109956263641112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 138554371817700) (lf 101165002326036) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (node (lf 130853629149350) (lf 95668786282536) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804116164807) (lf 107758515421232) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 828753594659766310) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 1597516) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622825) (lf 12482871354) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 666607514862911496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 8560199075189475590194) (lf 2105595) (lf 2105595))) (node (node (lf 14832345237) (lf 100065222246416) (lf 14832345237) (lf 14832345237)) (node (lf 118210990497927) (lf 1135007169977614390) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 90169349013516) (lf 6912794663) (lf 6912794663)) (lf 3490079))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786647049) (lf 7822176177757792567324) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159128375440) (lf 14966390792) (lf 123159128375440) (lf 123159128375440)) (node (lf 62129856946225) (lf 8117513229723985657876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 7718002739) (lf 7822257249148155150376) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608357357961242) (lf 14966784056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 8707773021182350671910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1597552) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 14362001484) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 8707601867903835865096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 120958627840056) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 783705507516235792) (lf 1319055) (lf 1319055)) (node (lf 1477237857281671176) (lf 1117002666804346952) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642341) (lf 8560090967907697573900) (lf 66528037642341) (lf 66528037642341)) (lf 3162411)))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 1008892084880637976) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 1135024762163740748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1049465172316979368) (lf 120955675049996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 837755297698627612) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605361344659) (lf 1004410478975811604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 1044925280483147812) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 878294296783290396) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 9298140890235679752232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 13556768842) (lf 68725718605909) (lf 68725718605909)) (node (lf 1711438235534573676) (lf 1062950674377408560) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8707908146763358076998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 1026913085091496068) (lf 14630469656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 9150593980134220103758) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 801722100888240148) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3309933) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981793255562) (lf 8265069172313467502620) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112149942421) (lf 882796792805621798) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7748542328248197529636) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 102266795671606) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 15838576735) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072797) (lf 1062970465587003440) (lf 2072797) (lf 2072797))) (node (node (lf 10478164982626875768844) (lf 7600761199080276983824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630151028807) (lf 8265105211006091182126) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908965) (lf 8707908112678497615880) (lf 1908965) (lf 1908965)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 123151745384472) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 129757338239039) (lf 13893165199) (lf 13893165199)) (node (lf 138554371817700) (lf 7453367392674450538516) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 3187075) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189333009) (lf 11274911784) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951430) (lf 115455096930352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1693423836756623464) (lf 7231925408891845099558) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 116558702747780) (lf 14228414548) (lf 116558702747780) (lf 116558702747780)) (node (lf 67623924949019) (lf 136351925076026) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 127555295051826) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 113259361976336) (lf 270359) (lf 270359)) (node (lf 7896134315035445444742) (lf 8265096208204882935862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 8560036924712169029644) (lf 15638257831) (lf 15638257831)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 100066027552796) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757764691) (lf 1062924286098661384) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 8560280123490093989908) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 92369916026920) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 8265042157312772997160) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 1004413780731969604) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 882798990016774186) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 16913031292) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072733) (lf 16643981388) (lf 2072733) (lf 2072733)) (node (lf 15101304993) (lf 91268592222216) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 108864805060676) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 963849490866470928) (lf 1826971) (lf 1826971)) (node (lf 128106595147913) (lf 8265096218100487585864) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p34575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429e6da84af1b6542961cf84a4a14722dc3cdc8990f351a2611785df04ad175607482cc86371754344831b0b1a09243ca88b0a143190406182c0a13f1db43904241845a1734120509d8b66181a84dc22901520aba84cc2d7212f19c433685ac874f0e441d35095845202a415a5093881211741f25091a1223e2c1f68f7ea1230fbc1f58f9aa11b37fc0be8dca9c331e0c1c74e099c32423470484311c49423670c908d085e3832847c3ef0b660eaa846c4351c33387470c843b1c09422e0268156a1131d7c3ab86f8a10f308c617851b184d42163b787209f1f10dc2198f8ea10700dc83f5079845a41e2840c6b30d26132a83fc5b707591fde21f85b70c560e4411480a9006e0ad43fb83ac906f226441b507d8b9a1ac283dc049047541e60248240a0ef171439e86b0a0eb01447ea50738b32166c38b4fbd8bd23ef2838c151037141be333838705c603a4165506d8ac21ddc2bc506b8e0e1de43b45069873615bc2b683e48def1bbc37b8768a0cf02c4159506596f6193c5d6423f845a013411f5063828212a2190c38506411e663cc8830a0c300c41d4505f873601a407e83e485ff009c0b782ff066d41762e1905b80923f5282cc0b9084d415e0d1819f084d38d62b68661004e067410347ff91e61ffa715ce2b04ca38d282ac5610af206dc829c89d0f8f239c3e34fdb9fb6217a383c7070e0a16b2828c51d16f1039631c867481c3038400680e484b308bc12c504f817210a27dec22f1f7941363c08353071d412e31e8429084a007c38685aca09316fc37a861ca08f079c0885045832213e2821c66705c21a0a820c667048a0b3281fc0b90855125e38684970a1d40f62de903b8c6a196a451c8a5114540e60238fe3004d40de381819906c940d62b4854d0b0140ce2b587150ed140c634f8141060940be079821d0245400e2c690030ca940b62eb805d079940ae13290298472409e04390258fba1e664708798a027011c0ab46498c92404a811c04703a6055a810c0ff01bd407e44088f30f6d407613f8238a0373f5c41750198e821972807c2790471402e2ca858f07fa0f82801c8bb11be22a245ec6290ca522d62198f7090a3018402f800b023620ee1b782068f2320cc3c4c8d11179046e0e6811b01b51e1e0e282068c9316bc2e285cd0b963dec7548f6b072200f4801878710a21f743f0883b0f121e442c488b5106e0ea4324901b0c0921462e68ea90b963dac01e85af20391fde80787f68f0f400c2e68ea90b963dac01e83910b8a3dec2d785970b2a16442c783e707d20fbc80c8f6f1b3e395c03283e10896115c7b884310c5220ec3c38f03061e0b041b48f428f0f18a4058841b047221442ff87871176194a801c5cd1d52172c7b5803d072217147bd85af2006407c1d483e72015407e2e68ea90b963dac01e85af106e1e443f0901d8472406e13c8f1aa00710c421f8f71017237fa41dc7e10f2220dc3ed87871076173475485cb1ed600f41c885bf1ef216bc2ca85912006395c80c83a9086210ec21f8f711eee37fc0ea804701ba04746cf84290896115c7b785d100b60f2a80cc5cb1ed616fc7bc85970b2a163c67b83e707d20fbc7b78d9f00ca0f84020845f004e3f8c090809ca0071f843c888370fb61e1c42885cd1d52172c7b5803d072216fc7bc85af0b2a163c80c8f7108620ea41f383e907de3dbc6cf806507c2112c20d80ab1bfe00fc80150198b963dac2ca859120364064215501b8b9a3aa42e58f6b007a0e442df8f790b5e16542c783ab07ce0fa41f78f6f1b3e115c03283e0a03312c42598f7709f63dd280bc6d902ee0cda80ac107019d402e80a900b1ee1405680b80370062405280bc3910b5e163c0538021002a17142df85cd1ef63de4754862907d23dbc1f0844b083621443c387db117608e42ff8652a02b367c8028dfea017402c7b783e9202716fc7bc500b8b1e008400a900aa0232144807c8df105d40366cf81071e35402e22b83e0a0130054006809ca00f214446f87daa00b00540069003823a0272800c6d902ee138a7ffc1f1111e239c3e94ffd81a63fee42888df0f3d3fe637586f10ed13fde02583b49feb05a435e81871fe71b9c7f8c7bf114a23727f7c1f703ea0b6c3b283389fdb0e140b386bf06461b9c40a88f311a5057e384850e82b3170c11e40a582be003c0ac40a3814a002c0514fe5873a3f927f5c5df05260cac035825a9fd33f8c0ab4fe78c5210d432a4fe58c82030c2144fe3826604c41034fe1845a0a2c11d4f738ade19cc23247ed84663dca3cac7950fd93f7e3f588439132210a7eec1d301c93f6e47988c49fb3237c4284fd78f0e20ea7eac22d047d2176465885c9f930e647e44fd391be1fda438c4351e491e363c688709fa31e2445a4fcb8b823f2a41ec78910793f3e2e78fc29f9b214446f88ba8fcf23843f34fcb873210041da4fc98b9613241dc48578f22215a7e3c7e711c21fe27e2c7730dc51f9646f87e49f8708b41204fc191421ec646587b08cc305c40ba80268cbb19842c8865c82df05cc0b780269f7f1c240d1850e9f7b01bc12d46b9826a0c12046c08d0126009a359c6b90b261aca7b9c1350d2a0c127b4cfbd1ee610fc7b44fbd887210cc7b64fbb87d20fbc6d54239844a08e27dcc06700d6081a7dbc04b07713ed6023815c9f673ecc711843d1f5d3ece21f843b1c3d) (ReplayFast.packedGroup 6 0x44ce10790e2a26303cc16c512f8a9e446a896c0eb08a544ae3d88112a25306ec82990e2a24f1c2428851258cca0ef422a5123843e1602890c7c70f71447e19e838ea23b444c2bd511b8436160288cc3bd07e9445e3328682a22b438c889c8a31199224e3da8892a223423c08948cf8ce60b623fac7f5119d443e2e083b0a21b044c8478682a2171ec43e551098f1a20d2883c723220b230c44e5103a0da44067e08112a1ff09cc74f50fd81d2044a877c7931135435e10c838e80c3017c0308206a1ab1e3c3ea50cd83e222b285fc0c90c9e1dbc10690b382221a04847c7b5119d420e00a809aa0ff1bf444c506781d6044a830c043047541563b8853321c5412e07b82d4a08b232434048299052229a820c82106c940ae0a0869f060d403e46187269fdb0e7485f48b1845222c2428c01510a13e3e11790ee8637089c18d48fd845e42ca47dc20f20a923e6017902a8aef1dd42bb48f785c2410247ac3471fd923ce2b490d691cf15ac86a48e58ac64332470c4391f1d237e21f908291b300c484745d5870e1752468c39120fd232e1c89060914b18bc83348998ac6411208dc03f023522461ce904a905b16d480742cb870e0b2a158c22905610ad611482b4856708a4159441f872a107a1e3c393078d0f361c983cc86470e141914249844e0922123c227048d0b361c382cc88370e5420d431f870a0c7a18ec38506390d8e1c18362855f08a415743a987220ea21d2c39107490eb61c883ac89170e5c24543c987260f221e5c39307950f3e1c983ce890f0e5c243448f872e123a244c397091113e62b184f888a7159c22947d1905a1f42414c82d1051207e416881e8feb20b43fa47c1905a1f023dac82d0f6907c645281f090fb229443e47cd914a1f32433c8a510cd213645288908f6722943d9482b914a21323dfc8a50f7d00264158008901720ac40547e390561f8a3d4c82b0f511e76415879c8f1f22643c747a791321e9a439c89910e5232646588c890cb232c432484b9196212a3f9c8cb0fe521ee46c887a90232364408488591b22212424c8d91091230e47388e4911f239c447487991ce21e242dc8e710b5208e4738822901f239c40748a991e622a23c9c8f30f252236479888c910323cc440485f91e6217a410c8f3104120564798814912f230c44b419b91a2066a429c8d110a5201e46888068f4723443d1480591c220123ebc8df0fad1e1646f878490d7237c435475591f21d52478c8fd0ea922be47a8754915b23ec3aa48ab91ee1d52454c8f10ea91636456858c8fb322ac2c647d7915216323eac8af0b1907c63eb81f08fa31f640f847c38faa07c23c9c7d103e1066e3e1819a80131e4c004478f8f1e00223c5c78b00111e163c280088af3083c2b08579113a239c47286ff0e4143ee02784c507710d861c1836086cb0e0c1b2436787060d9a27bc56309ed134e2b284d289ab159426a44518ace114222ac56708a910661ca8418883b0e5420e4417872a105a246c3970919438e2b085768ae715842b945758ac215d286ec56b21c5432e1cc90ca82bf15ac0af4e1984423862857c22f215d3ede1cc8fb6a1730e6485c50b7873e42da83dc22d20f541b610a906ca0af0e7482b5059873a4162831c69f20c540fe1ce903ea06b086c81a500b80ca402a81bc383206d05661168158a09f0e74827502d872640b27fbc3991fed125e2b584969f7f15247df423b845a08ea11ec22d047911962b78464857708c415d42bf84620afa15ec23105790ede1cc83b6876b0e641da450b8ad6142a1d9c39907650ee61cc83b887630e641d8442d873a10b2213c39d084d10961ce84248d7308cc35c425b845e096a12bc22f04ad0976117825c858308c4160430184660c02182c233060912a61cf84a889470e7c2514255845e09521f1c39b07c5139e2b684e689cb15b427244e38ada138a184c23306110c0e1198302860f08cc18342c384620b0a1f2c39b07c90f861cd83e087bb0e6c1ee43df87360f7a214c39d085110ae1ce842a894f0e7c25344df8ada137a270c56d09c116062b485808a2715ac289450f8ad6143a286c56b0a1914462b58510a17b0e6c86e505b8b92416a250c39f0941428611890a08b5716ac85e423f8b9a08fa800c56d200140c611990309f97012c7e54feb845e3faa7e4c04f1f9143e62df86b0a1ef031409150f5843a0e3a879c18321e3227c3ddc8d90f7543be12a825b0bc60b62876c69f067543ae16a80fb01e6026a3e9c7d303e143a601d83aaa1cf16fc30e90e58b361ac23f8c8d90fe1222645288889033236440c47ef8ffe1fba871c1a902bd4386031806f0811437e3b482d3040d437603785e907c9436e07d80f7004d0eae1c883aaa1b3167400d8258a1af152c2c044a5873e129286ac1a901de081a869c7750a5a4314868c20f219f229c0dc87cf905a1f3a866c1990e0611f427b457b8ac215ea865c045076d18862ef8620a193067401350c7913e235e46c88d6a18b1584107852d0aed430e2ef861ca183018c020809aa0eb173c83a44a58d3e050425250bf8812115c1f250bd8b3a006c12d50bb80c6026a458c62b0152163415988b10ffb20ac3fe50b980a20ee285bc137094d42d6009801b013542ce85690aea163005c04d50af80c6096a250c56b0ada1282856c5e70bc61da2855c4b11b4942a61cf81370949)) (q (ReplayFast.packedGroup 6 0x4a7e05b82baa53b0fb42e8805b07994a6e1f485d12139122e346812f09154a66020929789824a5609b815a880b011420283b4a16f1a4c85b529380c60952903c667240d457e1c186ff11513a4e8af82389d233a441f48e92a52308c411782d68d331a7434c431f8d7e0bcc1a1831ea51f1bfc391528d819208340dd528b8b963fda944c6a50d5a425a943c75909c94a1686386e8a50718dc32b5281887e398293fc6bd02d213528fec21501d647f42bd527d842649ee0c187bb113e15ea93cc1ab0e2a143a8f3c77123cd49de07780f1004d49d62a692738efe446a938c6ff06c949be36b833aa4db1dc428d90e2a4d708548d15269842a15ea933c6c702da0c8a932c21d24c70d5c92a526186f6459a92fc1690d7a134a92ec819104923be29d88ee915f208c457525b8c9e28da92cc27b1d3d495e2dd83aaa4ab1e041c74da19b42495475582771e394956142827f1d3536866c58da104f235aa929c82921c5207e2bd9249103e229a928c66109c940e605b82312071493e05b80e2a49b41945d4524b868e3e9a924c34702ce1afc191524796d629045d48b4d0bf623d2922d245174e147454a52458a3614cc54651178bfa445a921c17709cd490637e914aa47f084c0c3523d8d7a1b8a91dc16702d22d227d3c16724553e1670488e11f0a10fc7d3413b827e04ec103523982d248aa7d2cfa51c4610cc7c652378c9e2eca91ac403008a0282919ca470c9e290a918c49109bd3ece7d98f88a45f100c8d6522d880e188a564c52f0a6214a4564522b8eea45ae109916aa453002c00a80e290ff03fc0704877896a21dc43f888d0f8213dc0f2818083430684103519b80fe466a8edc16d23b5489e0e58fe2a44b05e41035223816e18dc15f52218d2a1ad28cac1910a4241c28bfc20d0ede03248bf462591524652311c6230b1e1892823c20d0f661f3482350558192083482a8fc19f82044290fc16d0d8e07c440e8320a43b08548aed15d0225486e01f80daa433124427150ef8ac205a4877857aa407063c1c1820d240606d408181070f861eec0bf52038f921f143dd8793020a05fa822d045034a0c0281bd203206e2eba90bc5c50d61485602c8248a3bf19cc8ef521385aa080419d520180fe061a822d03124020c0a81bc37b16fe40dc82285150a5e2eac8b9c7830b01441e31f82c0a08b193c38c90450cba3cfc5d5854d0d6540de5bf864f206e14bc29a8bab24222e4a81bc76f220e1e0c70c8b5f23d21bfc1a8872316a2238c1798821206e45cc5d2510796be2eac37f9106a4231e0c81a5203a40627aa907c1b903ca05fa906c147041606e2905c20f20a9480e5d7876f0e32480c070865d16fe2a4c32780c9041a29140a38dcf014a14ec71281bf0f9a14fc4768ba524131bf4391520785c61a02901d20316fe193c3b78bab20da4816807889ca407480c569853b1851480e299852f157115e63b88578a4031a7428751ed8a5647b28ffc041013947f622991fb90ca22828fcc19d02a6076a8fbc2f3206d47d6295821323cd478e0b691e2a3e7441484251f1862a203c3dc51ef82ee13928f6d085220a41b28f5c2e3167547a61728aeca3cf438c8f2d1050e41478e2b283830d8e0bcc190881f11e1452e3b8914aa3c30b6c126825306b1477e07e82daa3bb07ac08951db8d8e0c828ecc01702ad475e89081b4a2eb45d443151d58fa221a28e9c1a5040d47461a8838f0eb21d6c8e351cf8f9e06ea477c18f0dfe23bc0dd51cd8f761f0a822c77120da441c450874b208915e62998578a20301f488051cb870620843c9836502c20bc419b51c9820e06fa8c1c45508a617448c1841ca38f092c16d82010671471624890008fe31fc414451c3848a0cfc76b48cf81fa233a8e0c0cf237f1ea441c51bd8f1e1fea8b6c34122d946ee30391b99fa220c28dbc073048646d62f682a6a3673f8c0ad51b18082018401351af80c2026a8d6c0450765463e1078149231e43128d5c13502b546a62c885a10d69469e2e6823ca34b221444f51a381d604428bfc64f22fd4686440889b0af544be3bd912ea33f06740cf808c9c6b036471a519d833a067c013519b82ce061a8ccc7b5109d465e4478860a32b231434051938bfe020488651918af6463e878818891831ea4460518d88663c9a8c5c6d10ed14626206866908a51a6634c8768859719a41655187809a3f0a8c2cfd10fb9460e42b87d4a3031244287875f09c545fe0748667216545f63b890e2a2f7228446487b111361ffc17280e90cce410c2ea8273022545e60c786ff06cd212e42588a0a2ef219c4565175910a13528b9c5430b0145c603f81128f433f443d0513581ce079c89a516fa23a1a028b6c21500fe45ae2bd90f1030d441e3bb910720d945a602583b2a2cf0b5416d866d058145963a0877b044216028b1c7bb0f5d45863e3889d0ae9457e3f18838a2bb3f042bd515b8ffe1eaa8acc5410b01455e0768454a2ab423c08851538e2a144a896c6652259454602380dca277193c3b7853b03221bf42068723227613e28a7c88d0f891f4e3e387d291df1c8c3e7c7cf11dd442e0dd910b022145360318258a297441c8715047a08e06ea8a4c5df04b1451e0b48186a28b172411e5143834614428a0c66508a544fe2f483e2a27b1bf427c513b909a23b289cc8cd0d0544de0d587150a2144d61b382ab05b1) (q (ReplayFast.packedGroup 6 0x15b42b785d30ba23462065c0cb0b6a08942b5856f0946189c21240cb815200d42da856b0ade1e7c3ed82391fce097c1338c81198e010486080ff019606bc21388f9803a055a251c3971fa61f5c84a868d06b64e5467844818946120464d448380b223e2240cc970c5602a41d684a3006a34f42da82250ad615bc9b88427084a338400a85990b2241a466d85d10902110421f8ce921f63362240c3970ada15ac2b78b7916e62ddc24183c50902435264bc3ad26de128c6644763a6b20eb2251c3ad26b234f441687dd1fa209e42da83ad0ad215bc2518c97195619ec302855587ce11ba251cd3d0aaa1d8c251882d0fbe1e243f08837006a16d42b5856f26d610943138d0b1a8a34d468884ad26c9342e958843f0882342a3b1c82d0fbe1e243ed80350b6a08942b6856b0ade4dc42138425014e0054313859920d21d8c33d92b117362e8c5c48975088234bc67f8d168ec712ac3f08837006a16d46a29365099234422aacd3d098e20b43f087a7006a15a42b5856f084e155405381af0ec6032a8eac13502ad20b601a882ca173173c85c43ad994e155c1d6501d8ba6016413982469fcf16d480e4d258b6a08e268ccd19217a331a2abc1d70ad215ac26385569a3b18dc1604ca18ad215ac2619382992f15b42b785d30ba2325c85e8ca09a0747542294cff89060f143c24ceb81d64872238cc7708e20a14672447180b60fa42d985690ade11c407f92e8996b15b42b78cc5217a3452644c0410522215603180a0906715b42b58c888ec703fc23a43ad875a329c7e487631a711fee09184748ec71fec3b1883310aa215e2508d2a90ab12b49a14833886e12842b58d030ffb13a45bc47fb894234746928cff095a10f45ba43ad994e12ac69e84c909824e4466987fd1a8218ac1d6939506b642543fb87fb1a0633fc685885725e90eb631585b1098213242558cb51a420eb468184e925ea21543c6930d19d50eb62208037075a20bc41c88331fb21ea43c48fe6996b349468588e1006e4bf433d8ce88ffb34e469e84ab099213049c88cd31a4218bc65a8d0309d24bd442c88550ffa1e349868ceb272a0d6c84a4cb58c5e10dc2d98037075a20bc41c8fd90fc64bd49ad8cb5105a33829cac695272704d41835391899212ac9c78d411a0e34e41c888df10661e2441c87a9105e3f6421f80371a7a16c46908fe7815618a420e80ab1fcd4e3e2e2933ea71b17349c5532f8d2a4cba9c5c0431f8519462b5856f20b11136109865108994e2636f938791ae22aa9c2c73b0ab14e0e39f85528ca31ddc3b88650a703084c3ba90e326ff431c373537d82d2084c3b8937ba1e6438a9bcc34f1fe93ff67fe841ca6ef18a421a84e9082d4dd625e84a0a5cb163c972537388064ad29b8c56d0ad615bc2138425003a1684254536f8ad615bc06186410859155e39f8556a6db1a5418350cd8e7e1562226c4d1099e113c22690cca6d715ac2b78427084a00342c883b8a6d3173483c50638ada15ac8315367807a3a4c1d65365887a0eb2165c0ed0595307e2b6856b1836146c60f4241809a09029b1d35f21c54d863bb906d26bf444c34148af8e0622bc8fb52c5816e18dc32e837d0581022e962808aa6bb0b1c1234c89826e12a2642c56d0ad60494096812b1912321434f84a8894715b42b584a2a11704d484544a18d261282251c1370945418e1cf9062a61318149848086a6b717248c353598ad615bc9abc63508494d5603283dea6a71dc439352fd8c5216dc97e53518a5e1b8c86390e2a27f01bc89f534f8ac214ac2bb934da18e1b8a8dcd1b90c094d2e14292cea693017412352f5815610dc97a482390460d929a3c5dd07c14d0e23d851526851d063a09282a68b1c2428553438a1613a421b8c12a68313a4609533f8c6e196a99ec7db04714cee31a8428a67319042155337815610e406753358aa6068c2ae53338aa61574998c1a30a254cbe1b48306a65b4004182531f815618a498f43cb8ba20fb402d83caa65718ac84a532987da3e72993c32504b54c962e99214a64717441f68606a6434c3c11c531f8872106a98ec32506094c6e21f83a8a4871b6492153198b22163c22b83e1002a10a298bc8070fd14c560ae9313803a038a988c26104714c3e3f387dca61b04bc346848ca6171cec2e286b6a6130b8c12352a18b8a4a82983c5910b421aba982c4e909191e563ca8838a6070fec30d53018fca091a960c03f25814bfe007801d01b94bf61d687910ca54bee2898558a5f31d0432f52f78b7a186a859c64f21654bd6274841c9fcf034c2938fe6a5e7021c8518604a5e3174430248c181a623047f352ef9fb2106a976c7fb0f4e4aaa975c69321494ba601883ab0f32021a973c8190f854b962cc8656a5c7219444352e182d248f496fcff103054b7631a904ea5b7195c96cc5a10d614b5e34981370982429294dc7dd1fa24a6a96ac05b02fa0222969c01704b94b4605480cea59f19ec30252cd8c561f5a965c62f08354b262cc8428a58f1e3442052c5a04a08e2961c5e900de0972960c09d257f005406e43c78ba20f1a81fc4fb207d4af603283e2a57702c4317841ca573172c2618fb6a56f18d432b52b5808a0ed2959c7890ca94ac633d8652a55f1a5418152ad8b9241e2955c0a901a54aa600e815aa54f1e8c3ef52a58b7e1ad2951c1d51f694a86349873b0d6d) (ReplayFast.packedGroup 6 0x10ec76040d181aa000c06853af80624eba9d8c40701454ebe04387998f32232a9d6d0c70af54eae05380cea7532bbc9d3c64f15bd4e960a38a42a7472bbc17289eca7431dcc35f939f8cfe1b9c46b88c6a73b03cc16a539b881a2b9a9ccc8a1119219fa9cbd3971d5e10e46e95397887e10c46ea5391816e037a9c3c1f303fa048a9b2c46926c9412e33a904b08514e0e09c8304a6ef047401f80dea6e31164827536f82d245aa9b5c06507c146e68dc83a89d2f0b1416788a51d2d4d961628674a6b71174805534b8b22163c9a5534f842e048a984c8d30dc520c602c882f107220c43f2879d1fa24c229a5c2cf04b2005415f53438b26163c1929327002e0c228c8c213232143be10990eea3c303ec8f053418c7210aa17fc5a705fd4c963b6934ea60b16c49a552418a3649028fac77123e9466e108919a90670854419458b8a3a162a97ec035047110762d9841ca31303b48c445778ac215da47bc38711ed4b362dd92cca54312ec950424f82e6093a7f3c02f1fcd4bd61399324a5ab1dec47948df8722237a46cc39111b1229611488a4a16f130485b4fbf8ad63efa966c03d07514ac62e79078a4bf19ec57552599b4209d41418d74a43f02a4902c62b0565214605b805f00c621448b382ba82bb3f8c0ae51ef8db247ba8e9c5d90bb61da2202c5c1080943562a390d4a3431afc1905173853e170c15350fb816e02cc16c50e9a1c647ec22a50d589223f8284ac7770c9e4096902920a839f0074007811f039e0372810cfb125e23e727f0c1a30a1d3f060418345247d39de2ce85950c3533fe03683de99a707ec0fa81da998b18e42164cb5853a028a640c5e107c131763b2856d02ea1394565c069040d093e127833895630a041439258932b174c12348bf8d320c1a45bc56f01ea081a43ac47d0a4239da18ac2f3062921ce33585ac90670b8c0748fc120d91f56075866508a91e3e11091728d170304281842a810b00d413b8107047240940424687816e0b02328c56b23a518de571807d13c118b633293608b170644238448d841e06e2238c20f0375113e3ba923c889b1dd410991a124bd10761f490e8801332d41c981f903fe15ac2b785ed08e24dd40048c8f1a56032c01981451942076c69c81b302f61074690936f084e4d6466980a71a8208a422080d315662ab467f879e883b13a421b8ab2879b15b42b585310a3a306a0bdc5690ada15ac5588acb0a322b32004c4710096172c1dc8471257234e43288d2126ea34ac274804b0b96331465a84ab0992329c096928b07ce4dcc63b802d0012161c2d885b5091a350465d887520b63f843ce825f25aa33da004c4710992329c2e58cb5257234e43288d2126ea34ac274937318ee00b494583e7083a04b42558cc5072616342b580090d1618b424687d510ea08944ca879d197610d4640400988e2132465385cb196a4ae469c86511a424dd469584e926e631dc016805b25160f9c20e88b7025a12ac62e8cc50b1a157c0048d41089e1234672887510da0a143ce883d0c0e181496a83cd0d7a1dcc3718679270d002645f86511a4213a41c9856b0c6e10d44ca87d50d1a19446908435025a13a462e83930ad215b42af856b0ade306c6108c0d02f60f149b9885918ee2974016844d015e0022227d3751a561a2c34385870992329c62e85cb0b1a157c94583e726e631dc67282850c0e18143b986791156235c3718311255a32ea20ec47126ea34ac2648ca7025a12ac95c8d390ca234842e58cb510e620cc2c5928b07ce1e6c025839326e631dc672805b005a0a143c78087014e40820bdccef0ca234842748c5d0abe15ac21a9377083a113c057937318ee29740bd817d243e33dc1928bce906704b498247a3a0b2348231bc6270c5220cc69044718bda11c466344a98ada15ac250c693095111c62388d07094232d43b18637090216cc01d83ab10721ea469c87a3212a047464780a90156334c9b78d208f4700ec84a80ff023a323c0d9843d019918de2388d07094232d43b185b300760eac4188fd1198a18dc3d14c9b91ae1b8a3d1c58d0c0a342c65d827919c918de6958d07028a18dc2658d390ad6339433d8d4119364d64690463788e233143d18ce500c61d9c10285690ade19ec6a085c50e76195c23a85990c6e026416c8258a12b15a42b78474a0d30b940894471996a0eec2f684091a0e12842388cb49a8b1a5498e4cf98d2a1ac2640c0491fc217346858fd5255a097c64092d519f1215e2588d2a894312842558856894312842588d06894332842504d3590861f82250c4ab094234e42578d2a9a5f00b496a4d19826a057268bc5cb1f6d34460e991509a170a348304ce9852242ba66dc7e50f2d33662d085930cbd332605b82be998f329c0658c8f0ff7011c0e987fa995715b42b79354993712b42179340992f0c9418148338ad615bc05c842c8ff723e407147a38ad215bc237476387d2341a251c2290b624b321d6c1f90eba0e3a065c3ad26b2032c653448189761282065c0cb197635041d6855726de334c24084a31a0e1a144198d2b0d1a33bc9ca8d39095a0d6c3fb44a3890234f468384a30b1b174c2e88cb4894716c469c843f006e0e4431582290b1a1f5c80187a3105e4aac29c88de890303142e782050ad207e42b793730ff5032e1d68d3d0ec6325c2408cab0946032c9b88d348947)))) (q (q (ReplayFast.packedGroup 6 0x234c3df886703e2457c4548183030e114c09480af0dfa051c0a580750337066c3c54e8f8356068c1c04e8786d60c1a6bbc2131aed38a60b3916c9aef1afc6b7c775269a15ea18bc19121a50c4e33994248563053c18b41958b9a505c0ca8d6f056201cc3ad87651c320e3c87a8ba903ea27a45218d77175e1dd49259269169e227c19b881127b60c4a6bbc75b0eca185437c4d6f95d635bc5d793d90c910c4e17883129adf16fc6b6c75b0eca1be2158c58f05620aa414f86150c2e17045d78b6d27b6505475242b18eb62bac70c90f513d2290c03e82df1ad6496459c93d90ce62ebc3098476832b505c19e819500e60ac41a88357148635a65a78baf0c07059c3ad82f7030e061491f820b029e2ea454885f3a06a2e42251d1e317350bde35f87b70f7e205446e832105e62d741be8bb105eb1db437142b1832a505c2e682f5245a0ac2176d1ef06b10ac62e69417032a180c2c8858f1ad20ac4234867485631734a0b81950c0603fc17a8aeb058a0bb41ac88030bea3f4c1628baf15d625d49a583251d963b3474a8ea10be618ac15882f7094535a617a8baf15d62db43008eca90a3003400a80a08c0727a457582df05ea180c2fa409b8ece00fc04d885121d5180e3318baf167219cc5c489e914860d641c48073067a25c44ba85910ece4d2c03190c106560b4c04d8207001a011401f860317521e3c5be8429038e4e5c54881471c65180e75886031d290bd61c48aeb0ec21d9c3ad835311fa290c6b485c10c26028c76680ff05ea0b1407982ed2822202401f8041106e375c7178eb1029e237a6b4c7610eb61d9c1a988fd15d617d6765826d1d150bd65218b4f0b2616442c787670cea2ce407a824527ee3a1c1798b5d06f62a440a38e2900823fa20cad4170b9a16fc1c4833d0bea097c1a883570546290c5a78baf0486492440e88a305ea06542368ba91a8f1dd4641c2130af506565a78167070a164c2c7876713d208440ca8b3904ba03a4005801500d6019c103818b287607c4641810718c906565a783850ec20b1433982d3059e0ba45c493f71006159c0758fd303e2062c1bc8b5d05e6065475192051d1d0bd65a78243249220544698817101e20743df85910b1e2db48cd89e905de3b0440194151d7a0bd433a825d001601aca2742f58b1e50545b686bf12ea0b3c2e583130dca0bd42f884a31d2117d619e85f51a8e290a6b2c00b257d351e5d78aeb0b22163ca258b6d1a8e19d459c82df08d227a26a3caeb175e512c5b685af058a351c07f82ed08da20245d488370eea084c2bd889f1022235c2e583170dd2053c0a58285075635b26a3c67317120b145758baf12e225d433189e900fa35dc6ba826d1ac64d2c6b285cb1ada180c5d4943d16fa10fc6a346038eea48ac8fe919102c6059445280b1007646f22facaeb0712163c1a98b4f148617d459c8257048a3a341428d628beb2d3c575833d12ea164c162860301fe03cc17693f7100617d45b6846d17521a9c3558bb117221dc40a79191050a3b2a2fac0831aee35d46b4826d0bea0bd46b184a326963592301cb4f0dba2bac4ba85930b5e27a403e8d771aea09b46b1934b1f7a0b4c6b2944d1ade4fdc1f385d11ad2180c17a84a31165513ea0988b6a89b2db44f4807f1ae5512e04186011ae93a9e9e2834d28193a967528ea71ad551269fc834d23d1511e4f382e515d1511691b8b7ea88709ac7455441935a48ac4f3543f95c60b944f04e979d2e3b12a1ec0e103b21e3aa1dc1c501b550e62c8858f0cea11a4a0dd41b05c20b944ea54378862232a7eec0471fb950d651782e1144550cea1882e1164e50bc59b543195b22ba4a17c16722d550b6542864f1529505e2df9416a8570b8c03f8a2ea853051c97054278016504aa12cc8107ba005407d8c5d22ce0dbc16a4fc79f8e091a816c5d700ba0b8c10882471fea210e3f5884320594c5e123931705cd508ea0494218ce611caa08c0a10ece005403094112739507e195825aa83b2dc43278b60a83727241718ad6a8331ab457154178b9a503aa0ac45d00de0f82a09c0b5038a038aa08c36f22cd503e766867b1d953af67698ebd1aed50364d682e3145d502e59382e313ad50264ed82e31655501e56e82e513b550166b98eb107d63ae2423c3bd2232135444088469d4f0fac753484b909615eaa01c7bf10ce11540f08182a80300b46b653ff86de02fc8b353fd86de0b0275ec3ed1d794fee3ba93baa7f326b41728a22a7ef1d9c182830306d604e410353f5814e10a29f9c1d701494fc605b82d4a7df051c93d53ed829e060a9f5c57b029e43ca9f4c37d060d4f9e1be8aeea3d347a44f553e5828e46429f1c1470af6227c44e87bb0f8e060c0f281b4a7c32a441bd8b5ca09711647f2904aa7bf0dfc07053dd828e06fa9edc34d14854f661a78a42a7af1d9c0e98fe8a7ab4f143399036a7a70874760cec127a3080409153cfa146021a9e6cbb106fe2a429e5c67308e94f2670c8474a78f0e3c0e680e0a78b47ac4f5503793d629145a88b8b206e059c2b3837f06fa2a4c9de8b5ea7872cf417189eca06f2ecc81b89eaa783076407053bf85ca17f44f553bd828e480a9ddd37f0af54ee60bb93b784960ce29dac14f15114cde3d39336a7670b944dd4ec18b22163c9c38123116e03cc33a4eb38d7e1b9a06ac0d51d6610d475740d58862) (ReplayFast.packedGroup 6 0x71490793d8836303140d88ba909460dfc1be8a9116ba083c820818f22c211c2251c1b11752026c0ca81a104ea2ec43b884a31522083c06293a520a5128e10e85950b22163c331837b01ae03640e28b5d241e1bfc33a88b702de19842518b4e8363026c0ca81a104ee09e406282e103620dfc1be858b14fa2cdc5968b290eee083c298818f2251162e2c8875b043a0df4343837f21ea163c875939d283e4d0ca0980470b7e06eea218d6083630684170819504ee09e404d858f0cc606c40dd8a7d167a2cdc596876f0c9e4e6490541bb818a16442c787610cc619cc827944d21d636ec5d68b810eee083c29890e3113a1f1c2c581bb037a2e9c0c581510a26506425d8b94a1d71d6c10e90f5007e038ca0980b7283e43aa6ddc5910ce6413c3b08dbb0aba156474784bb0a2536ee2c8904f283236ec5bd8b8722762e826ddc5330b7e36eaa26ca8f152a50b454287770a5e19fc46688a321c6084c50c54199d1e14420d8c37b01ae07140ec81d3241e2ca459e8b3703622cb2907c21d0eb643d4079941f24c1410629686ad1721068604d875b21ea2bac062809b032a16442c7821d208229bc9078ae903422bbc1be868727b203fc2d7858f058a4e74173941f100a504c3ee80290471068657580ff0b2216bc2c781a104721f7c40382e7058a4f66235867483434f6419e803903422bb49f881bd837a07740df53f18ede1f243e688d711da427c393874927e14f6629d8ade834300e4017876f067a0d4c56c8a230416059c0bf87b91186068456f520f818a0654575904114de1ddc107920f06fa2b6c0c791290a5a5062907c0c514de2bbc1078a2323e3051c8295085807208e2820c37b06fe07640e98adb15de2b7ca0881b18c9e1dbc37f852f22964a3c74081dd11c60c3c82041a18c9e14ec39340f78ece05bc0d0820722ce067412980268137065404d908501ee09dc130827904ea4afc33985930eb61d944f48b890ace03ac8f88e19071e2ea40fa821914862a440a3920f03622ec45a7837d066e4e4c72c8d59080e11da8f8d08501ee09dc130827904ea47c454889e9257e19cc5c493d91752159c5218147289a2ebc8f6874503123fc4372544d828e08341a98b4f02ce05fc90187b70f722d7440a88c306fa0c8c5d887450e92509439053d981d6159c521814703622d3c1a98baf0eea46420d8c20d070a059c0bf87b70f7a1eec40a87930f62227c191810d0e8a06c487151f184ee09e413a837b06fe2ec45218b5d0dfe27a43ad821123e22ea43b891f517221aac85d8baea3e347c45d7876d206a2e44942c14f23d947c61a99275169e2e440b382f3029e47c40bf508581ee09dc13a9285210a38649ec508585ca4ecc13b826104f209d49fc8147210a275c1a991e928971dcc8f653d9a7f24ecc17289e727b21ddc8c786ab13c1509628a878ea10b082c0a3816702fe1edc3dc881511860c74933832305e6278c3a489d906fa4e8c84285150a4e14e44f289e1092249e2942c0f705ca09dc130827904ea164c3ad837b06fe08644ec93a3071e1bfc9fc85bf250a279ca1283532835510e1878d9aa84b27643b087670eb6275c18182f31dc623f46cd52858ede084c8fa89e10d5642ec8f451ed8dd223743df81898312077c0c250bba50a15ea07bcaeb23da4ecc2df875b0eca42ec70c8ae90df203da85dc765217503de57680f706fa1ab456d8ae3031e054486940f781ee4e8a85dc33d276627241068a23028e5094574944306b203ec57693a30ede1acc9708ae502ee42ec3c754438b7e1aac05293c72877373433d8dcea84b272490793a306fa1a9c3568adb15da2b8c0c790d2a41f0834299920b20a6227c44e81070f761f1c90753ff83ca06e28f6caeb06fe4e8c3ad837b15b61bfc4e48219071e288c9ff8ae923da506e81a86b2a3db288c56d86ff0b260d4c35591ed15b20c0c9f98ae305e6053c56f864f1ca94ffe10891e70a5e2b7a9e3c0c915bd3f7689d8ae681ef14cc84a8ade81371d6c9e38195257e3f749ff827904c209dc2df80f72836026c54840fb8e7e1e3a04dc09b01f6290aa0dc3890b1e0714a0f809b1b0103de2df827704c209e47ee82e501ee4ecc04d93f901f7051c6b040f78b9616fc1c48fdd0b2a164c2c8858f06fe0dec0e281d90d0e506c359941f05aa38ec6c080fb01ee0c3c01f80271dc60504265541f8ec21d9c3ad87651fe6437aa0dc9d906a6275c181809b05e6366a9ffcaeb257e03841bf837b038a07649d18adb0dfe1dbc3398ae127fe27228f6c6ab22362b8c8f68ae8a82f20648d050538a66482c82981bea7ff4fe49ff94118f1e2ba29ffc2110ec2198c8fe91e70816146c2888ae6a7e319ec37053d9a7660b949fc91e913ce051c3b99190a7674ecc53752bfa8362bac4f482df16712f861f080fb05a929a66ba806f0ce63202000c00107512946534834d06862942534cbe1068229a2902c05d132946f629f878e9d8b02d4a1d41a78172037a0cfc19f034e0e026ecceb71bb210cc762485581e60e2442a9410a17712ec271409b807e42ec04d4297852e4182860c1ab06f1035606a8ec51d6e10bc7684d7580de09626b1cd6304da35d27f9c06b283d3eee02580e29d7b510c6b94ea59c6219ec7194e958d7e3fcc8cd4e9181ee4fc23c5cdb71f7636920a5c1fd27fe0b5203ac76d01d6159c10886e311ba)) (q (ReplayFast.packedGroup 6 0x40e022861704be16442c78675058a040c084867b048e0a449e4424787ce16bc12392fd0fb61f949ad8403055e10fc77042af9dda06847c042478b5e377c9ad84031c224d2498781a08213040c2c8858f0cea01149e482c50c2e097c2d78291021200d49ad8403269504262d78e271bc24d6c2018e131c1a38f490241038b22163c33a82c5008a185c12f82350b5e0aa4151833d06a20d5c16781030cf64d0c3ed87df1fa6201ca108de30c564322081c5910b1e19d416282d30486164c2d787610ece1d6c33187650f0e08e43ed87df1fa6201c173847504424f549fb82af0206041c0848c7d18fe360c6ce909b114a0d746d884290182091c86f4c91a4922d12157c2cf04860b143b087670eb6198c3b28c931aa232446f28df9020a042c4528e1d0852029c06082af21be0d74123c1611a0607c451c8b45103a4922042ce1908ed01162df825f0b2216bc0429009008a19ec12392fd0fb63f4c7ec8473089619cc22c931f057e3c3c90f82c71dea0a4470dce1908f1091e33d900904be16442d78247089619cc22c82bf1c36378c05885cb0c524d2470587db08624bba123d35b1c22097c2c885af0b1e1d9c33a8477058a386411082911bbe052c02e85d700c2091c04e87e500524cf2022c0852012097c2c885af0b1e46cc713803504721f6c7e987e51fb240b49ad8f9f089619cc22c82bf1f523c1c7898045114a027416380631df93c1e0558f911e0e10cc9654f9fa6b63e7c12f85910b1e19d423b82c51c320a440d08efca05b01cc12f89db146a5024339936b08ee3e7c70c8221067a0a441a8835727aa3bf43b9902ca367508c2fd84791c32088419e835106ae4f52042c25f046a16442d7858f05520a8c1a8835704864f6433e867b26861f6c3ef8fd31fb2201c8d994210cea0974a0593c50896015498f867b0cfa16bc22c88f5010a36baa10c2c5059e0b9c90f81071b0946ce1218d4f284611cc33991b2a7b308d4151824305520d5c1a893d91b7e389c08389ad13ae27ac9fac77311e94f6611a82a906ae508ca1085fb27894d2e11c87db0fca0f9c7ce934b1f224b44770534ba40a3bea9a4c23925fa00f47055301a6021f6a1e0c01701390efe1e083bf048d3c1e7898f0707d23c229a1c23925fa00bc6a750c9a43e229415993f51c351e1e01780351aa1118604d819508c21e1c039875b01c208641c78d879b0e290a3c3d0c90c2e097c11a85af0b1e0aa4151833d06a20d5c121878704ba0b14760ca4313d22d3c5d782e9042249240b38805103a1f743df8239005e00e40bf44618136065486485952686024476090c9268601cc2c8858f269219d43b3846708c2038410c9263040e3a9c9e2816126960b8ca20534b945e48ac59b53498eb600fc07080df04323a44148838ea687432430b82350b1e0aa415183510f0e4d0c12e47878ece002c00a806700d6036c10c8786a68719cca1e8474a643290c03f8d87867a0d441ab8d689b07361c1678d82a4370bcc4ec520f945e492c59b495192a22d8c4ed8b4116e20e1435f816700e946cea15940b278a23d44d650c98eb6038410c81d90b0211e2770c03d241d3b0601f80b52192486a71ec03d264106862eb93488137065404d81a1043a3b049ad81190eb643d49a1827904c238f42368095080e100c77092d116f93b86039833d1dc20d648f78ee39dc64b4451b4ee39f624b4433e8b7b26de2dda770c5930ec21d9c3ad83530d5623f49fb91b31dc538f69a1826104f2087476080730eb643d42c8858f1c7a2db47708675229a11ac22c8b7d17524d2c9d2c33d06a62d3c52181671f8245ac3db87451ecf20541914ee1843a3b0408c875b21ea2154020804516fa3d9c2c987610ece1d6c9d24e3da686098413c821d1d8201cc3ad90f50b1e0b8471e867308d6116459b8b2d229a1ddc770934b8c463bf46ef84391de93b8619e8353286650d271ed34304c209e410e8ec102321d6c87a85910b1e1d843b3867510aa0034020804508de38f451b8ee111fa0d4c7b3c62325a138f62c8821d1d821d6c87a858f0cea21540228041001604643c793d906a6188c39f86b3095640d41c0835b1c7a4e741b48ee29c7b163c9a593271ece373471e8e650fee3a0a7b3c147061e50b47b353d98eb6164c3b0876711fa4fdc2df8ee29dc34e748b383691dc13b8e71d830f1dc54e961a988fd27ee3b8671c830f1dc14d0e10e8ec100e61d6c87a833d01fe16bc5759343287211b41628ae914460b9c3bb88050fba08e401c9190a6872bac039875b21ea164c2c885af0b1e4d0c33a914d08d62ba43bb93a515da4f6451154199cf60c3c7af53d995d20cf410e8765245650c40b0833b116e3a1e09e8e86a74b2ba43bb833d06a650cc51153438eb643d407f82c510aa0b9c01488050fba08e2968cfb11c4210fc7c552a78276129a907ce93259936ee01a8dbb25a143ae01a80d11b774a9c11c4d7b81ae07149074d559ece0c3c74146618322473c90444a39b723e341f58f9c83633c241f68f128343026c0ca85910b1e068413c826104ee06c4235867509461d6c10e90f50b22163c330837d0d0e43ac2c5939d08da002c02393431aaa096a330c4a30eb6087487a858f070243ac236858b0016011c330825b264e35561a98623037519869ce8d5506d20c3c6bd458b81c6504c05b941f2739128e2c8858f01ae) (q (ReplayFast.packedGroup 6 0x60c0b3816915e9273e1098211139d2c963ba8b249f2f2eac5ce877726dd01162e280449f031c7c3a486e2862729a418942f7975e2d3c548816705ee082c7844f6d8eea4f927b4c5fb27413c4e8fd87d49e1f03cc3ad90f50ec21d9c42a88fd001a459a784c1470305254656e82e1165525364a689509e0f279c1718b369dfb459432e4ef590860682776cc7f16a13b9e3df88dd1d653b8e3b8852b21c53b060f9850e9c7b45d422a4e1b877a37f470d888703c2219422a4e1d842e22da70dc1691bfa407c0c34e1384260152708d12f0cb938360b884a69117059c1de86c709aa221c44588650f8244940f081869c07398473483e91cf538061dd91ee9bfb05a46f248fb83ca23ea6fdc167234137e63ba8de29bb7051c6ed4de5877a1af426a4de38426207a6f0c7770af5377e3bb85729bb7082c8eb81829b6314c48944da78ee64e7a6c3c40f08a536160f584548f1742443c54d838bf64fd26b4c14b040d35467488c93a4c2038a0cacfe302f1061602393d681370dd41034093861e0c72045c6bf068e1b9a02ac777273215ea022c08b1486024c2cb8045013602640ca82350c2e0aa41ab80930b2e011404d809901162ebc0ca82350c2e0aa419e805506a20612648c5350e4d201e5ca85af8a5e2dd225cc57b113e226c40c885f08aa32445c5408b8b2e026c04980450132065430b84b90b5e097c07f83e701161e1e6db867b1b71022e017808a8973165c0ca8235008a026c04980990c2e0aa41ab80550972165c04d80450126065411a80990c2e0a8c1548351067a090c2368bab169a1dcc301d2490d7e205498444b98b2e026c0228093032a08d404c861705520cf407f825f0b2216bc2c78777232200e411c87df100e4d9417340558b2e065411a80450136024c04c861705520a8c1f380ff04be16bc2c7802f04721f843ef879b100e021c1738055058a0d4412e41b1a39a060a049c597008a026c0d880730126290c25c833d24ca0d446b441858c062d3a049c597013601140c284b905a61d6c2cb8045043a12e404d81b105220a7404980ff04be06542c885af0b1e1d9c08e811926b611ac33a82c505ce200c40287e50fba08e401e8039006a1e1ca1d8c930765353e3278fa499933fc40c341858b2e026c25c83570362165c04d84b905220a74022809301fe097c0ca85910b5e163c3b3875b043a061408e811926b611ac33a82c505ce200c40287e50fba08e401e8039006a1e1ca1d922f19273f8c81a8156830b165c25c809b06a206c425c833d00e6065433181851482291451887770bf61afc37388dd11b628dc451882b119215cc1fb843b0cfd06160c28b51175631fe0b38c7d8eee45aa0c2c7730bf631f45a686bf02ce1b9c46e88d30f7e20540c2830f064131f610990ba91a33da47008dfb086237f20d8c1b111a212e42cb8d87013523460d88597008a03fc04d825f032a16bc01782390fbe201c17748a59b7e36bc21c8d4e8f0f376c0d08e028363165c0ca809b046a06c42df82a28363165c0228195013612e414981b127a512e62cb80450eb643d2230c4611b6210cc6a84461886236b220dc5d7079d0d7621888d08363097c11a85910b1e0a8c0d882c50cea3324225846b282a4dc4169835d0cf636dc7d18f11072a16bc01782390fb63f64112862b0162106c21884351f16012c1d98f9b00b61e147d684c5097239ec0968faa86bb36e49948fb085a70cf45b5926506a228d45b78d77168106c611a82a301fe097c2c8858f023e50549b882d319922cac59681b10cf60d746d784310b96369a1aec5af08c10b4e2c893710b1e505412185af0eb619cc16782d30cf60d74230c02f04721f6c7e98f11114a3e8a1aecd851b5e22947e987db047200a401e80391b4e35841d9846f098a1602169c59126e216bc1ae82d31b0636c44528fd30fb608e401e85cb1b510d762c89371036316bc6dc802f04721f6c7e9835d114a06c21aecfa907da3e5a169c02f04721f6c3f08fd30f36021c02d8f09114a3e5a084c02f1fce0fb402d9026808b026c169819508c201144f4810906b90f4e3ba82e9830e091e7f886e28213290c039875b021219cc59c80e9048e38641c78ba904322a4417480c916f90ba6108810d0f5a1ec43e388a124162ec482093dc848f0cf41a8835707a50426521821100e6185c11a85910b1e1d6c3b2867517120b143c3935b0806091c15086f904962ebc5a7924b02122ea2123c0eb00e6185c1f3825f0b5e198c148824705d2043497e87df0fba1e247e892f10c0a16242e98653087e3b9a174c7ab10be115497888b910160ba23c3c61707ce097c2d7935b08061e1c11c87dd1fa240823c3c03d006a38321aec1950136118402282d30c2e08d4154833d06ba0d441ab8a4307a72d3c5d784671aee2ea21aec5af032a026c2308045046a0b4c30b82a90546090c2c8858f0cea0b14125833d04be0d5c7604103820608e2169c1950136118402289e916da4c8470d42af82ee0ce2084c2911c31040e3ef880705d101163ad825f046a163c3b280450c2e040c339810900e6024415782a11c320974169867b26b6100c37c91ef1d4e3b8a169c67307ce16bc3ad87651c46100c22c86f91d4e3db47b48ee0855f19cc084807306a20d5ca0593c508ce483c17189ad2496279a084c617046a163c15482a306a209741e985cb0811) (ReplayFast.packedGroup 6 0x403e3ad90f5008a08f4338861d06b2403c19e943f148a2eac0a7877726ca4642a1fc75b043a43d4022823d0ce217f476582611df2507c1928f5f061e39ec0e180a4a01f0cf4807543b84c23be2a03c07304ee0a1481781851c614fe634986b4a7471dcc2fe86e511ba235445187bf101e4a04520814f264b0ac413b8188a50337846ef90c5042614ac50c90bb86fe291a807ca3b171e2e4c10987751d0717f485d4893913e235c372481f86fe02920b2c75b0dd2087487a833d01e603fc162876715d6288c5748ae305ce1ddc1098809029e46443cd927b00e605840b2902f040e021c01494128dd319cc3ad93f9103e088437492d5206a1e3c28a853f1d06403c4f48b8916fa2ec45488ba3042201f407586fd0192103444c88930219403e17293a32766277c4ee913b13c93a0e5758ae115be2bbc7ee8a6e8dd3207c70c833d27f219c4a1f86e906a61e3c77e851527e64f0480790491d053a9673e92811b953a0e022823d28ba19cc3b086630d421a4c74189e917122d3c5be821100fa159c075814f070a059c0bf87b710be1e4c229818b081610342898ba29d070b949d189dd029e193c75282791d05403e19e93f928ba19c457589c915b22b7c0a7816720920844a1d86a1020e2bbc0bf876f0c9e403c3dc46e9a392207a372c6e90e8a1b928e4c78f204f1cfc359481fa8ba207c351881f204e511a40fd3f9288e084ca03945d0ce201143ad943f103e18748e4932513d201f4a2f838f04321a8454891751761517e109833d06a62d3c0a7816723ae4f6429693cca64b4fe4a1f80450eb61d941729325071e07d410c86a10d261a5427193b3208202949d18e51047a278c296937d061638ba992c33d06a64c940b389d6a393084c339945d0eb62bac57089c91bc2227c44d889d0f76217c3e387d507765194572816928be0e3c10c8a6f029214b48e48180a8cb1d94a31c69309bd517e19e9462a80f501c5b6545d8cda19c402293bf28920b944b98977212d512648289030b594efe49e893f212d409e9fc866d0ce20114a24821323d24bbc44f88d70eea0d3c813945f05ca4efc4f186bd0dcd409e8f4821325de227c3ba834f205a51741729026a8bb2414481945d13ad51269fc82130ce647a4977889b10be19b433880450eca24f45758ae1139224fc3ea85ad0776273c572944904265186977889f11ae113a4e7c49309bd207ea3093f9008a207c1bf823d2082029473e8e7b1c5e19ec13c8aea903f4fe4a23943f008a1d6c3b2881f0df20cf41a986b7047a1a4ca3289cf24764c944f48bb100fa4f62992c2132649519626f84e31f7a0584a318e8d07fa4fd2a31c21315d64c963bb93ea903f4fe410991e90eea4bbc44f88d7103e4c941a79463247a2e6a992d1e927f2084c5758ae515de1af4a249324903f084c33991e925de227c46b8775058a198c40f834f205a518c5a789e917122ec48f780eb0a560eec8745463a77e1ba240fc21325de226c42f889f10f61dd42668aeb15c2272457787d50a560eec77a881f15b2490c23d814f0969518633680450cb5517e4f48b9b00fa48e2813c97312ee409ca2ec5ad28b7124c80053f9a7f2290aa23d4471751273e57589cf144547a68f48baea4b349641408da0a87f50fc5c854538ee2514a9e9c7750a524f4aa2cc7750d7e1b8c46e88d31146219c40a857b03c2077c22a81a10645515e64d889ea8ab054425a521f8d7e487aa29c52f0ae544a63b086632252435457354518a5214ac5c0544f913e227446b88c30dc61d2484f42df93c20b7c57150c9a1922bbaa26c4411c0d12de82084b69c1b139470684dea88702ec15f5441a32e4622a1ecae115da37f45725439831e1232a19c51303f6139aa18c14f14ed2c260a78b089f83059c7e0542d8426059c8eb54238f8e123271ec16d1c79326e35f8c9aa8431bf40c894158e421f3c0dc487d8a6a0e8c0a7887d0e494fde29a83a3029e324443ec4b710fa23b271ec3bd0d8e38f243cc5350746053c43c8182a7eb35cc13c8db6a7cb059c9ec53dda6d60f741f0800b00d24f7462e4d8184f209846c053dda826048a9ecc77122d54f5e5b98e1b16ed4f4e9a68572a76b082c7fa53a18c020fda9b2c28526b709dc76553518eda14bc10991e70e924d42746c28504d609dc7464879896e21e43dc534b84264c943a491f4a69305240de53438a92450a99ec6e30e921c72990c9ed13ae1db435f9320a653082c0a392dfa5be1b8a990c7272613326c47452ef8eea15ea965c0c91505487e8af930886c720541b1520fa19e15d21b1c821063a0b1c1b1520580ea2a528ebd0f30ae947362968211069a1dd447d8107231d23ee0a3834d0eea23ec93d51b382ee0cea8bac147241614cc44f889d0f761f1c0c081e50919459613b8e30a2532bbc56d8ad915d22b9437f877123c543464d682df145d43264f682df167940963ba9024a13705b426950258a664092748ce9122cd2b1e0a3814f158d41060a393b4a06f2d3c9258baea05b059c3dd88d7030e0a14759502793d22d3c5d78aeb00fa492a810cbab068e2d3280fc3411aed3eae3bb838f067a40dc7d4c2131aee15ec4eb889d11863e7c53f837b06fe2cfc5a986ff0e3d3e7e109857b113a1f1c0a3927b2322079408381b4915f0e144574af5a1a2438a4e7c9cf15ea053c5714af595d21ddc2bd889f0f76))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c12f8673058a198c18b80ff21ea0b9c19e88031fae1f947878f11947251645184f0f9bc6084c9778b47113e053c46b86e5253a464218bc7730eca03dc644875b0ce63c3c1c7820903ea08642bd84e7113a126c3e38317147628648ca8a3e862f378c5a38a7f1696052418b4f0f8ee60cf47878a3114761afc9a692809e1f1dcc6f1821313ae2d1c97791cd113e29fc46b82190dca19ec7d54d7b8eca3224266875b04be19b43388673058a198c4b78e3b0eee3aec48a8d7b0426090c77a92ef1136217c3ea84552892039c87a8e830b5a004c1698c93a73a026481780b71925245648a89190b593aee4bc897b0b5938ee4ac895b0b5925be4b5896f0b5935ee6bd9097128a378c48a4d7b9232378c4a34c8986a24ee25cfc03f01412e5e33680451f3619ec32d8f9c970b084c977902d113d22c6109814921e6431242ac52916f90c4e7bc82791d51067e5c28b7715162e7c89d8b9681ef011433880f707ce1d6c45890f5043a3a0c1898855033e246484b86a31486288c2ff867314720cf4022823d0ce20f9c30f8359148a3c443b98a3d077a1af475d86e704ee23744159118833f2154338875b1162087407b83e706263a0c87a80450c3e32244bb819f212e1a8c3398b89067a198c1ac8baf1e22386c5cd4c8990aa19c43ad88b1043a03dc1f38313008a08f474190f50c3e35ec0418e3b01ee0114458875b21ea3a0c338821d07ce0c4c42a8d7b010617fc11e861f06b24fd42c58ecb064a3224a0c4d7ba77e1a8c19e867306b22bb478883d30ee62b94a1e88818d7a220446986e690ab1d6c45890f5067a011411e867101ee0f9c30f885514862bac5c8819f029e06243df88dd1af62ebc71dc3530be935ee1e986e490ab19c43ad88b101ee0f9c022823d21ea187c7cb835321224d9407b804511623e5c84885ff0eb643d41a9823d0ce20f9c30f87610ece020c6bd88551e1e23f4020837b208238ec1308e30a1231d6c87a83530ce208741f38313067a19cc3b28a2315c24efc56c90911116518c57250918ce208741f383130c3e403e1d890909f2f1d6c45880f721ea0cf402280ff058a198c94285ff1f2e291451d900f0dca237441593a1074628da7cbc5ff0eb643d41ac8671043a0f9c189833d0c3e19b43398663010635ec8658855007e196c8f792d127ae2dfa6bdc671205e3e5c6bd9040a50b288c1738aed15c620141e987730fba4a14372807b11aa236c40788c9056219fc2dc8238a6cb28ec2fa900f9162011411e867101ee0f9c30f8073280e40bc0a88d7b14313e5e079821d205e06146b04f11a4860e7c2499096922f47bc57248b181ee1ba633983e708e50f4e2fd860115d508de9ad85f482cb0f9420440f78dd23a0c079821d0eb643d4022816501ee254c84b823716d60f4c3518add16da28d43ad833d06b22dbc2fe8773279a40d45b393b515050f4e37480f715ba28d402286710c3e08f40399407205e051c6bd8a82846f01143748e8301ee254c84b86710eb608741898b6d02ca43d43518a3504261ddc56e833d06b22dbc2fe92ef113e235c37386bd16ce124c92140f78dd211b40b286e91d06011407b89771752425c35180451486084c3ad821d21ea0cf407986710c3a0d645d7819f279a2e6c35e816907a5067e5758a43008a08f43388073280e40bc0a38d7b152103de0b286e91d061d6c10e90f5008a403c07b8919212e1a8c0228e831232425c34286731472245c19e823d01e619c416286630c3a0d6452293cd0bfa28f435e858b1d96369c16790bd04ee08dc7888f9b1b6e0f0c08e88b11c4103de3ad90f501ee0d4c0cf8045047a17d43ad90f50ce24122741c231045e4e722fac7610ece1d6c9fa88fd0b1750ec2fa419f8eb60874022823d21ea19c4039826b04ee40bc6bd858b0016096c74540f78eb6087487a833d008a08f407986710c3a0d649b293cd27ea0254741896b12de2eac5cc85fd0ee63fd4765820b04c22a3c77c837f01ee067ca0f4e83a6ca1d6c87a833d0eee084c7418f96a79b1d9c0bb91ef2002081c1cd8493029608bc84b500f82ca1d6c37490f501fe19cc162804515d22b8417393bf10121e6c3518a23067a2bb41ac900f28b62b92807c21325de227c44287bb0d7a05a426a922b03060f14016808682cb1ba40b2900f08da2db2807c1650eb61ba487a833d008a08f43368671201e11b430f8a3512a6253c5b285ad029e501c9a9943f16dd4d4e0a785fd2895463e8208a3b02a22862807c1650dd211b456e41658eb61ba487a833d008a08f43388165201e187c51a8b6d16d62d943bb814f280e4642807c045047a403c5218ba91722053c8c794470eb6517c87a518f9486053c3ad90f5067a011411e86710c3a2ebca03934b0eea463c9e6500fa8ba403c022823d0cda19c49a9896b12de29042d6814f287e511c20380f3043a40bc0c28d5ea88f0874079807304ee40bc0c28e2ea87f1d6c87a8353008a08f433687610ece501c35093f50cb223f4a07943b84f250ea9a9c75b21ea0d4c3bb9281287e22744618045123219c433689150b5a1a84523852b24b64d4aa1fc21d01e61d9c3b2943f288e058410384e51f7a052aa2ec75b21ea403c1a98a3b171e2d1c3bb8167287f084c3ad90f5067a19c4a1f5407843a03cca0354478eb643d419e8671042648eca1fd16b24f601cc8208d7b205d) (ReplayFast.packedGroup 6 0x88451c8915148a26b4518833d0ee603ac35f8755147a134c51d903525aa1e3c50c8a37148e14fc3ebd13b147d134e0b686bf0ce628e43b086630dc62374469888910ce2054269845324ce11ec23e840b048628fc0a585128eab386419e89ad0ce628e43b287d6833f1d5402b80f70ce613c470c8221067a4f543b98e19067a48ec110875b0cc6240481a92d50f1e145429f819f12ba0e145a289df150e0844a144b458ee62d144ee89ed0c9e4c825a2c2110d7a4b840a38925124248124aecb4514fe2d0c5a9913b169524063b98e19067a48ec3318901070a1afc4ae8b9d973a084447a4b9d8d7e23d40a7820b0dc626ec46a837b101e0c544ec496191ae48f24aec9e1170625744b0856700ea2e541bf837d151241049018b58920348ec4eb8b49168e084435e88f5829e4b7a3ebc7730d261b8c26f88dd0776219c3ea47bf849605dc87690008eab015c07b866d0ce219cc022875b0cc61d942788e1904421e3c19e8efd27aa4f043b987550f7e1afc8e49035139e14fc1dd83f9098e1b8c46e88670fae2dcc54381471d491f5e3ea845113ba10344f247bf9686409c4e792d50a7e0fe45a984251a9d1d562798e3b289216b4118822f0446008c4a2890105aa0e140b386bf00ea08044be84e325aa150425346e182ce084c1a093ee8787092c370817726d60cec1e192428dc303cc12582a320f23f0c091800d03ea459c17e833a89d3092c274460396ca17de249817589c6137c0ba83e089e70e7c1cd84de89d305dc19d9001078708cc1cf869f0b5906161a089d680af015c339855480af1d6c07b876500ae0d5c0c282d316d5061607b83570eb61d943bb818505a628d20c2c0f709e2498c10c81f3041219b43388673008a15ec44e87c7030a0d041ab926507860c5c4ed44b986ae0c5a1e1d26306ae086418b8f9f1505061693287610cc625144a38b4513ae29fc2d691fd08161a8c3498b470a2646545a54057830a19cc07b84f104be19b433882c5008a198c02b8a4116d62e1c4b68969169a2e645d5896f204248ec3b9868507860b9c4f38803100a02647e987dd205e4dc483c865b16f613a4121924911ea12e440e85f70bde07844338d870fad13a610e80f309e21d9c649814b0016003c91244b98ee6492447a881d0bda19ec3df82a31d2e3f9c0c343c39482198c10887730d7e0e144b4896d00ea2eb41bf9429151d015e0c2867301ee13c43ad825f058a198c2b0877700ae2e745228b8b16a205a410983850d8e15ec44f889b110a206445484d309aa11ec1e283c3097227ac98b90f5067a499a25cc5610ec2198c07591fd0f26102c27a818b0a262e9202bc777030a19cc07b84f10eb6097c162866309d203fc87a82e7067a200c40487e50f363c44109923b22d649ec016808700ae016c02c84b889d31ddc0c2867301ee13c427485610ec2198c51c8a31135a28f41c2816d0d7e0854075857b23fa227c44d840b110a22a43c984d309ea062c23d8513147d13a63bb81850ce603dc278875b042615ec44f88d70c060e3c0f98219205a084c2bd889d0f8e1d843318b451692275c53f844d23fa11ec2058513169613a427981470371180e07b84f1067a35dc3bb82130af6227c46b8b490d7a1b9c33d8fa889e30d448e8835f84963fba0c2c67301ee19c40228765030a498c1ab81f5062e13949b583e1001609347e1829e862f1d6c3b282d38c321be20c2c2d30eca03dc644875b0cda01143b08d7b16de29145d58b510eee0c5c4e7849309c607ec0fa8201071e0cf49ea8099205e0fe49b881850a26132c0ec90cc862f059c1a08b9304264faa169c6dd0ee6011407b8d7b0eca322433686730ec2198c30182d314822dac5c38b4d2042059c35f831713ce08740798099205e4dc40c2835f171e273c24983f909c6132c0fd81d90e7e4bea1afc14f0dc6500c46e43178d7e059c1c285670ee61d8433180eb04221f54431886110d2219440c88d711861f443aa91a103160d7c5ad837b06fa2a3c5d681910dc22e8433d849b0a1e145439342d38c061d9407b8c890eb619cc18b8a351e1e0b4c87a43178c06011407b8d7b0eca32243ad825f0cda19cc1628663062e13c407f90f5043a03cc04c82e7067a40bc40483f907f641e40c2879b0cb60a8c1218f13146228dc35f8f970926132c28a81d90e7e286484a8a469f2f4f4c51d4f138ee6084c25c940f0f0e00bc02b808689e315843b986630eca3c4c24984e302c207ec7878a39146226b41c286bf042a03ac3ea90e910d2219428a87d10eaa125c2788a3e9e271dcc7878a39147626b478992809e1f1dcc109857b113e226c46b885f1e1e3e5c816c3471f57378c92591b71d650c5e3018773008a03dc6bd876519121d6c12f8673058a198c4e78317147228c451d92811136217c3ea82e7135a200c87a87e5067a516218bc75b01ee1d940228d7b139e180c3b98c890ce6198c18b90f5043a03cc04c833d024606147d58243192603648208e689f57084c2bd889f0f7612e46f181eb27da2d1a18bc0f70ee6084c2bd889b10be227c46b8603008a35ec3b28c890ce60c5c1218f0f249601cc7cb8347236a3aca7cbcf0f067a35da787c9d70faa2d12301c77301ee1d9464484cd04be0b1477a8f0f14822d3481086029e1f133416280f704be3bd41dd80451af61d944e783bb0ee61d9407b8c89099a)) (q (ReplayFast.packedGroup 6 0xefc78380af24c608641e281f50eca138c35484c109764f0c29981471cf1066e02b940d278a0f0c783845100ae1d6c95f940d03364f141e18f070ee60d4417e419b80ae4f141e18f07281a066c228d01f2815066e02b93c50786066ca2d80ae878702bc02b875b0785103e59982e313c50f0e70c833d0442503481a83c50b02082c0a385150a9614fc9e193f10372064459a82e313c9066e02b93c50ee61d6c95f940d1e0e407ca05835103360bf61c78219078a3a9c1098f9f028e278c0b4927a837f19bc439419b80ae1d6c95f80450ec21d9c3b28351049e0abc0bb822f215a0bac335863103360f84272419ba57e0d448f78ea71ef619ec1fd8f78815f015c95f940d0eca02bc0cd926306ae0efc10481f504323c1c3bb83c50a5a0524862889f113a1eec3e3848d037e063c1e181e51162060408389d90682502c17e8336878b29f417189ba8787015c95f940d015e066c1df8f0706ae498c10c8209008a0c5ca0483c32816059c1e284770cde19aca2443c585c601fc43e8a7c8787015c95f819b24c61d6c1df8357062e07d402287610ece1d9419b8339046642b4175866b08ed0baea2485ad048f0b8c4a1419b80ae02bc95f940d278a1dcc0cd8e19067a0d44a0581670d7e2e720cdc057278a02bc3ad92bf0eca3c1c07b819b28160d441c781f50d2a0cda0cdd40d04261dcc12340f7808a1ad2057cb3105c6278202bc045058a03dc12f8057015e03fc1758803100a1f940cd926512e625dc84b86850ce62e2433886630eca2ebc1e18ba908da2db45be928917621db42fb8b9b14860ef44ba8971029a37f437488870bf217c443287d9081e11421e1ca43175e1dd410983c3173613c45a7834712c2227c97743c384262ebc3ba897312ee425c162945b169e059c1a386bf22d6126c6f1419b81ee02bc932805701ee02bc022819b14862ebc5c88b9b0ce62e24338866307862ea40a6846d16da186c1ee900f1c350f0e0b486bd04261dd42788b4f068e23d20cdc0571486015c5c880f7015e01144b98977212e19b433886730eca0f145d4846d0c360f0c0cd86b2878b0f145d7449ba03a4eea1e2c775042613a45a7824782ce0d1c0c5c6bf11e902be02b804501ee02bc521897312ee425c0c586a3175d062e0c58ba913d208443398b8901d6159c4b98977212e1d6c331814d048e2e6c0b486bd206a2a445be80e1251203246458bb10eda14ec70f89610a7e218c3e188ab174613d422942478ce62e242b3875b0cc61d943df849309c62d3c26f81f5070a1afc1dd858125aa14fc5d88ba308aa1db437e9176831725cc4bb90970d4627a41088baf0eea4bbc44f818b173613c45a7834712c1062e3398b8913d203ac3318211175e4bbc44d885f08aa0eec4b98977212e1d944e740af80ae27a45c8818b01ee0efc02b8a4300ae2ebc07b8247015e2e6a123c057029a08443398b8901d601144b98977212e03dc12f8671058a198c3b284cd0f7e2d3c1e287bf169e059c1c28211171203ac2b383e7048e466c0ba8bb10f6e126c89787931746064454843c582ce1afc48082f5176244bc548814903061edc40a885f0789240646e88d310ce20541e2c4551dea0c8a057c0af176213c40cdc14d06fe0bda057c057015e03da0a6c33d1c3102be3b686bd02d208443398b8901d6159c4ba89710cc613c45a78385068e258497088630f8622ac0948149029a115422980af0dfa1bfc1e2819a848f1db46448b4f068e1afc123919a8317015c02280f7031619cc25c847690fb14b40a48575105743c40c0418b975225cc4bb9097148619cc5c489e901d6198c5d782150eea15ec44d885f08aa227c46b876503162e6c9ed923c83172ebc3ba89e904be0b1426687bf169e40dc6f1807f1de9015e07b8057077e062a301c0130042038a269ce611cd20fac6af44979cfa19ec73d43bf8442498a0cfc67b1f19062e02b8e19067a067c07b84f10eb63a0c33686710ce601141df8b8b12f63aec5a88a4502ce134c5bf92891766062c81a8a928317082c0a38183224214ec89d81b9174a062c29f849689a7067c1df8a4500ae11b45b7804517260ec45bf84d306f60dfc5af8bb3288a1bfc43e44d397262dfc1d18a45029e029473043bf80ae386419e80f709e2067c2368e830cc60efc2698a37123228c451a8f690c9e4a2452344d380ae0efc3ad9035008a015c0cf83bf09561dcc07f82c501ee097c17388030fca386419e84f10ce211b430d821f1d0619cc3ad876527ba16045cb854b0a7e06844ae8d8312a6134c301909689a72a0c5b3820b28510efe3b980571c320cf407b84f10ce60efc51c8a311476159c35f86e311a62354269880f1432054418a86b306fa28ca1dfc19f01fe0b1407b825f05ce200c3f280571c320cf42788671008a11b430d83bf076220ac444c37f0d6522069f9878e90571dcc0529041105622042fd83a31cc922065a083f1150520ae5a18a8507e3059c35f820b11e90efe3b98673058a198c5b28b47170617ec6c18eb3077e3da446e882b10ce0fc4228843116e91f5e3eb8a468dd322046fe419f8dd2067a269c66306f60dfc519915f148d067e02b80f70ce6198c0cf8b6316de276c2788e190ace28d45a0833d02ce25341bf837d15064ef45aa419f80ae03dc022819f09a51d567bd8f6b087e37fa269c66d0ce219cc3ad84f11c32) (q (ReplayFast.packedGroup 6 0x62e057818b1751113ea0b87c28317062c057875b21ea0cf42278a9106fe2ec4249d35116f9113e3ad90f5067a1dd40a385f7063f14c45be42f784264bbc863831e831702bc5d7818b015e2ea20c5c18b05ed0c7e3ba8faa85ef02bc17b8a4285fb124c27142f78eb60e3c10c80af069a1dd44f48f9f1521062e0c582f706f60dfc19e87750ac2015c3b08663063e0bf45238a3306a21bfc51891e30d7e28f445790d5147d0c7e1bd837f067a1dd43b0831f06a2113a17bc2f708a302bc52142f7867a02bc18f82df86a20bda0c5c18b06fe0dec16f886514890b7e3ad818b04320e3c1bd837f015e015c3318ba905be26b451d8a471466085429586ff23cd0b7e3ba833d0f7e0d4416f934b2191062e057818b175d0f0e0839174867714e4a0a418b831602bc52180a520820d3472b418b815e2ebc18f8351067a015c0c589e7166e29045478b4d042203a41c381470dd2059c3a3876d03062eb43db8793031e0df45ad418b867a1dd419d8a19151229fc109818a86771dd419e833b147628c4a2b90c486770cf43ba80af17222d3c0b388b085bf0b7c598431f80ae4afa17ed0d1144503de3b682fc815f03dc05780570eb6198c87a821d067a0cec228831f08da0f0c1e28a31148a28dc51a86bf0bf613344798a46899b1dcc327939e863f114402b80af01ee1d6c87a833b067a1d84331831f06fe0dec1e183c5148228c45228a47146615843bb86bf0dfe22bc8f18a3f21aa28f218fc057015e03dc3ad833b07860f145208a31145e28645228777041e1334523837d1466063c18f857a89d307ec0af431f85e6227c44d881910420c7a266c533212a28da18fc31f058e0d82228c057015e03dc19d888900ae02bc07b875b06760114228837d07860f145188a3b143202945198a370a6e054417990272442394a228c057015e03dc19d86b28787015c07b943486774994a1a42fd841e17c20cdc18f20e103de07b80af00ae1d6c93283c305fa13a493a837f0336133419d876f0c9e4fdc39142fd843a43d49328353128611440cd833b0b02152c29f846b099a0bf489d8b3505c22b9a228c1470416059c87a833d030611443db87450ede205419084cd05e60df42fc472388da2542228c1470416059c87a833d03061ee43e388c308a213341be833b0a6e06e40c785f98e462b6a228c5390e4e193c19d43c380ae03dc3ad80af21ea0d4c932894302ce0cf4228877704260f0c1bf837b099a17e40cd833b0c9e14bc920914b22521bfc391c2e1165117e6109814f0a564dea1e1c05701ee02bc932845101ee015c05792650eee1d6c87a833d06a6250c0b384e9028e49f217ecae105c22cba175c45d09c903de02b80af0eb643d419e82eb16760f0c1e28b5102ce03dc1bf837b17662d7c5bf94450ede1bfc179836311c61c8c648852f172640d45d540f785d61d6c057805707860f145a880f70b36168433a8a9308d625845d542eb815e015c07b859b0b4219d423580af00ae0bac3ad837b06fe1dcc87a833d11120bf41e2880d166e2eb45ad924d169a1bfc17981670e3e0d8c47142fd88a217e426642eb815e015c07b859b0b4219d4235875b015e21cc02b80f70d4a1dcc87a833d05fa1ba444382eb1aee2d1a439c0af00ae03dc2cd85a10cea11ac02b80af0eb643d44ae89710d7e059c19e877310e64ca45474971867a21cc5a6495d8ee643d419e83c508a213a426682130be10bf61e282fd08a122ae0a492de85933b9c0c140f785921d6c057821d115623cc07b48ab808a1ac2409c5fb1d650b2602282c906fe1ac2406c7730eb602bc1bd837f21ea0cf43b0844f842615ec6bb889f101a235c86a844f169120365a98b3f16961bfc176c51b23cd0b263ad80af21ea0cf4176805711562cec5d58a9316a20e1c2b0821302ce051c4ae837d16be063c1798315102620340f8881505920c724b0c7770dc12576549814717561ddc5d9894d8a6617da4a1cb2705c22b62455c2ed0eb602bc87a88ab151e051c5a686bf02ce082c3b9833d25bd2406318865891571d6c05790f5067a221c3ad80af0ee643d419e81470bee14c45a187730dc121ce443877310e61b845a948879aee29fa439c2130ee617c2432cbab17262ecc5af88038dfe47d23dfc2130f7e2e540c58b528f7f15849a58b47243e2d62374cb8f151e0fc45a6418b82ce062a342c22f04660cd2176c0f7015e015c3ad90f5078a0cf41e182ed09d20dfc266903500ae11442fcd35106772b7c1708b2c85db015c3ad80af078a0f0c3b990f5008a0cf43b2820b028e1ac4970837d0bf205dc17685e11aea0cec81590008bf32ccc1708ae48bef082c871889f113a1eec3e393ff030517c629984f5a89e438a274ca6f05c229f2266caef05c22cf224dc5d90c35114657482e1166d103e318865a878b0d4487a42fd8eee43d419e819b05d60bf41e1cb3b05c22bb217ec57126964e8c577837f14dd0bae1098147116214b486281e5219d066e59882e115c502be02b8765257e066c931835703ea0baca0583370d2a02ba175c057257e50340cd9263077e3c1c3bb82190dc20f12057c0570eb64afca0680af081e05a40cd926304120efc7838357062e50243bb857b1136217c44f87bb04320f140fa80450ec21d9c3b28337067208cc85682eb0cd6051c0c0942b13aa277c0769124815f015c95f940d0336) (ReplayFast.packedGroup 6 0xffe2ee83ff0c3d4bce2de85990c661bdc30e52f184ee4a02977c05b0cf616c414285d107da4bca944c777041e4d8a27cc40d0cca1dbc32785230dfa19fc466884d10ce13e4942c1e708a5479e2e38656859f0b3c8f3517f85c645fa769c5bb1da50bf636882fc9bf70d1c6fd49cf8da2273a8abc66922ad4a062dc92fca4f71c249a142af8db20aba6bac5e91ae9424e31c93709a07159c6814b49a1262d22876d0ed1bc13b6e76d82631d3d29a62f18a68a4a31174640524984ce3b5a909c673073a484c59f52419f12387c2198fa0a47710cc7b5482b842620aa912c00f002e028290fc6390849484e00f9096a40b004400c80a0a4073a7479d82671db147d62de865aa3cf018c87f51e383f6143a8ebc0c10a0e06b28e8c5fd276944562f182569af31ddc88a86809ac7358c6bc4c93a70e322464951cd8eee4e6487151b795be4e6c57051b595b22ba4511924b15d93a360b38865841e05244324d818426475a6b1ce8d1b02358a769c5b70b663b4a8d0c5b50b7216ec7c850ff8bc609626bcd0ff1b1e35e46b350ffa34243fc74251a184fe099476d51799b1e09f46b35177801e4c4a6bcc27f04ce35e28b7cd8d1db2099474e515f9b1a3cec1398ed8a25316f430f51259b1a3a7413f8f3aa243367c75482651dc931761ee8c811916448427f8c5c985b18042ff8c2c88c716e42d88eca81cb118c07251219902322c00b84a6a1e700e46ad50f19e523c8c1f48f3aa1db1ddc9af4c138a3a304a374c3470dd1434e008801f01c543466f085fb26bd433e2fd868299171d942f08175191543363b392a6891b064428e848ca19737b479d8e9d1e0216d46dd50c99bda3c8c7978e9d08663b862dd8ee080f701ec0c3509f845e08b415250958eee45ba849c39b07321022414d20b105245e2408c8110629424672b8ea9061e3d0a7c3c3eb1c0d3e1631c84590849208e41191a09c1346840f283649b6308546d848e19c123e144708441087a3e1a838c543223536c60648db0a0a702741514075869a1af40b480748787084c1e15037a056490a816c05d04910f0e1e191f0999305a4664923ca05311ec8005021828e059c1a382f3031e480c6fd874d1047208c40b501d8c9e4a3a807c1f50b013fbe2a191429f570aa419582a2977b0b8c5de4fa9842a4bba25ac529096908de3ba82369f3f4bfc8094f9787a247ba20dc05d08353d8e815939509953c4e008801f01b90ce61c781f506713c463b0876528653c3e1f492f09d9f171432b4e7f9cfe3b3c1878f629097082c44343f590960fd2777c16706393b9e2f083e49d4f10cc7334e978d2a0c1271ecf7b0cf63de271dc5d1260935a6a078497061e35a270dc05b1bfb00bc8144de380d625326c3c05b00b23bba6c2c34d01ed35eea0c8eca9ad33d7c33d8f609a9f18ec1614c93916e11ba24dc5bf093532463bb85f6991717841ee4c8983ea4f4233ac58f0ce90bfe12782fe973b13cc9284b978ba63bba5a4d0930bc2102233ac5910ce914ee29d852718412d162db93ae929b1d843b3875b12992cfe31c8428966b1a5483e483b816a02cc10342d18ece0b3c1688d68857b1d9c15e944310752cbe09e836b060125d603483e092e31af41de8d8509a9257617991da92a302fc103494da15a09724a1c20f20a523ce0e080e29163132c34986b0915f084c1a684f4910f051c0dc43f1868e0fc2439c76d0a5e438a432c52d23ad20360a3820b0eda1ba20dcc6fd0a4e06440dc44f58eea13d218bc775062d0af631d82bc8f9f05a435e87c3869a23d21f8c76d07e117d62fd8fb08973152c3c74361841e063c6f0882906c111c610790e3113e227440c87c7064607942384317916207940a490d285ef0d1c17b4237a5de1af49bf418b86b20e3a057c231045e08cc9094057a7662a42022c18b0972499425c80af046e2db418b8a4312ee25cc02b8b39031601143ad8aeb21ea17d43e18b888beb0d4c5a7824502ce020c10e83870eb6198c2b380ed274a2ea493a858116fa2a4429f820b0bea2e8a25cc0af046e0c5c4bb897300ae062c02292bf09721f0e337866b0f7f1a8c2d644b9877e11da11bc18b097249940578aeb03161d6c25c90f506a6011411e82368beb10340c88d02846f08dc2ec90488973062c02b84b9257d0c5e0578a4317220c5c02b80af1672062c022875b21ea499419e835315d608f45a782450bea2ea423682370f27176430f45f582ce053c10981830f6e1eec40a889f06460c743a282f3218a4f8218bc0af1722290c0c58057257e27a493183bf06ae08645d48a9108a20c5c5b644518a5a0524108807f0aea21f444e81e528450b7e0768e3c846f08dc14285f4856309dc6bf418b88a2062c0578bae8317062c3ad82df206a062c0a6818b05be02bc02b875b05611c8e2cd85a10ce90ac65c88e1906fe0dec5d88b5d0eda1bfc0a7872316fa14d484f88e90f7620440c482b1062a09dc5a783c515d51c8e95f89e906a208443748b4e85bf062c3ad822105be23cc16f818b044202bc3ad8a911762082c0a385810a2a14fc5d181910dfa06e60dc87cf213d1ba60b386bf25bd0b7e0c58e19067a02bc5488b910416052416f8aeb0d660df45be8b5d0a6e066c3e487bb10224c9216fc33d05bd17e61cf839b2486258a2f8c337066a05cc12c418b815e290c057818b175d13363b881471299)))) (q (q (ReplayFast.packedGroup 6 0x1de437c5471a3be2cfca3852d98b224b62a3ad10707161da2a39c6dd06b151c67f282d6a8df3ac476384b11c5d51b624a91a182e250ea769c6f90ef21ada75bc693094d02f605d80bd0c853ad68d08ed31d6e16c475a546b8d421a9c2d64e93807a3a4c1d554098f025022a34c75909c52c268ef8fe494532c2451454678d9a1b641ac54658bca1b341f25463a8760d62a2fc4c727e5517605580cea8b700ec1d454598c6a3dc2a2bc0f501de10a2a25cee5058e3c0a146c28d1fa9512687d80e2a88f1cec95b54458e763b3a141c28304ea3b2aa21c77f287f1b3437c543d81e60b6aa1dc6cd09c547ee8fd8f1ca867083c28e90e28c3b192430e8f78a5db4bb4a1989c9010626b2a19c08100fe288a976cadd13b601f451a51b38db246ca92ed2ed2655476e3898378890b0bcc8fb925d23b50e5e02d83971fae1e14242929ca5974b2c4ed542b897650aa7e3c02b1f8d50a631e850108554c6622b806ea34b4ce44678426a21f02f422d84269ebf150c0524f5d8b36164c30d4f5b8a024bea063c43f1e96031c7e48e5088974c6422b83b50016003496483e08767115c1f040c788823d7426180c7001e0ee42e0859107660074a1990b90872112c7af42258802443a063d1a508721104a149433217200cc7508f5b044a0e5c09693cd28760fe47f38f5100b604243ed80c70f0950a67aa94291eb94696a1990b90b42164c1dc83b1001a10e4a1d844b87f23d447508f550852469422583caa87710047af5433a45e3662a15c693285313ec253542384960b6a973c16725ce37ea81bc3471ed119862938660a02f40dc80b53e18b224f82084c27f0211420684086b0a83f130c81346578b7a195aa0cc4fb216d505e1f793aea31700249bd50b38ada462a29bc76f2165066e29b819a8b9317241544cdb89860dae2e583b883c30dac184411580b609ac2eb808719b64852087c10f03c20452a0ac38502ce1f42438c43110e140763b7901ca54f163c2cd86b692a303f434b92a685770aec05d8950a81b0b94122940b81d2199c2ea915b0225362e13182651b1550261a986cf0df1501e171866726bf1ddc9af8f1c8be316642d083070be1500e2fe8288a37f183c30a85ac832b065410340cda37e03329ffc4f309c6081c09b9276a7eb3dac7ba84b11cad48de91b8baea7df16642c8861ca7db167c2cb861c8b4b16942cb8656a78716642c8861aa49308c492453c1a3de35d415753378d9e0cda7b3d3370fc118162e9860483bf077c7b351c18c56195260ccaaf183214cc60a45cf80a2173a7e3c10725dd16168e088ca85674f042c285831f8e0aca9e0c239232a1f6c2c48fd305654c062da827f1fce46149915195a60208e253dca2b028e29ea704c34305e61afc37f8e0911a60bd20eec34305e60772704c81510423822408c8111049453e6ba80fd00dd147e28f88e4993b14848ca914f11c930fe0fa838e911f1b3426f4883911e220a5ecc14f0426060a3dfc6ab0f7d2c562ee83dc9157159c2b08c35157e052445586f50c322c540528349193922ae2b38561186a30fc2b28c3b0ea2078c0f6874711560cf49e08bd92442405a0d4c1a927854eee01f93baa7830cf41a393c1187e4fae36687810df14f061a3834527814f862d086b6a7af068c9eb53dd8e7a3b3a9ebc21903b518be9df862f0a21473e8e78720a7ab17ec69d480d869a20329e9d3bf0b5a108428853d18d221a4c7f053cd8b960ec2317c39d0b8a18ba9e2d27b01494f0e0d28026a7832c5430c8c3e91f3003447c4e95868e3a52273c20109cd454e0fe8512835706ac8a953bf8e1a1c442d653bd8bb61b442d65305a60a335a001c5670ac6000a317c6350b59107e2b38563016218bc20f44198b32196a001c83f1fae214c417841900060ea29dcc5670ac64ee29ddc0b9004d4b1e96393a48b9f173c1da44178ace158c3148416878f159c2b283c6a77302ac20c53b5807612c41d39109a2124e929d9c1b30a794e962b18565025a122244ac4191fb222520c9c05b079102b67e980ad056a064c3c253118b764c428d2c8451f9f1f8c7f344d580a23f3a227c6650a5a4a22095cde1234a1352094c5c525b5049e09481270256113a9d1c6a10d4e06fa9d0c6cf0ed14e7e35d87650646090c16d5379842201f49bc533981864ce2037c06f273d3ee67dc825c8f9708440a380c9037a1f243e587bb0f6205fc0f5810ca73f17a41f052038b16480a883c371220d4e6e34c83028d373a04733842f1ce51a5e34d86970ed14e6614c8158a6ff177c12d49af841608344d7537b8d221a3c3b453718b9a1ada9b2c15302aa436a8f2c7710a561bfc8f2857299ef33dc10353638d961b242d6534d8cca1a02900c78121e91c1e10892008e0b1c24382875f0d521a9c70683d50e0d3c763bb92688847108c232409f87fa027a76dc6cd09c93a166c68f3b07de3c8a138cf1d1db609f41388e84a68717943b45329a3a6186a79bcf370c454c962e783b6a6431dfc2c05317a522009c86d806305b5492611782dc8943128426550cf8ee6433a4b8c6650ee617ec34188c7119a221443389709e6f0a7c2ef861a92a7166c30d494f929e254c01349758b3625d278ecf1d24923a6a04fc065013d391e7928f370962391a989c04f07654bee31e8424904718cc32c41dd83be077441150d18ee64342004c0091a79) (ReplayFast.packedGroup 6 0x11b4483839901ba260470c82e3053213ce7918ee11d390e7e4ab89770eee0e6c1cc8409127e18642f684f30bf2377c45088c90c0619fc1cf864f134d0e7e1cd8399081224fc30c84f312ee17b42fc8ddf114223243bb889d0f8e0e741cf87670f3226940d585451f7e26444d0893b041e066a3ccc5f91bbe226c42f80dd130a501c8c4891108d2267a301c6670cca180a3b3c399073a3e847c491410862269433f840d0cce180e4cf8ef7130917e628a852f0a32269c8a089a489e725dc1ce84f311ba228ca298de11bbe351c10785191226247493d891a89e717e435d86bd09e6258a2fcc9770eee0e6c1cc84090bda1b7a2d5c399073a14de79184311e5d02263cc8088888f1aec35e84f3121d0b4e2eb902c84e31034430885b088d037606e82d30b5609c427885f922620e04079853706de180a29bc27101e617e429b82da8c07009410e801b071e1d643ae88f5040d09c62fc801b01e60b6c2ce827104b517e61cf839d070206ac10e80f30b4e006c2ca839900261d9c7f48603205e17e4050846d0ab2132c35b45f9843a17e41688765004a006c27888f589e605e22fcc60301e60b543ad90f5067a16748178073052233a449385f9127e25dc4bf8ee90ede24648e8897a8b570b4c06e85ab0e7e45022d5c37d0042168c16091310ece03cc8b3877d21ea0874012859d035a081c7f985378522180c81742d381ba085c07985a70b2a00841bf926105a616ac93186b085a70dfc138c5a70b2a3ba435840dda016037429b827105a6086449f837f24c625fc4bd8e0906f6252a169c5a70b2a0b4c2a6854f0d6d0b4e48285151dee0b4c2d385950b4616744ad897712de03ac33282e5042a41b49b088a104fe44aa169c1d904be16540098fd50b460e641ce865b0586255a138c90512723bdc18c801b0b2a167400982d31faa096c48f82e5067e23d470c82711dae3a6c23b84071b1523d648f859500263f542ce90b52092358a169c9051272169c2ca82d3067a0d5c49d89130d7e1dcc1088167203e23d449b89310a961ac2169c9051272145470c89370eee41b444f88191c3224dc16992631276407c48942d39c3224dc0fb891302ce0d0480f916d273e24ec495878105a5251e108807d20d124a63b989288a6f037429b900a925303ac33282e50bfa443229bc53712312456196825a8a6f1cfc2d385950a6e1b7435845378a6e13c4494898b110f08649314537920a42d429b807d127d14de49f83490b2a004c7e185a7004a249c4a3897b06a635ac0eb837b1ab20c1c1878d9281bb037429b47d382ce0e143e9920c8a6f24141068ef70b4e16542d1859d12b625fc2b380eb0a6e13c44a3888712de482c4538915282a246248ac39d073e06440c789670356252a443c97f035e169c2ca85a30b3a0e741cf83bf0702245475d81ab110e259a29bc9050a6e03244ab4537927e14dc17289768a6f3bdc4ad80eb12fe08344bb86650a6e255a06ed00b120a0374786833d1dee169c2ca85a30b3a25bc83984f106ae251c75d8d77122941ce2ce85a30b2a169c4b78977041a145449f82e520e53c3606e8f0ca0e7169c2ca85a30b3a256c4bb8915127e03ac880906c9e1b1df42d385950b4616741ce839f071e07cc398851312ee259c4b789150eee06440a38e8881bb06bc4828ef70042004c06e8541073a256c4b38f0d12ad402e8059072a2b7086492a500b86fe165401085a30732004c1ce80df0cbe402a839c02100260374839514f8ee617f49bc5141873a0e7c9a2513f8cca4252839c5950b46196c1cc839d201723844ab4fdba282465c44c4f7381d610cc21f91411fb64d32786c40d0192385a77bc67307360e7407e84649de70a6c11f42cba4d6456c1654dd981fa3dca6bcd36d205604f40af4c8186a61b3c19b81f5209929a63278d7885874e5c6ec409b87fa0b0c032809b190203cc051409b81360ff4051409b87fa0b0c89f8fbd02ee3bcc271806f1956453c53488cf10a2048404d4c81a3be320416d409b82ee3bdc04d902a9def51d419b4ee9843a4132161c3fd0586028a34bc45726750ffe34b84a687eb3a3c1b9907285870ff477482c307fe01cc1dd8add15d62bb4511821307e90ffe1fe80650142010c1ff94809de7179436c92bc9dd30ff403280a100860ffc6ba92031dd211ac5744ee995d20ff403283e10bca166c9aa82c3008a48946ba8cab0f0638643b4835923660db41834ed58eb243d21fac7770bf60fd2757cb5b1c122d32744c20f0a3a2bd2561c5190a6214a456143ff85860ff431142c3858616fc1ff4e05965a2b7c1708b7c85870ff403282c300860282161c3fd29020b0c900833d02423814574904d00e62bac5118c7f15b1381603292510f0232ac744876908d60f84805859b0f1e1cb435b853f236d37563bf86f89b7736ec6ea80371d5d36ee01a803d1c090b0ea4182c32906047470b42c3a90236ec3c083fd10a23a24032925119560b0c3b44e898bca1b3495e42c38c7e0dc41614dbb80ca03fc6ba92351b763c3456b4dbb9dd23a2476a85bb1b7610fc21e8ef720323bca786c2c71e19520e03283fd08ae0f842cc8851085152066ba9202a8ff0e8c1f9547d8c6218cc3b4547b82ce0d1c91f50e981da19a48744a2581e6011416d49ab944a0b8c4d54e938b763a4aa3cc6930d6d026e197809a94432b1c0a88a20a8ef)) (q (ReplayFast.packedGroup 6 0xb8c3338215130603a43bb89590a9e44e405782e301d2199c10a89830a9e2004166906f0c8e192c3bb8561045a08bc2f680b110d21ed4089811100e609cc02c88ad054623fa058c0af05c603a433382151306153c40082cd20de191c32587770ac20e1c111912d0faa0e54058805d129209cc1f688ad24d620cc3d5851b0e3622a48c186c30d82210a4a4c0af05c608543bb8882915b209c0578387044600ac139925d25561bfc3cf88ad015a0ab22a7c647042a228c3d9886724da044c088802b225a02ac7fe437991463c720cdc96b0a9e066c1bc89228a9f066c1bf89228337240c0cd8973015e269c4be419b92e629a410680af01d20b8c2a781110f5a1f1c4aa894912d6066c11092d512bd29a6534837d12f929a64b980af1206269e8bf8954877325f41dc8944934b0a8c49e4595a88216524d1c5bf0d6d01b60368aca9343184c30685ac933f1ddc899499d8192411a4cdc93303b526664a781da857f030c32082be932346940124811902247da4c7d229024513a624892190a8a13a24c6c215220523ce083802f1ece4bc2368c4df23de1b4418240b5816a23ca4c5d04f035516ee29186650b7526263b7864f2411261e80b806f055d261629f858103ea48624c1c52f14d12606108807f2222433a421c84305a5182e2ef822f0b7e1bc47fc937b0c7e16b2304c5df052a101c30f45838c16160c304497f8bc24d0a0d0c5d700ba0b1c1e78fdf0341004e009946a92f7004c8df47bf80261efa317c0130c5d25de00993ba92df004c9e9496780264efa4b2c013277906a600981a892c7004c98b495b80264d924abc0131c69253e009919c8e0b004c382494b80264d8a4a0c013274524fe009919e837f004c0df493b802649da49cc013207124de00990969267004c8d8493180264262497c01320d505be009816e811b004c04640278026009a2d6c0130b591c7629186650c9e1dbc37e85bb11da1c72496c5430f1d24ae116822f24050e9e01b83a68fdf1dd43f745958a461652168c03d26210af616882bc85ff16a417f4603807a180a0f0c13d03c1249e05b910688970fe4225491f80a24c9248ec013058a02bc86d491b8bc2317248cc76d1f01244e3b6944e921b083c57a487d841621f2484c527284123ee1a18c9a91ef083c8ba48e5842623ea3f7c34717090af631d82bc85ff1b4c17f4703841647c2363c34f26a5169e1a3919a8a9f03244aa43678a4e4832156c365055a0d9a28fcd711afa099c6d7431b846608bc18d43b992f238244a4431b86a60e72156c2ad0635091612288f70fde0a22057c941045e08c49ce80ae873709bc74542b39c660c3475140af92820acc057847486f316a42cb839a866b1d5c88d42b381fa19cc92440af815e25520b6c6c70a3d02be118822f12820b5494881f701ce1d6c33191df1d0616a42cb9213066a1604057854b02d902be4a08e83045e477c11892910eb60b540fb85a90b2e484c19a858101ce198c057854102db25cc4918903008a42fc4be40af8b52008c25389650ac600442cb83b912823a0c11791df04624a443ad876105aa07f40fb85a9242608cc1bc83350b0214547898765015e080407386630b3e138c82f854f0b4e11f4159840d130e24244c6892d070a05b4106818f1ffe2392159c22d045e08c46dd8f2d1c2a3c2c75f8ef11f2602a4130805d0565169e789892f121a26244cd80c9041a05b42d3454f931e24cc4d1899d0e0610347ed43358eb6165c00890350772446c3b08fef0a9e16940ec895912ca0114206890486670cd41998759187d2446108807d02fd1d0e10f92d48e4b1c9c3a18724921f0d5c051490b8eea3aca483c1d501724542365c5d30b6a099c30345eb8d9617aa482cdeb1e4210fc79948f582fa3632334c77724f90b7e33482de91bb1864153488381d64572044c03101110bd635f834305e921ce10986e890c33cfc4388f308f330844374451f8f32220c28f484d8ee617ec74a479988fa426a246c14709191d9e3be90f48cff084c439462981e6508a2fcc2e5232516ee433884d081a4a1489e45ab88f203d423243bd877a455a2d3c191081a321c68145a380fa50322cec0c910651656206907e891f07fc3b4439d8d9e0cd21ccc5650ac6123a010c5bb26cd004e009802126ee255c2ca85a307320e742ce92f9004b3e940128f830872381a2ced2410b563e0c21b8e0687371ac493a86b681bb3dac1858f4a804b10c42d3401b86223982009c39b0732004c3c580dd0b2a167430f8e7700360efc23c401b8b2a03742ce839b0732004c3c5861f24ca39da009c0dd004a006c0108013129d16ae217843d1c2d169e21f8e16888f18a4218865285631cfc2654247886637b206ec5950732004c1cd8409048e097c06e8d8d05623f5474e439f8b6e50da158c25f04f63c6c2ce904881bb091c12f85950026037486c8fd505333af413082b0848f0e6c1cc8409127e25dc1cf85f90b560374123839b0732102449f8977073e18642f682990b4e119c2368e191222111c485833d0cca369a2d3c5a70b2a168c2ce896e853303741f3839b0732102449f8977073e17e42d586190042168c326867f1efe369402d8dfd1d620a3c14c82bf1dd6386478282c7130519fe2d3859507360e742188dad1f2a016c97484ab0d69180e2dd82388b5716542d185ab0cb63cf22fcc3e71332) (q (ReplayFast.packedGroup 6 0xfc9c8498d8832186a4bfc54f04b925f632580de92d704d4013496583221bf48e7495f8b9612f4a3c495992b2053c0a889a892b326cc0a389c092a74804311495192ce142a4a4c13902f10b7e5708ae505be2b5a4a2c03528b905d63668174927318f4216451192ce1442499ce9d125f39141878f1492070c3c1888f4291ff12f49e648fd92ca2e72462c4210e22454c23248c18eb2160245fc77b22b113fe26b84fd09fe0b2c0049250915b01ac03382068d3f050434f931c9107131c951485780820f3241dc77501163fc4a3d4833865a0cac3618831817e081a3fec5fd069e1b923d1d41d16d91e5e21484270c7a143a3b4c11f0ad11d8e103894f07991d764a986ae80db130c1124009801201b21b3c00906cd182e004860a8e3700244bf47018012266a37bc00927351b46004947c87ff00241ff46c3801251d20cac00903290aee00482ba8d8300249ff4699801222fa32ac0092651192e004883a8c8f00249bd462d80123ee22d4c00925e5163600493a082bb00240ae456f8012474a2b6c0090d3115ae00492268ad3002449c413b801204ea2afc0091265018600480608aaf002486f454f801242b227bc00911f913b600486f689530024497448180123fe21e6c0091fd10eb60048fe2859700243b442078012081a14dc33d156249648bc420582921ba20e0c00903823fa2101c00900da0f820ffc29b20b507e60c88e88825b290c065d01f169d00260968cbb075a032c69c873f03f20b2c69e858d00121a542a7820309ee155c2408297166a4dc41e686dd095608146368c690b6609b40ff42059a7a09cc2af8ce483f307e46774203825a032c69c873f03f20f9c10184c30b96247c35b86951959080e09680cb1a721cfc1d681f919de32ec68382cb052e12a469e412d840634f4096854f040a341c254c3ef18ed08161028d06882b10fc770412d825a153c683412d840634f41d0820507ce1d8c09642058406002469e826709ee032c69c84811a5612c47494203819634e439f83ad03f20b2c67741ffa3760eaa0fcc4a9040a080c0fc81ff19ee13dc17884ed052e13dc20a85cd047a13dc0a28009019634e42408d3d04be153c1e68ce518ee157e2af85b31a0d157e683858d07de20c442b88d88a9f032c6508d38882b4e6420a44f789ee329a28bc00b23b113de06585571a71121602091d4879b0f3401d803118c50f3664f802d18d90f2e020815682f7177c30f412d99563452065c12d0ad22dec06581af07960514096875d03f215ac1e6851d184629743bb911f0821032e0bd8569025a13dc613856f181e19942b58c210ada30741e581450eba07e41bf865d249a30ac62f876f03a60dec64a8be5019617b428b838f067a0d4c2428bd08a2f15a42b58c210dfa15b460e855f18521af49c444f789ee04b42b4856b06fe421a27bc77707961d740fc838f067a15ac096837f183e051427b841182d249f20bdc3cb028a04b455b8a1d025a15a455a877702f605a4254927c879704b428a81f903fe0f2c0ed8411150912a63ae81f9223d104e109834d28c110462b5812d082614742088ca68827329c28a81ff03f20f2c0ed812d0ad22ad40a38a5e8797329c11385690826418c25483cb249a33c4187936919790f2e20984a90ad604b41e544f794c2146c52e44ef8a3a14cc61244a989520dfc8bb44ed99de10561878cba8827104c2b5856f0f45104e695812d0ad61ff2208c14714b90f2e5bc851b17010e561ca852d18250e565598517155d0b1e2d085930cb5089e39e865c825b04b42098d20825b15a42b7846f085e341c20084131a4210bc683812d0ad215bc23783f91a2904b62b4856f025a11bc2018c76825b10542098d21086e34f40048cc726ea00b4139822707da016c1ca85690ade11d407f80870f2e3f5c3f283cb132a10441628785190a04b49118ce1058e333a20ac4131a4210d46a04413a6b215ac2b790591a82110464743cd879a05ea1dcc6730ade25421cbc00d21050d9e01f91ae863735d48f742cd8da205c427042cb8b7e1bd467c422d88823c9a0cdc19106cd02c61bf837b07710066057801912060b8c4b940198032167c49e892b27da412418d819b128900662cb85a900321ac4116822f016218641ab82a08163165c2d482cb0d610066058873f06fe006478989551246240c0648def08ce14c44b54019803208b42cb822f0b3e0044165861b20a50b2e00c822d045e004404e82a30dea0a7a156c2150221088e3bb8682833702bc11791c2816325cc0cd890323f625cc058890312b2066c10a80af05c6199c89687d50a9e462484a80af0596104c20a839501d20b8c11182ad20da2634419862d113600ac02d85b10ba2223432a900311761c04056839709ed0ab605782cb042a0b8c28e84ed09de0ab493587b111423782156c395042a02bc07482e30eee15843338387280e378444185b1113645ec015805b0ffe2084454925d055a0b32165c415042a03a417187770cce41bc16588010ffe228c3d988c521c650cc08992070d0600ac2d888c08a9f240c4b980b112b244b40cd80af05c61ddc33383791002233483792070d0616c42a78435087220ca2cec5310b39153e8e08fcd257502c64818973033602bc33382e3042a425405880af0a6603a4171898d00e6199c9b085ed042a1ddc905917b045a08bc4d240b1815e) (ReplayFast.packedGroup 6 0x3316830922d0abe048408c83e708062fdc75e8c2d9d2e04f609e8139040d2fde53d88b19bde171439e88b096232fdc6168b0f0bf62c422afc0191d0633141e582190386157a7a1d0af09ee163c2cd872b0d6d3cfe2ac84a08bd71aac35186ed1d7e2e7c0df87bf166a17ac7829292998b3a0c6628e9720c224ca782cdd9234a50a47824f2f973e10aa75ec3591d793cb6847934c9e4b4f7439e93e094f737b47918f3d1c8a3a74188830f082a29ec78d4ef187160b3a662cef12762502405184031d764ec46624ef181464ec4a0484031be317146f7873d210137bea22873b25b1152e3c7854b25b25112116cdef1bd208b47924def9bde10ec21e8df09bdf3cfc21f8dee9d7b3bc474e4a7ba4060c9478a49059d7a2412538caed13730d3451149ab94f626ac0a389b905c629c24acc95905ca2882789c2751dc13c361cb8e8312c51c061e582190e013c2e1a68f1a95671df45594ecf8d523b3a391c7230c8d2e7e31c8b9e9e0b1414265470183861c02780c77d0595331673b8f3a893b1274a1d4939927233142c64189828e062277bd3e11d9d0ce63c086cf067118fe3be872d0add18ee31f863b16693bc64818e449dbf0d2451d4da78de6369a751c03d1d453b5e3338f689d8b115c964936a9d8707dc2324ebd9d7a46346f84ebd88623af275fcb3f0852109c3888b349d7b10e46f44ebb9e4637b421f8f3c859f179c16782ca9d67233c8508dd892c701144b192be9d4f48b490093b09ab300dc6ac4ea3806a00e46e34e9589ca137c0b8942a8b53277456f82e516f90c4e2d491f485070a0c1894e89926e0b6a5fbcaf917ee17f45fa44198b1e1062031c063252603cc7c74e83801e42c273bcb7d15be17f45bf4e739c923a7c1878f169ce33b0c7ab830f1ce139ae2da82790205369e37686d10f7d162e2c58aed14462ba491c8ae4848f3cbc1238f2286730d4c19c42058416081229cc53928a913be29884ee9313148c4c44931812e24c234ec69d1b4d231633588c49ccf00f492b40979d060062048c0970122026400c8026915716fc45547d384161f4a2c2c0310b0939761c292e6815b08a40564127870a049a71bc773222d1c9e29892888c631db439345a98c6216a25fcce37061e3b7a3fbcf3d1e463c043fb8dec94af2fe45fb8aa114ae212c5f84337866e1a140b74e5ba6b636da71ac785105e0eaa719c2751b19385e7948e9d1e7604246c64a619ede367c02d8a609c2b3ce46f684371e5d29867bd8f6b1b3e3aa47b785b907d637f252ac5cb26e528767548e931ed520a652f8a5514c220a450e437386e6123a6f5c78b17e5306696182a295933eb47648f99021236d255dc57115922aea1ffc13b07fd2aee60c852b0a5a2aea6efc6cd28ed373e17b8b409b93048408c82068dab1b541654dc1946a2dbc5a0901f16d536ee7048a329b5f14c42ba4da786da0c0a6c9c0c1084d362e45682589afb2e1478d4d7781ae03640134d71853245ba226cb7f16f628dc2268b769ad7192c5c74d5d850a09e46b94cff89fa154a5c2cd9f04ee3aa2561c77511264312559c7090595098e13d82631afd29e62a7825687bb33fc1ee49a7a36635d492143dd9aea49bc1ee4807a0ae2e1218dc31b2365192ea288806874f047c8bb864a819b00dc06683a68a3314642988a7883c30784559452180c2269a1cac395184230542908ab4872b2b0c1ca429b853636826adc6470d5d356601d8dc0892b05c424a449f893e057a6a0c59907c934f62c7859b0d5d176e2ed86da90471cbc4114d398b6616c47934d2b8422270a690c37d2505046e01f9083023534561008feb05b50d9e05f93fc8237046c1b34d07853e45cc83c4495892a1382681c56f209133de3b986e699e316fc396865499df16fc32386b099d302e42324ce58b86461a670cd4d1f0e383a4c6c5bd13191c4e2e190788e1f1c3c389897a999f1b4432c495781ae255a38ac71521810d9e01f8ec506cd31de63b858c998f0d5c15442038e36080a65ec64720f932ee00483e284d30a041348d7e995b1cb459a4cab8c8e1ad42c786da831708740c54a2ba86a28aa653c8ad04a9192e643864b0359328610b81da993f1cc438492fb11c1326e2a7862c992b1e5c4704c8fa5a60c12643c11f022e081a642c045226119c633882ca98ef1d7c1b6833698db019c12d4c6986f603824d9c015136520ce4848b0a87bf00241ef4533871220ca0c5c77d031511c62998470970b071c47049159d5a2e1472d423b847608f4005891498c745dc8094c5f8a664df262ec54f04b50b3681882cc9367002c4d946d5a1661b542d64c3f8d7e0d0c6b74c259e9e0c3c7334c238b420b0260fcea71ce5304e6e38dcf0862372236bc71b07c11b4e3698e651ac20fac73546d38da60fbc1f48d5c8da7356c1f68e5c857b05e415e46718dae1b4c2d6419583860652336c2c5015e19c433687be973f18f4165482b9056320a5c2c30f1e8d2cd637686f305952bd67658eb107d23ae2565cd731d960fbc75847398e7243d2563c78f08e9171e2e3933e94432b1c5108a3a8e731ce432e499b850a266a559c949040d2ac622b9056922b163c12d45e78bce2452534d0bd08112706103816f0c5926ce00b8962934b0a544d24769805a4bba05ac11f008e1da405a88ac934f05e410349a580c62e7a06fc04b01bd266e2d991b8932b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b621cdc39b1ae5148609e830689ef0c1481891a0872f398473a84ad1cf10b3e6e6830f1bed07467668e7d061e3d820e3c16717b90656a0185fd0fe6236c67b418b8cce199454b408f83a2071c103406380c60474047411b839a071410340af8b1e4392050c0af127a0b844b94095a86a290a047c11b00c7018c04784030129023e0508407011d02860318095a40a2144912818a811f018c020808f012a0b3c08c812110ad023e03180a10136502404a81190242023c0ca9200859f0f9c2a5906100c602540908119011e028404d819500820b3c8f7833d08da01cc2c542cf845e0cac3b1409580c6010478680a080c72954031922d0dea3a9a031c2cf012a11b49128063014241841b9912323923ba41138f431d2e480c6b48aea86e71dfc3bd86b283c314cca1e4095859e0254328837320c2025436e8063059e028404d878103c224ac9018a2515c6053c51541e1848642bc2f1918b215e13dc2c781e086e7025477482ce812b018c167809506b2033204ac063059e1acc3b390610142026c8f7922d00e60cf404a877d0b161cb42a7914c812b0cf4050809b23de48b408c8073008a162c2998c8480c702540318397059e1dfc891846d244a048496a92750232028404d84bb111e386429086ed008a0dcc1c04095859e3ba41cb4063872e0b3c90083970f020b3c77481190142026c031920510a211bc37a86ab0d4617ac0df846480c741841678469072e02840318095003a089c75f80251c090256050809b059e0e5c090846900c63ba404a81190a421aa41138e051d1e201c79f40958f021b344479231044e12ec1ca88e11c09018e1678469080e023c04a83970f023ba419e80a100e6025c031866d05563f94a1e8647215e13dc11386a90b321a741b88717035222c46e48161004a20a44738d69184d239e8b593d90eee30ba31dc63b0f7d22c62a38ca0872f0e5c70c9061245a0e5c05088b105062b945768ae90826288a458c8b110a248141cb82cf0142026c47380431daa2e72473c0a1013647bc1cb922d00e626ca458c3e7072e152e91680a120c212ac1418a7111610e5e83083590142026c91682cf00e60e5c42888e708d61e0c891853f0a96109c0128b111af60c9c34a8e871b91239e1ac91ef067a162c1928d7b0e022bd41e9827915d91c0656e8b6f0bfa2db21cbc359059e048408c809508da0e5c00e80230276132c39f819c872f0284167846d011e02541ac809b23de0cf4916812100e6162c11783250656009c6bd8dc911ce39dc06084a11bde0092167c0a101364ec416789b9072e1b7483090891ada50243c0838f09ee07dc10c82db0e0224ae7308dcb1cd239ec4aa8e2e872f26e416793b11d060e5c05090610d661cf41bf877d1d6a258c95f80450c8e4fa401482c5050635a449549b9859e4ec405089b9211235b4a048781071e13dc0fb82db257d288672c8eab061e3d124dcc4ab059e028c1f393b10142418414188b1137247a24d9c283236926ae2e2873d25b522c67bc8ea9048e3daa384cc13183e10e421f8e5e859f418416787812762502445887091d060e5c0508e970dda258c95f804500520b1459a8647214a19646bd8d69172239aca3746598b8a1b44394865892ab20b413c929a91630b3c1cb80a101361b3476d8201116124ae51081031c5d22c695f80450d860b62384c2cf01460f9c9d88e83072e028425590610dda1bcca048e970e12119c75f855f0b52258c95f892b058600a416282791cd63a4c4aa4709859e028404d83970d461aac00c8475037e2cd478292be859f22c48e48397014237c445886b30efa0dfc23a85a91d4a00943808459234a51c446789b30e120b3a458c0a301420e5c6f888b108ce1e3c29f8427004a16a24aac67b184924ae738892b086210cc713492b9ce23e4421c8e0a91630e5c050809b1be211d42d4802508b24afc8ef88cf1e0a26cc778470192b226aa123c2791d2503363b386b2814302841cb8851002a1c0400e800d02b60f2c25581af08d20f9c07f9235014e033449588b1048d24ae1bf865d045922c62a393571d7503366f680cd1e451c060508397002a48d442883e7080e41843809061003a3312380cee917ee1acc39e8a7a8abf1b447674395973e10920c5c3cb03ae1c02050c18b072a48941e5855f0242010405081c38386018242bc3ad02b506560208359075a215c0ca815b0d9a48c485b888e872b157c203808f031601040908119075a009c495893c831729540c541e18e5a1ada0c5c18b0abe480445890611d7a07840c5855f072a48946624395867a048408c8073012a023c23684691d7e24144aa80270276296460b89991c8e0e540d2850c982f1cfc99a8207027224ca52ccbcb182e296463f8c149d7b0784792406380c64e72458c18b1dd2157a0f0c1e10316157c328c6f524010786458818b0abe0784482822d2852480459a84591d7d07860f08650998b3a5c499465183164184912855f1dd23a5c5be8adf16c217fc73941e191623aec2af818b07ce025404784070232048483088b10d462554013946d14f60784499419d82de1944103819d0ab122c60c5855f0d561aa476789010c662cd4900418b916248bc91688b10316418475e85c50d6a1a54499418b916248b42af83e720c21acc6628a7b0315331639e86b2916329549168cc511623af679d8ebb1621) (ReplayFast.packedGroup 6 0x3ce42779245156a2b542918ace9aa73ce46da81071c3d217642e88ea99e309e41428d52985f1ddc20849778e763bda4a7d30f185d050e4a781428a7735944bb44ef89de14ea674c3fd1d89127e04b8e88834b069424f4cab898e409a24ec171093925ae119896a993f1d6465549c1841a442a403c1c5100d259639b8cf08e5f1cbc64f45278a4e25923aec22f138107ce2df875c838307cc0e0462f8b8a18ba458c0311161333e51d8b93171e407c5a34a6994d20a9a662c6110b59326e64d8a468aef1b6c2bb4ca185c62ea264ecb3d13da0b8c5d84c9b97662d4c80f8bac990b05540a9802698ff29f41718a909613149454747178192278226ec4dd040d1b6e10987168aaf1b6c2ab42bf96120afa62cc24b055d30be7bf82d31dd5307e1fd846498331d648074c17827a0c0257ec1071c8914ee29d8afc90a33ef46ec8850965f1a745978c9a98270a7403149b9801e4c742cd9326839712ac4dc41c38396070a5fbc51723fd0f0600783c097c30d5c03142e98d7e059c1744b779cca0c3c7a6497780324bfc4bb40998132018a5b9c29100c50f7e45b83de96233d2c1f58f50960b051493e493192624b0a581c3e91b2d0f768d983dc9263233c498806f0b1e2f8257ecc2b0a4a31623e9c56701d61f4a57ac1fb11e92bc65828b0315fe40945394a9786a2306253dcd75081129c63b9868093371dd437145a58b4a266a530ce2f1d26398252cc8cf2672376252ace4714573cd42568f22944b00c401d8d5293733c8c7498e9c93373364972899b1ded26d67cf81310266321a4d9c7230d6925d6525807d15e124c6467806f126225d416a49a99ba23a4c6f447958f2a4bd248ec91d05b10dde193832906ee123c103499b9b4e485a428cd7504aa445403384648b4708442d1468b8d1621424b1c00d25510dde10383770a41255600b93268dab1d6436a492b8346143209fc13f23ad24a6064810e8c4b1bf4312455f8dda157a36ac75f0eca1b523c8c71b0b5918f631e904e8ca71e44329434386860d041a68b50922f2dfc1a68a3691eb259c28942a5854a004a418c0c9151d1b7e3ba93ad0eea1b7a34ccf1f1e323a6c20a8de6817702ec4184135826a1a6238ac715057e06aa473d2cb16c1236e8068dfe82db2b645778adb15c62b9c0b68ae491630fbc4cd485188b6081a421c0b319d10d0e5188343148920a66d281071c0d1e4e297914a8f231e441d4477b841a26d238bc215041e26a2365c049034d1a162e78f6a8a6f14dc79e46219ed63b847544015802e005230ec5ff175d17c696a8ae28bd74ea457545e393ba2ddc5428b7916ea2d5c1068c9c8a97172c2f5878e896b10bc79940139c32004a254cb0522762bf2227c13d06090576027815c80e30f5c03844138eee07e2137cd8d04de3b62140cf1b11ea391213dcd7d0c4235f4140827a85bb2dcc6a391131c6d098e1319120835b19cc07e82dc802b00540d688ac873701f4108892885db0eb47da4287a2c62442036c91715b1004e009858b089e004c2c5806d1446291452185fd0c920bb47bc406d8736004c2c5806d07ce367c1438f791b423f9c5768ae90fb63f5c2098ae5253a3dbc80f8d4707f22b6444f8f6b200221ec7708e9308f6053c25a439b8026162c03683e7073617b45768ae90426192430e90c30bba3b947b7901f046e210a227c235050d0e6e32482eda1864482143c649047a3aa2009c06d07ce1b740098d6d2112469c2a58f791b3e3aa47f393010fba3dbc7e886cb1dca50247de401380da183430985ed002624f45748a2315d6084c143833f0d9e0e6c575893d0c2617b457782ed0902320434a893715ae4804a0389c885db24f430686130df6259c1768ae6850f004c574806d15d624f430686130bda1bac378828707371aa41bf84a912822b8c5378045089e2b82143caeb0c262bbc66793a71ef5004e009877a84f7363413d8e9c8027004c19f85f0802701b4306861302b21b3c34285f10e2e098c90085e30d4212a4009893706fa0a1a131c2630735178e30985ed0692291c4d68a43042a501c51785e30902320434a89368e2f0d2452045f182b235f22f1ca430c1a184c37d8967147e146c8f9926c850f452400b85f0819f1bc437584a90c8e268a036c5e3019e0a1c036833f2812056490092ed1ae60c44a2f8d5e80db2b745118d9f0c9201fc11e86491b3e2b740368f7907de17ac7b5406d8c921e4c30f86eb0de201b424085dd0cb22982143c2870c9208f438b8da08fe7172c2f5c4c30761033e06785e38b16178a067d1a70bd6033c56e8da10b7e469c0678add0bd61c5e38b861e8ef7469c14d40cf8bd61b748d3877b0c923ddc6cf8ea91ef24bb41f7802f1fce4c0407f8f6b0fc23dbc2258ff70f4e3dc46ff80ab086e033a3bdc6eb0de216fc2f591a70c3e177c89085dd0bbe469c5748a2315d61ddc7bb8d9f1d523b947b7856f005e01fc1f586591ed63dec7e585b91bfe08e422087db21d61f9437082d28e2f177c89046219c6635ca143d1a7050e098c13d827d0c4236da143cd73050e09bc7658e8b0c4316fc0bd45eb8bd635b4844854a8bd748048d386f125da35cc6c683110616011424086471abe36641b693928bc7178c324823d1b42188489045e395da2b741e986231ef1162e5388349069629122a5c7810b1a0cfe2a58349067e28c22a5ca230682)) (q (ReplayFast.packedGroup 6 0x87403187fb0246322481780ef01e225ac0a981370046269ca31415380c60874091893d1275008e031821d0ff6048c07780f5270e0f74a2f8145026e1e4401185711cdd008e0b2802302a622220b2c1370046018c10e87fb024603d4077938728be0d4c3c8816502a60dfc1bd816c82cb018c10e87fb024603d409b938701de517c19e814502ca0f742b8835309461e5c3c8838b014a0f7c83a83f9080212a428c8b0f14ea104c58544a980c6354a1efc55f14e50f76a2f941085bf0b7c3bb8b2485bf2c843b98b2282cb0594254893d02a5059625482df098a1e3c25f83e700da051410e833d079a47540ab81fd040203cc07a83dd09c2288c0b28ae487bb08741ee83df23420d6216fc4a907ce01b42aa85970c460d4c0a983e70c4608741e6815701e603d4a3682de8aab018c254806d1d0a02842aa815380c601b410e815312761fec091455595d6087453783cd01ea2b842aa878f25aa14fc56f8fdd15dd12a640f888100da051419e8a2315d62b8c5778ae90ede14ac208942d15ca2b6494a90008947289c5808af315fe059c334416595d630bc574406d8082011c026821d1d0201b41a98af91ae2059216ec3fb268d059673a806d014a08743c083531d02011c020812301ce4e1c64488b7205e002c0b283bb28ca288c56b8ae114de2b641c3856722ae082c0b388690fa206440c78ae715b640cc90c8ee682cb3a0403683531cea05942368a2315d629bc56c896115d1059673a80a50082011c644821d1d02089c9c388b7009e059410e92d50f1e17ac29f84a3095105960238041192501b674082270082011c9c3821d191222dc091902f009e01b49f7862308da515c01282dc80db01340238e8100824e1c10e8c89116e40bc0278011001601b46b18d7515f2362c87f858f0b3205943be86710f161cbc16e846d16c101b60238e811cea01049c3821d191222dc817804f001e002c5768a2315d62b5c570877300da187456e878b07760f8403791570b36218c46b808b15b2352c9f4816480db288c537820b15d61dcc0a2833d08da2b7c574853121d21044a1683bb00d9059673a82271d0205941ac42dd9c0a0b720b2c319014a12ac0208047270e087464488b7205e0134027800d0016130426390e7015e1e3c8008c9502ca362c1f28d63129e2bc2740c2271cea01040239387043a322445b804f001a49941a880a50982131c3c78c951b3139fe93289aa9ceb0dfc0aa8e7d0cba39d273ed2650d6539d60aa837f0d66011c020804d009e4e1c10e8c89116e00341a98af903ae39d456f8ebf11c139d637a8d6285bb2dfc5be8a3715be0b745bd4e6f95d62b9c537841315d135667518d589cd70d2491f429d80c6499404c80631eba0a743b390f89367018c14e8e18813b02747d946758cea26ca609c33d2401027604e944d1f190ece051801282430d4c08cc0630025027621e843b1c4501962ee83fb0765008674e8f23007a0084735804116e6018c901860309e61f841f390f10f4e019404e80ff0242046408e90cb075a37b411893ab011900866098f231d3a39bc01084f309560f9c37a8c9e9cdf097c6b885df209139ae5848e8509e51e1e3c38d8c9ccb04eca1549858a7e12444c285810ebe3b0272dc8931dc5352616583290ded2e5e6a48b971f35396678b8d8904fe3a62723ca19151e29fc6fc8a929c670cb412b4e1181c2384423c4e2f909a2d4a713c20d019206da15dcc89024603cc15d498f81e2263a705c04b28910f766ba83dc9bef021c851932299c31dd46fb494f89463384a0292810042253a164c16704161dcc1644e07972217ec5c94df78eee2eba647ca8f14822eac4068b4c91731d3c9fd480b8b820ed2177c8b910160bba4c5c58f0b26323a2f0c98b0ab1039689b85e101c902fe8d98177017e081a4a4c2cd1291249e3b08927226137c65a08b6f16d637e451a4def8a622bea6a0c0f101ea3504a2b4de996e22d047048b548e031c047204d9d86a236626a4c5d10bae3be20b2c46902c9031e6a480c71b39379e5cf94569ba34f3c3034d6b851641ea6aec9a30e5612021f1c71b07c51186161827708c1352e8d9926f07c9327e7ae92a488c311846a54509a18e33da247c465018214242474c239b9a19ec73f459f8bf61b922cbc59f0b2e187a55dcc9f0595192e6b58abb0c962dea284c509085529ce4708ade86eb2ea42fd8baa817f02fc1ba8c230a41067e0cf8f8a8e0339241f78d5685bf0b7c56c461d94e61c041e9861c9743140c6c946598ebe1d5c32c4af18f462bc2584d1251aba396a57dcba116122dea57cd387205e329a539caed07a62b72254cafb160229cc2548af89b9b3b44740830f1ec927466b489329397272c4e8864f13a51dee105877a9b4f275c4f586bf1b4e26b26e4c7710af536a65738ae90a362bba6d3c9e7270227aa283c507084d368e21d84311cdd352e6d48da30872352a189c31306ae26aa6d0cba9175e290c7d38b4e859b47bc1664d9996fe2dec51b901f16851b4626b86d09b2f27ac66cd1eb175d050e7578baa81b70064013814301b5192e325853517591e463cb850c86270c4c03189ab19b21a8439486ed0de6171400c84090da31b443c84cd999b2171435b89ab00324b946d34d7d9ae243226adc5c51ab5354e6a98ac8987715842b2856718752b5637a90e68a470a84203829e89df) (q (ReplayFast.packedGroup 6 0x4440b68a6e822302a45478a9101db1ddc109857b015b227c46b87fc815302a44dd846d02222a0a054c14d01522a2c0568a930d7a08440b48a910ee64b7c0ca9040815b03b4541846715222a1c056822481db03b453e80e90422058c0548a8b02d201fc0d6416381da09141108783071e0d5c0b18a92848b29f453782e11521058e36e8783015201e41a8824502c62a0c236819513750916359872d157508961df8a6e82c704444dd80ed14fa058c54841ad8e0e44ac3de416381d2199c1718980822303b453e80a9151605a40888a6f24ca2a4c0b18de525c60ef2088c0ed14fa2a4433380a91516020c2ff82e108d60444543419581da31fc548877301522a2c35e80ed14fa199c1c385650f1e12e429f8a95150a2a34327862481db01e41108783152203b45498195137603cc16d82d9071e090c2998a7f1b0611b45414195952203b4549877301522a2c108914f14de13c453f87cf11f62a24474878f097214fc5428a9513122a32076c22124c603b4543846b14de26ec03e805708ce02fa076c22124c629bc54880a9151602b44dd846d24022a0c19e83530106222c53f40ad84420844172807d01d6044c3d587b310be23348968a85081a2a3445f8a950ede193c9a640a980f2248c0548a930efe1b3454880ad150611b423389bb150e03ac1658705152a1dbc1109263150a29bc02b864f1e5a251a056ca9101522a4c366877f00f202b44dd846b150e49941658a6f0bfe065404180ec832b499410f920101e60d4c16d8063124e2be2076ca6f14fa03b4170819514fe0d14122419586a64f0205fc0a31b1902b60548a9300fe03fc1f38a910d9a1dfc03c82210f1e0b2c9318a6f01460ecc2ff8731150a2a4454a865d0c9e1bd46df40a9952238640548a8308da26ec2338a87073629bc1088a850ee60d4453f81670d7e1f0c54484b9015902a60548a910bf608843c1838f032a261405f84b9151a11ac54a8a8509f22a1a0caca910bf61dcc1f386dd04421e0c1c780a5017e0654537862300c6020c8208d60832b0cf41e28a7f2082022c46a880f1cfa0c5425440bf952226ec02b884d06a229fa054c0a9044a088454889bb00fe1d3c42686670cca29fc53e8a8709e203f4537834f032a090c05f81ac844b2a44332816388d62a1a054c0a913762a4486788c711ae2a443b985fb011629fc3c18162815302a453f884d152102a63c1822100f2089412182af236615b41bb80e70151089603f83e70dba02a40748a7d09e22a44537861d219e0d3c3fa82888153260454840799522286411289bb008a01e4549866301522a0c86788cd0f6601fc108898120ce03a41ee4225808a01e4549866301522a0c86788c711ae17ec3b98a19011629fc3ad81638ffa0f14537411182d2446442388490e8a231c341407981522a0c03c8a89022201141128a8507463c8a03cc1110bb22a4403c8a8f12461efc354866b152a0f7c5434111952201e454781110cd6058c5434111822219bc5438a9100f22a3c0b1c16304910f7e3c7853f151a1c74542424987be2862088c079151e1e3c50c8079151e02a454189230f7e4104052857f0fe6380c22e891b0d26322a03cc57100f22862054c0a90492044436e86b28223104c4dd81111509104e50c846d00f1044650c807908ce2a1c548824901521dcc0228663042203ac22a88cd14e2104c896886310d221ec3da81111ee6110425144a986fa2a02251c4b71511104e110841288ab286403c866308ce2a1c11080eb10ce114c209c40d117e2a32054ca1900f202a425c8a948153286403c8467150e2a141248a910ee60114331864f0d0223342dd80a884932a445498a1904920f7e022904105f30294722424980f2119c54381638d522a14056ca950e3a02a68de8a8c80f32a3c0548a91015a01e44dd412782d6481a054ca8f1522011405689bb1e3a228405487b1024e49aa056c213008a198c05683df15222a4c53785fd21d9034e3bb911d1c6d02b62518412815328641088a870ce629f40748a910ee601143318925124215846a39095280e226c450917b0bde1ffc3d88a6f20de17541568113064602a4315802b00b2034c92e879f0fca1e14056824905f23972093c045042a12a4833802b01d61dd42b08663124a24847d491fd113602ac3ff885f08aa016c50c807d14de0c8c069879f0fca1e140b184bf068e049c93e44bf94de01143318a7f05a613c42ea8a7c89531ec44508d471431128e54884ab0dba1ddc03c89bb07be29bc542852920820d248c8942d00e629fc1a9801288272a245488213008a198c3548a9513062a121efc3df24ca2a4a1efc75b02db05b487a407984261ddc0228663124a248478e90951136228445387ff10be1ec446486830b620f7c0b58a7d0ce62a1c67591fd0faa49ac03c843901564c8c3d080d282d716c41098561070e03a42ea906f055a044c02c85d30c5600ac054807f0c0e22cc3f28785015a48540b587d087bf22843d8804500fa45ec83383dd94fa19cc5434323864605b417b8a7f09e2351c1a68c7f13761d9c54a852f12250c8e0b68f0b143105b61a88a19203e29fa0b2c52f0ee226ec10a90e3113a230c327872482a71dc4297821d24ca2a4450c8a6f0c9e084c871889f114220644649201209a0cf453f816722961d243a583230d0209b48e641378eea1dc45d9402380da) (ReplayFast.packedGroup 6 0x43ec361421f96fe11342d48adf0ef20a14031837701e628dc03c8703043e11b423584f502462d840378b7505da45a40a486d28ef3018c1bb80f3269e01143e280d724021bb4361470386ee2e0451b807916f640bc062870289eb2b7c2d4806306ee03cc10f9275024619b41bb91310f7e2c22226c04516fe16a43bc8377287a018c1bf821d205e3ba44c7892718b90dde1bb88a7116201e451b8e0506fe221c5c08b7f122e0dec5ab8e0916860d441e28e190eae2dec10984f50a2a146c5bc8fe121aa11ec22648b19c0a499445388b1170222fe51b8b7f1b0a212c5bd91bd16f122c651b926516fe08743be83c51686407c96a8b7a914f229c51b8b7d1c0a2dd49328b7f0ee639f43be83c5040a2d0a453ce0500f20dfc73e48999c02455a19bc5fb07990bee00782fb066d224e882871e911b34e4a0b488ba2ca3582444c06316110a1612f806304db457c136828504d63be2136cdb722be09b46bf4883851605947ea41298b7e1ceca2289010c661204094488187d6386a434c28f2185219e7c284590a8211ba431c34d24790896112807889371bd424d48478f62228478e47fd860a40c400b877f1691156e0ec855a82a3155451d8151142d016602c80310b66174c1f78dd08e6b1cac39a854e87534b341d485b31d551fd625e93f88fd3132435947d58722016c1f58e348f8b01148988e048f7f012492747bd80b6175c135935c838f05a40e347b58e9e4e023d9c3ed00b637da3d5c02b20291e861b6858c88930fbc224479f86fa01e456d81470a6250e23c2c0631aad10e67d184390f0a38820eac1d5136a220a3c2cfa308623e2c95c8fa3086a3eb23bfd1a126590f762be87350ab908c611883dc888f16dc22347178a561c5a3bdc11d1329108e1d08d5881f303e42114507841e1dea060c0c10a0d1d1614e8cb4833b003c0ce40cf8b7e033a31cc63920951cc654b82a88e5f085c4ab40b5822e02d2392c1e71b611c5e109917c88a703ac0c8840d1c4e1f1442f888d08a61d2c44c470780f24f1c4e447058c2e33122f2c29d0489127e079849e87c3138c27085e507c11b9e089908f0445073e6b182a315b904ee81f84fb0b42443c25381cf027505ee2e1817a8d370474708400787de16cc00345858cba11e489788e680c310fc0304007a75e001c2c2467188620182337c03d0b6a09e469291851e1d0d1620083448cd713b4009466984be018a331c45725b9139e788933108ca1d7c273465387b2223a312c07915f637bc82844b5887612d22f7cde916dd17665de8c4c8b7728ac79c4061806201822cbc0b919d1164e26493128b1f0b3425245899c8a12cc79c44dd89ba0b2a2b6c5e70a3248a4817455f8132004a0b5c56d02d515560a394308a53084c89f45198ebe1d642a78e32898b075c2ae44bf8daa137a25bc43f168905ee147817a868b0a4c1a244a987ce4f32251c2771bf9072614a8062830b06144d641c18802173a030c3ef0cf616c445885890ca5017e28b805f001607040e4806088ab4024688444f915a4dfa209c45708110f7e048806287bb24dc6a743cd9126351a1dec6a112f50ece1d988711e4210ec79843b381aa0cb41878dcd1eb210bc6124377965a2df417189dc868b17040bd42498d0e0922196c69b1b46398c21a8e5e8647393c2188e4c851315942b18c1a84930d9c0ed42458542018a11ec25f00c60a6a112c71716e905b603683cc82d70ddc22741658b26163c4aa931c82a70aa4009414d8e76356a093d03124f2411203cc079143102b6263878e81531034896407980f202b40a68a9301520d5436791c7024d02a653f816d150602b40a68a930c3202a45478a91042601e43c08357287e2a2c6f0889f1032049c93181f705b6090c1a09266824f02a454782131522054c4dd8de1114223243d8889b0ffe229c0a680ad04be015c54a8771124a248453e8c7f0cce049ca03414d81522a3c0a680ac82a702b40548a8f02a605aa056ca9101522a3c02b8a95015a059454240ad815a2a4c0a9c057152a02a45478153150902b65488a6f015a015c54a80a9151e084c6e4416d952202a45478057152a1dc4641889f0f76235c0b6822514de3f0453f8ee90ffa2a4a112c16d01522a3c02b8a950ee22a44641889f11ae499454985fb069a1b920b6c3e702d906560f5921c822301f4735409b86da0e0202bc225152608f45458111032a29bc1a780a9151e1dd4109857b113e228446b88c9152217f467b904312161d3c53e8a7f21da47bc02b809b124e40ba11ec19514de0d3c0548a8f042608dc2fe8a90822306540318111044a06540098243015201e4723832d1e010446122819514de0444356823d240509162f6819514de0894549834f01522a3c3ba821300f215ec44f88d70dce1aec7804195844a065454942258d5204420cac0a9029a2a3a0b5ca93029b0c8c5424111829a29bc08889bb01522a3c38c8213124a248454887771e3a226c45088a70ffe1ec4464822514fe13c453e8c7f032a199c90385d5280e41bc2d892f502d618ac3f48323256508960548a8f022226ec5448f1d113e1eec0d6c16706822f620caca7d18fe43f20b6c0a908f1053608889bb00fa02a4547821315223c7444f88a10f761ec44a381eb20820602088c111152641049328a6f069202a45478a910eee3ba453f816724f904463be80a9151e)))) (q (q (ReplayFast.packedGroup 6 0x9f62b385630aca223c13e80870aa509f60d192a711e909d666d800f09863adc2a4895e80bb172c646937300ba0fe42008275095612f413e8c6118de31cc963868c84fb32946898193832621044748d2884eb323402e8c8d04ea42e465c83f904fa21140c98d1284fb10047e78d3a84eb42e420083f90b964dcc63d8c6518de0f1c42287e3105a319a043c467187101762e587f307620ed447f801100ba32940d98d3680bb1fcc2e585670ac615942b08aa315562a9c554898907b2112c4a84035991a021c13e803500ba158c2b082751a1e2da45b585410f4509f6646803500ba021c13a8cd7191a3424687844103c109d62b3856116d62d8c2358584810f323401a945f00ba34241fe8c6b191a09d4687808719fa335c21b87aa84eb11044a741c98b8a511a043c4570b8a1a5c95b9357003e4374394873325ae1a4c368405d87f2164a01ac0351f9233ea01acfc9006a16fc0e488450fc6021c02e8d0e8393106c0c98cbf039231aa043cfc9010e31ac203874519e63bcc65785b904ea335a043cfc90056016c0c988450f3a335c08392f1010e32bc12f823e806b3f2468685d1078e3f5c459827d1a1e00d49828c6a84fb3f2468683c70b8a017602e903b19f901762e2883f10a64ee420f843719961d0468440359a1a0f1c7eb88b3108a1f8c2e885b10cde32bc01a805d25fa32fc13e8b7319e519be6868d0b0cde335a346c3c7032631ea1ccc68d025e0e6220ec3e9123610720c9c5670aca064a4dacd3719c610ec0f04955817202dc4aa49a7806200ec630435d84ce40441ae49958ac225842338c14931348c43ac89849303193c62849718ace158461d849118690306060839509b6081a492c5630aca158460e8491184122562b285611839106e2b38565083502ae05585670ac610dc44a8924882f246c20b49618ace158c2b28c0b181a1244604495787ce0f1c1e78d31080e31ca4aacccb083e33f24a7c1e119ad24f6219893b83c2338a492c5630ac210dc9d949238c6a4f723d5c0ab27723fec3d549218866347a36ac6d5246109d613a92fc9237406c1e3491387d20f1a477c43103c123a63c693a491cf00dc20b466f8b620a1496744178b6e4c6a1e7c5670aca016c1f583c884cf10c420b405d8ba2159c2b2826700ba08e469a83ce84c319ec33741a18ace159413081a08eab01fc3a5916303011a66203847885db0f9c20086990eaa0bb23c8c05b096d116e286845b0f2107ce69e81f319761e2a45fc54d117344bc3594527841a149a0c3c07f0422227c45087bb0f62061c0f5874a91631d3c67b425383222702038c25300e1229e397934e85ab23840f040cd8eaa078202bcb31043a28ec07980cd05aa015a42bc76f11dd0b5616a821d01e6499403181230f02249c82687cd9aa2504c2aac8ad18b90b5610e80f324ca018c091878120f6249c82680cd0016036462e943d05aa3a44022938f06fa1f346b885548f9b355c7258e2b0bd5033642b8041008e048a02bca3b00ae1acc1bf918e80af03cc10e80570132048c23486b30ece07748d490270e7a413c68b832c80af015c19e80cc80af2e4407986b30ece0dfc45380450f9a015c5c99131287a0b242998b46914f327c3e68e4890eb097c311828486cb063c1b240bb8176441a413c3250d39209690c849123c50e5e1cb93f502fa429a40dcae515d62b844b88aec902f29142fd8a42901f0c2c1888e4c834b00748d486b5034a10b23e6ce0716c91f1659589db05c62db23bccb6516ce21d45b4474b842245c227acd9102fa392a1bbc31506a20d5c5a18b7f06ee2e047048b5706f613d403c437782fe0c561c58d030e5a2b5210fd37f284e113a0eec37f02fe1df40f0907b18c6087c0ee837f22ee0df49b6421f8bda0dfc914817f0efa1cb410f835318ba0a1456f421f82fe39da0eece730e5a340a0bfca37043e08741be837f06ae0d4419e81e106ee05fc18a880f0ef2082c54f82f303ba37ec3a5881b119211b48678aa08ef30cf41a88357043a0c543b986bf02ce0dfc3bc87c325aa2aba3bcc33d06a20d5c10e83150ee61afc0b3837d0f861f1496a8be2862b059c1c2837d06fe078455c8be90416051c0c782f3062a0c843a8874909720d9405288271c7e07c40738c1682ff059c1c2821d06ae0cf440b877915722fa46148147031e0bcc2b0831506421d241b28825104e1eec3e681f102fe06d4073807321ed205e109820b1569203e55b87c517cd1de6407820b0ef2309c0a387750dd1203e80f8ab48f8b051c17983151bf51de63b985a9828e1ba21bbc37f06ae0d4419e8bd517a62a643b9820b028e0ddc5e883170bee2f2c28e8bcf1a8e4b8444f8bcd11ae13a435d8fc4889b43442fd88b886ef0dfc54c814703c212e417c421f86ae0d445be8b43146e2dfc4ee81670d7e1dcc10887c316ea12e46cc41e183c2087c1bb8b4316fa28dc226816706ae0dfc5bf80790d7e1dcc105901f0f862dec25c8b74889b11345bf8b8106ee2d0c7048b570b521c0e1bd80788b5311345c084f5917e1aca226c21f06ae07821bbc21f06a2078218ac817101e0c5210fc1e106ee13c470c821f110e366210fce1903c20ddc2788b7d146e2d0c5bd896100f1014e1d7805283c3046410f86dd06ee0d642d480f3008a07843e242ed970a188210fc21f0b520a745bf8377240240bc02287c50dde) (ReplayFast.packedGroup 6 0x115c57a41a9991a15840438831156903460438079035200dc64680d103c2339c0d98c9881a307cc068842127b906a60438037006a32342b38561157e303c53181a9087a052465441a9806e00d41d085670ac225c42658c34810f00dc2b18561010e06a406893d7184106a604385630ac2171439e865f104618d48a183bc810f021c39d85c5006a32342b185610352308421992b71a3d06a6043854712ed021e01b856100ba151c0438c1514be053c6524087806a0fa4646405d806a32342b1856107d2308201bc035191a00dc02e83c7010e10cc21f81f31a4e1cec262408783521a4c1e390a906e6017401b85670ac2303c1448087224e07ec0fe81e908ca135c55941e98d2642a43b282ea810f01742b083c7182a05143a681e903c61d1c615833b03521a4c1e39371051201742b08567181e42a41b9803722861d84043840508c9021e0d48693078e42a402e85670ac2303c4cb837303460a2401b80350742323426c83d907b60f4470e85110c5e2fcc8ff85bf010e2b2a144c3c700ba0a2426244058402117c76d86b285130dcc1e38037278906a61e3837300ba00dc0a28c8d0ac2225460a840508261cec395851303f615844cb8567181e13841ed83d103522fcc02682888827051401b805d06e615841e38c15080a265c2b38c0f112a3234999855d0d221c44273937107b20f442d68bf30b8a0a22202c5610e9a07a40f18747268a24ac615833b86762ad21e3c37300ba00dc2b28561098e13040f9850b0a1a1d7c0fd921918390ef60f98c2086e7158c2b0805d006e09d4610433587463082144c08719710176056805c83e700d46468433087a348a02ec0370ace158c02e846704ea30340f985670ac63d7c6064275806a2484646405d806e00d464689210ac601745f88f5f00ba158c13a8bf080bb051402e8f5f04eb00dc0f9c0a5066a3fba02ec1e10ace158c0f181ed03de303452e846b0eaa280201bc1f300ba00dc1b9911b014907ce01b892301a2159c2b08c0f006e248c068845703e622542b091ef17a107ce22b8459006e248c0688895028a00d41d0856103e642dc28280f9132e09d43668481173a01042098dea84eb158461481e30e8e1ba452f41f388ae00dc49180d1112a05142b181e30e8e158426f888f09c21d7c0fd850f18ae1ba4533405d806e248c06881450ac61584260805d03e609d422b84df09c21d7c0fd850f184109d601b892301a213040a2805d077a07ce2b385630156115c606814d930a1d6413a40ab89be3064270405d8ace159444a8c0b08ce11ac5f789ff0aca07840f181ed03de1d5452d4037898e017422c8457029a119c0e4857d0c8e344c01b80ab1a75053602e8035191a158c2b28561029a3074627843f02e71084a228d3e829b017422b845902e650642638145006a32340f187470ac23a544478759029a34fc21f8a5f17a21ba4614405d828a131ca0c81f300ba223c65541f380ba3d6c5d082890afe15f40f9910f1f0a1372144c035191a159c2b08c0f087e07260e48d3e83e700d4646874d0ace07a40f187470a86150432e8d3f087e3024556833b182105cea0c84c702e6400402ec035191a159c2b18565187230ec6198c0b0a860e8c02e8bfa82e7506426380350742158c2b2845724860f1c0f9817305120e8c62241f38aca158460e83a3188d05ce1f3941908ae490c28084210a061164263857f0afa1504235868b0b1a05cc8ff81f2878f131c1e3941908ae490c01a8c8d0aca15842338c1d20320fa621f8d3e878f50642b38565078e40045fd43c7a832158c2b2856108ae490c6008f5f18050ef62b38561181d034601a8c8d087e10f46a140ab93464a944338d5c806f323401a803707d2105a043cd1f010e34fa01ac0d11a0a00d464685cb07ce0ec426184ab256a164c6528c751a6e34ec05583ed1a3e112c68943b58ac6158462b93d518a909f60648a0e81a300d41f38d0501a2172c1d8880b256a004413e86f50de21bac3518b9f12f6004a13ec03507ce341440580110b9623fc2b285610c364f0c2ee84bf0a962e62068cd050b9600d41f38c8d04fa33740688d270e7a479c480863309024f0a068c59319461fcc69181b30ac61584220840518e2041c06887a50f4e225c3f0853d25e212ac48f8cb084fb0f9c2c983b519321fcc13e8ca8876b0f9c2b387f3095212ac25e80ab1a5a4e944378853263e107c6a1938f19a909f621b81e0845f177c117912925ee18d41de865684eb1d5c41240878ace4c7c7ec88bb10b21f8c3d4875303c607bc3a385b9250225142fc88bc80bb159c2b2846d08ce2af460580c9140d00d668280350ace158c2b285610b960174043851504fa0ed413a8c0517fa300c4c993d1034625bc0df81db07b23b0a13ac51519a60fe413a43b580ba334c2b385630aca086c0ed81a3076a0fe4233911b250e30e21dac5cb0ac6159460083b111fe51a481a427d80ba145466985630aca112c13e821b03b6415c0d18467180223fc270427d80ba112c28a8cd304eb172c13a84e11db61fd213ac5150ac615942b093d7189d021e01a805d0b9634dc26187f319b60fe4006801104ea021c205837f076a09f42338543084d09f63a687470aca1584629872110ba09f21dac4bf111e4c1a13ec5650ac230744c08442810f1cfc2b385630aca09f435793070d2212fc9999331010d)) (q (ReplayFast.packedGroup 6 0x290c3bb899f113e235c1ab8a450d7e1b8a01aca2315d23a3456c40058ee60812001cda51b6a12cc6af400181a200fc69f80371a6e00040018005006a12ac26384bb194a01a401d845706ba347a01ac0371a6e000400180050de20174240872b007e34fc2b0805f00d200d492640698002000c1fd85dd02ea2c5201ac0371a6e000c378805d09021cac01a80010bba16fc235801912ce156a02fc0371a6e000c378805d09021cac01f8d3f0002159c2b18cff01f213f42bf843107fe117c606405d806e34dc000800307f6494422e806908de2c54645857f0d2612ec27f90cc807f00dc69b8129000500de000805f1275000e02e803f034200d4068809f1a7633d465c8311194a00dc6948cf5062232941f784ad0005027e0d08cb900ba33d401a8311061632946768047098206aa02fc035085e10ec68f86631a7d0176068803f034200d469d8cb900ba34a40928ca500be12b401b405f9a52049465283ef0005017601a805d00be329202ec3ef013e12ac2598d3701f201749508d3e813f2364417830f0fca33b4818869f06324bd4661403f834203440d48c75000200d401f811d013e0a446618ce31972064c80382d08003000468941a999ea06a463a41ab83a634620d4c1a1000200d46898cb907fa047418884551949064e01a80011a26165c0c98d1e81a334142e580d083434da401a41258962442446c40d1800200d46898d0501170fe47fb405d873e404413340058b7e177498140038b6600c41d5882f10d600d42b18565048e337c2448125204500060028d290d26000c0d0805d07761e2c06881a90356022c28a930b01f2000469f408b834203444d3800300ba0eec3c5868d1fae20bc0d985b30756022c65241b3800634ea0d5c1a101a2269c001805d07761e2c3468fd7105e12ac1d585b31a7506a602f80348343068401a803f000a34a494b8ca4834303440018005006a34a469d8913083a20fc25584b310a603e40c9c41f0ef6334202fc047252d000e02f800302e716fc20784190cb2120497b4003800634fa02fc0031a7e017c01a89232032196432e93df0ace158c2b0846908da30ec61e8a630922450c455405f8006017400280351a0234cc02f8c73079e20fc42989231a36107c9628ccc80bf00142df80350ef607fc3048ccd196633040d08cde800700146948003053a00d4203805f25820a74203817307824baa0b9c407053a402414e8019006a00fc2df83bb173a23f41bf86cd260d017e0018035080e269425d89b5006a017465f841b107e214c4aa9376800717b402e81731a0a12ac00180050b6e064c21d805f074a20bc7eb8957124a119c4b041938956000c0028193134e0eac4178fd7079e31cc25d8c788327131c2608d2c82e7034463a8003000216dc1e78fd7105e232c21d80051a5203e601a8d370276347a068c05d1a09021e01782650471017e01a80c50ea6159c0f181ef0e8e15845f98bed03c211ac5fa89fb22aa1a0a001c05d1a0a0fac63a40018ace15942db843104ce000c7ec83c9105e000202ec5cb000a00d47db84bd1a51001601a847b000a4ae42e58d371f923fdc652937307ce12bc0c98c74800b341401a8005096212b4652803783aa34da002c005105e3f5c01b40058ac6159402e93a50732122424380050b0e0eac1f383eb006a329463a8ced008e401402f896a80bb21b441e8037879e106c489803518ea330c69d8407134900d66468035006e021c0b98d1300ba329425893a5083a21b43c68d3b107a20d41e7841b11be31d46618d3f080e08ba02ec08701a201742bf80f91a5105ce04380d100ba15fc07c8d2900ba021c22b80d11eb615f42bf8ba100121b5c80c83e7006e00d46468ca51a7e10fc9da40f989f6443c73240d18f1e0172045c4b31a6d021e68f8c8d127a00d202ec0350ac615840458087180a0cd42b185610116312c2b185610116021c6028035191a308421e805d01f20342043c5630ac2021c0458acf0ace30f4646846904fa308202ec5630ac2159c0458c3d08ae15946278d370976223c1da903d00b903e604580870ac61584610938503e5034602e808b81a2021c01a83a10ace15840d48173181e022c2348a03184e03e425d84fb09fa26542ae85610aca30742b38c0f07a237645db8a5f0ac2159c6078565183a3e5c5e889970e8e08142d18c29161a250430c8b351bbd03e62b28561183a159c60783d10e8e490c5e88a5f111e137c6148765040a03e460a85650ac230742b38c0f07a223144cb84950daa16fc1ef84088117159c2b08173181e159460e81a901a21454043874d0e8e022c0d9845d039206ac8008be517a207a42a28c2b0e42238c41082f306c907a604380d10e7e15720e4c4bb09fa135c1ee82ca8367022c2b3856102e6303c4cb80d1010e1d440f181ed0e8e06cc25d8c150aba07244a08c290f86297a0e4c5610ace16ac60741b38116159c2b08173181e159460e8f110b55022e2b0817317e6159c6078565183a078406887530e8e13ec22b924317a2223c6148c270bf6433c4638a5f11ae022a0b9cc8d035200d421f80d10ace15840b98a630392323401a8433006e051c6514173991a00d421f80d102e609d20d4c0d1010e00d464687530ace15942b08ab5159a2afc49a843f0352270c2348ad1143e2aac1d18ac50976471454e903715a61aac447943b0ca6) (q (ReplayFast.packedGroup 6 0x18c13681591ae1023e12f80630026097c11d86f51111019e24c80da802b1e0412f8063002a019c142808f04760a6c7de80450712026c7598257194e14642cc81fd091d026e428837d0136233c12b8ca707ea29e204dc64106ce0dc42aa408f808a1e0436783531902163404f90d70135019e12f80630026011404783fb0c1a184c00a80670032097c276896714b24afa047c067011e088423c408f8f020e3c033801504be018c022866b257e233c68a80ba80cf005412f806301ea3ba4900821d024611a40ea905d09da249c3448298802b08c403386ef002a087412a8233044e097c031878103c2023c0918de708021182047c25f04620d4c00a806704ca087410f40678f02005410e823106a6097c031828515f20914033806b023648a200ac25504be018c14c822704620d4c23a81e10f1e088412a825f00c60054227834526fe201c5d08d6508c1005612f825504620d4c119847504421e3c95f8fbd00c610240f48ff318da096c103808f0016005c28b8045123a091c1b789590a7e00520f4c4c303d1099612f806304aa0a62118c7810461095612f91a6848f33c4445424598ba249c12a42338f02021412f835304664e6411d82848467097c0318d7104be11cc3c0838906a601140318af9022e08cc165892704aa329c0e2898e84671d7c28c85e700161f32118d0f52791021687a8084845f37243b88892840b082c1a68f08817f01f405f41ff8baa090c19c41f38e1e42220f8cf2710e23c820f7d38f226107b66af90ab1b6507a639a92a683c73e3c14241d58eb6126c87a41c98c7224120dbc88f0d2638320d9c5891e4506c66e98dc7061e37ca0d5c03713ad06a61858f14834b27b44ea89e50b2a277a0d0c3511b8106561c883931efd064e4f589d7006e279a0afcecd0882375a017c02f21e505060f08f1a827322047b7412789e6049c6eb8d731d623b3475c81070f21049e7708da51f1a20a47bf85b900b6128a072c2e50eea01f41a78195245502560af837f00ba1cfc39b872d0d2a0df49f48d791ec600740d58fbb078a43d418a8329064a35241428f2f008a385456f405d8d2a017435a85cd0e7e1cf49528141012a0394093809927be057c022822d07ce04e411e84f282730d4403141278d2a017495286b50b9a054c072876502820254204845d0272057c02283e706fa06840938d7c82730c9434f90bd2706138a072c69500ba1ad42e692a50e6e1cb4072815306fa3522072c063013e1a5402e86b50b9a4a940af83290325017639b872d00ba16340af405d8e7a1cdc35382330d2a1cb439f809502820dfc02e81bf126e06c402280e5014a1dfc52a81a90812069485e8139050a2b8a0d4c09500ba2f846b6405d8d2a06a437a91a700c601720d2c305002e40c49c1943b0466102438d85ad0ffa3fb432141418d2a172c0d58141060a003c1b541418d2a3ba435a41398d6a1b3c1aa81a91da5049e34a830702723a1c64393de81cb0504815858f01ca129a04ac0950e6e1cb4093858d06fe1aa40d241b18d2a0da4997801d04610696022918f05f1049e04a86a706fe1cfc39686a90d2a1cdc3f69383060a40c4093943b001e005c1f183b7034a0f0403c918f09a61de20d2c079231e1de4269829d1c05025604a815f86fa4aba04ac15f013e0ca419881a50b7e173404a41a582be027c1988329034a25940d941a58d2a1ad439f837d1ec5057e39e81a503564f7c1bf81b10d2a3a1c39f81b70d5a12940af81c9060e00749a088e10bc507261b4804506b6129479c8a2b0fed06de39e81a503564f7c39f86950d6a12ac0228f6306b60da43fb41a583621a5439f8233034a173435a81bf1f86461c26a800d001e12849b68b3f226d06960d8873712ca1a5439681b703aa0724356837d046606fc1838017244a06946b1804510362b720e4c1d50e6e1a5433a80f50391075634a80f3039308741be8520836f1cdc1e241b18d2a40040a093e883431cfc39b8695060e35e40d041ab8d2a0df418181b1013e1cdc3968d4903560cc40d9c4d5012906c639f85cb0d2a08cc0df8ac683571a541be8307001e172c39b872d08020edc35486548353186495241a58a9e09620d0c01d085a24e42c881a483270cc415041758db2027a000c001036105ae0008e5c825300048e54125800207c207cc0010fa1035600088f081a30004454409f8e6e1cb41654095848a0a92034ce411c8610c4725405fa10a035202ec0130c32054a01fc0c900f100de4d6821302ce0d1c01b889f007e27b41bf8079028e060c3db881506fa486c6fd403fa41601e41bd8e0913b100de3ba88fa806b14bc0f04005867a00d41058149000a00fc4f34005806a052400284ab035e0cf4774835100c6029401b8ae917522eac17085fd0d8e2cdc13b902f062a4da47184037829214b418b8c91175d00d6002833d148226b45218ee906a2291402e8a22800b12ac0028035148214b401b89ac80bb17f45614037835e290c0318095133e22743e3902f231e03140de4035867a001401a81af008a018c01b89e717520b8459b821d01e644c4817943d02da0d649c790fb1ad61e040b586c30dde35a201bc1490416219429681e502ce15d44eb889d0f8e2d3c0db82e1018a40bc5934005867a00dc1058149000a00fe432852d03ca483a002cb4d175200141ab8baa806f2904518852d067a) (ReplayFast.packedGroup 6 0x177c7f5828f052a04c40a6825f0c3226ac1764131823605d47f5828f026242420bad02302360a3c7f59090829b498c30d411b80c63fac00940ab8972119c05583d707aa046c236932124ea1aac35186cd003212ec2d684e305ba1dfc0fd94430c76476c1c0411b829a12e407b8467023505360a6846d0f0640d4070414d81560fe477e8025029905be01e8a24807300ec01c940082374b6421240bd9122364c213921f017a081a055c17509be1d9405584c709861534447816f040211b48f789cf097203dc2338efd07ce12ac166811b20fa4b64212819900f203841618709062223441ac829104be0b6c74981a5019206c20ccc175097202ac2a6846d01ee04a20bac4bb0f1d05be27084e5097623020a6c4b901ee1e0c2369035025301e44d78a37028e2df45c08b790ede242208dc4bb0986273c44790f9081103de29f814c81eb084c3ba857b113e221493f87bb0d7a451c1f693fa81db290c4d68a2f280e290206dc0db1c32036c200847912a6100423c926501b3036c20080d881b7100437a85c10c36439420085c10dea18fc30d40d98b9e170495a8f3681a310042e083b10d522632050c56f0e36102204dc5bd0b91021e10a86e680f719ec21c40778b72021a000c04501b2026c3c08015144601dc57482211c32413419e8ad902ce00041bd837d00f21974577820b028e060c3dc87c703362b9c81986ef0b02125c29f93f28003026c00a807715d208848268ad91c320cf45118adb000249d4571814f102224b457340018136005456d8a2300ee2ba4110904d15b2059c1c28e19067a018c03c820b031e376c0a380c500021c1c073812280ef026c00a878101b2011403b8ad91dd24134640858d257e07dc10c82f106da0b6403c8adb05560d8203bc09b002a288c3c0804506320cfc03d8ae50d9a0b2c03b837b0e16028203bc09b06320054511833f00ee2b9c10980d90eee2b6c068837f00f2051c28e85f681a32b9c2b88da924a647da03dc0d901360054511821300f6207418c833f01a101de04d80151446084c03180d900ee2b94009833d06a62b6403d881d01a3257456d837b06fa028603c84cd15dd01ee3bb88a30af501de06c809b002a288c10980a115ba378444f88190f76226c02286cd15662bbc32e878120662b6c165870d0df6018c009849d067a0d4c1848ad9234e059c17993e51d4201ec7b0836306423bbc03b85b90d8a4652050c0d9008a026c3668ab30cba1e0416587110e1a40cc3bb80151446018c05089a100261274a04833d06122b648d38167160a35a204dc0ed01a22b6c9f380ed01a22b6c04d80db15d247a42c580f70e05034606c809b01da272406d8ae923d21dcc06886ff15de0dfc03c818f01e9034608d838301b2026c07689c901b62ba478e889b042a47a43b980d10cf21b7a08dc0d9013603b44e480db15d23c7444d882123d24afc02287490d7a1afc5728ad9226a046c0c7819900f22b9c1bf8aef23ca4714571411b81da036404d91e90d7e2b643a486bb1392036c5748f1d113a230c44f88d7113608543b9804502360dfc577871f0252497c19e86e4823722743e380790af22bbc5598a23091a2b9a076c09b01b20b944d6809b01b6036417289e701da47a204dc06300260cf406d80d9008a046ca1a809b048605bc1708b371676084c2fe8df9164e0c9411b831b166505be022838b0236026c28c82cb04860364a1a80db15da2ba46fc8ad9064a036456b8667070e036c574943515da0b7c37d8d471136034435e831b15c9026e06c8045023650d406d809b15da2ba419e8d47113e227446b87c7118607840b7837f0f3d05be57785eb1231046ea1e913101e614cc1ac40db80c6036c70c91a7062a2c2206dc0db0d66036c57780d902de11ac2368ae10c3a078427c811a82df288c06d8aef01b22bb43b987831392084481a80790f1e14fc0f085eb007e1984573411ba37a2b9a06dc37f00f2386406c8aed0ee608840228a2306b2082c2f887cf02ea2b9206ccaeb008a005406c8baf06fa0dec5d8807906961db406d838b1486212c0a3820b17464b8481994671735036e00a80d9175e0d2c1bd807906fa2ec470c80f71751036606d807906fe00545d78b5d17621db408c833d01b227a47048b4f148601f41088cc9173605dc0b7811b175105be3c1941a82374d2c4578b910a2a146c5d181a32301036600a811b01b2035c4b9835902de0714643411b9486018c19e837f0cba00545d7934f01e2046c5d4878308da188c30e8b6d10ea078404185e71bce229208dca4306fe2ec4086d35103c103d66d881e081b7290c06d89e9002a47a41a7807d13d247a495f804502360b6416d90a1021a38642998851171203ac07a411ba3d2039c07a810d9eda2ea207acb5d031e27a410681e1019204343d687c7284a4a3206dc1af002a08740318a4301b62ea43c18e1901ea048c81780f108da188c30e8b6d10ea07842b6808304b2379c20c88a481eb018c06d8ba91486005483d846d0c461fec0a3824681b7290c00a8baf069e1dd406d80c51486082c9f140db82362ce45218015175e1dd41058b5d031e0e0c031821d0246039c07a90ef171215ec06d8b9b1136217c44c4159a53e0aea08dca4300c60054022943d205e44c4079868720f64fbc06d85330479036e5758b4f0fde2eba05dc42905a9023e047825f0137))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6932800081cf0114000862901ce49945a840e7808a00043148b4f287a093489880f303de0874030902f0ad2039c1499369185a35a2073c6dd068628c43b38e1916a604345a6406580ca4da40738e7f2289039e0328297043a40bc649846b0f06039c8d383570e4641f2073c0f100ca0a5c10e812301ce173c1bf837d023a469c0bf873f045904760008a3500f22d541a883570416063c5a08b6f05e605aa078c065052e4e642e7811d0f160874032829719261e0c09180f108d61cb436b411d843a019414b8c930f064e642e78e85000201141ab8cbc81271db49848720811703140398c9280cb01949328353011e288c5758ad901162ba43bb8c830dc2227403c88c306fe0dec5778adb0dfe17ac38f408b80ca0d4c04792650046288c56e800100c6022c03c81470dea152c380408b95be2bac1bf927515de17ac571876f27ed0196049808b00c903360668eed175d03367d38337169d024e7ae896521f10196032833d161201bc1a88e7f0546090c08e80930282033406583cd1751033606681419482291451886e50d7e234c0ef86de819b032c3b983cd248d032e5d58b5119c2320c0b386e1113e01e440c831d05e60332049c2431be20dd440b82130282032c6f085fb113e2d443dd881902ce024c0c14141848637c440b8375281e032e0658bae823b3a740328b09067a01bc79d82a304860d4407f8d8d02123ca4398902f25163a146f8406f80020502032c08b0f0601944b2849b19dd0196032902f270e08743c7806f06a20a8c316873f015d019608e806500df000430e8f3a80cb1e3c0ec807908d60a8c813928b0e7e01bc29f80650f162da45b7884b16e105065748add14462bb45758213089904e61878d56823f16fc30d405d8d2a017435b40d18f2a2362035c34d008501860319265011601ac030829d013203445208b6b17562ea42fd834d1efa1d9c83240d181320a7404580610ece03445218a45146e28d491985f481a31d9c6708073042615ec44e88c30086245c1a68bb3175e23dc297901d00f203361bd8b5e8163087404c893f06f622dc4c3408b80d602642378b7323be01ac5f0808b067a018c03983511b323684066807906fe02c449f8e1d1936058432780d118fa2d345d58ed7166d03465178a311dae2912066cda1019a0dd45a68a411756051c16440cd8a62083c2ba889f0f76235c0c48a31148a205c485408b97c201ac04c81a100c501ae035808b019a029404c91ad1c320184031817f023a463c752406b819a01ac03140cd8f1e14fc3a18063077e022c030829d0132507c96c80af08d610949b5811d004a07848788a568117018c908837f00d70efc3594065948628dc3eb8a3880c30b1c031821d24c641da021c649000e367c9b9802b8c92001c6cf806100863aa47b586091ef200ac7bd8f1b050638f413086031ede1f7c1fe93190f12111c7b8402b805601840038d9f0c9218247b580431d5200f412f86030fc220dc03283e720320ea47bb842f032901960038d9f1e361a6c6ff8f6b0c92196c0f086351169010e021828c80c3001c6cf80610bca3c6c00082a11c321a62030c0071b3e19249c5402b80023c6a003c0cd1ed6022c7bd8f1b00c2001c7bc806b02f600ac15f88ef1ee100ae78d804500c2001c7bc806b02f600ac02480cd1ed6512c16b8b2b07d63dbc0688f710172069c03280e3023e2ac400440d181163dec78d80cd11de3daa045c061255a00aa035c0610056053478d81e10056018402480cd1ed610c403581a71ee101860a0864900e6001c7bc802b04f6033411380611e6e03347b5822701163dea066c02b000e3f2c7bc408b8056001c7bc843108763dc47bb80b9212650a424040619ed63dec1f38a1d0c4212ac218843b00d6022c7b8402b80563aa46ff80071ef201cc009825f1e36236c14f80611ef616e447982ed01b63dc47b593190271018678d80071ef207846ff903d0cba3dc4068923a8057001c7bc81c11ed6001c7bc802b1ef637fc78d903d116a0782015c0071ef2070478d86450199001e01580070bda01cc0a9806107de1a12030cf1b1c7a2db2015c1751ee217b401580071ef601cc78d815302ba112c7b580610d9637fa0bac0071ef617b40398f1b02a605741fc86711ed505760038f7b0bda01cc7b784091f8e4ac46ff400782ea3dac0ae8f1b000e4ab46ff400780e6004c12f8649020e001c2198195a8b2196a0bac15d0c9201447e1415d8bda01cc0a9408b9eee04ec48393f480d700ac04c8d9f07ce03fc1fd873908023dbc7bd8f6b00b601ac6ff84b704be004a035c02b08023dac39c8f7b0b6e02646cf83fb1ede016c0ca846907ce03fc78d81e1087610c47bb8f711742413c7f29059190e189c78184fb00d608a47ba8ee5289609ac3de85d71dea4ba43f3847f0fb100ae04c8d9f07ce03fc7bc855f04be427c39c846900563dec08f81171e360aa415381e10092022c2048f6b14d243842f4843b0862229c7bb8f710f7e424c05c8ba105b21d72045c67b0c92022c7b782ef1c7505369568f7a805737fc7bc80991b3e1ce47bd802b029a3daa015c02b1ef105360308f1a805702646cf802b01fe1ce41fc8f7b1ede4bbc78d4131812a33e208dc20103ea13243f4837f02b901ae035811b065e25241fd811b03ea0cbc0358201027a252418083691261046e08d81f50b7e) (ReplayFast.packedGroup 6 0x414f8243055217b470c825f06f60d0c1768df1193600a40738c8e8137002c020804d000201b414f82a90bbe09740228047001a0e3c0fb82d919de0004154809b04be0df4160834305da4f0a04dc09b1a423472036c04f008e00340368027016a40649f9853f1322078205ac06d0f1e009a058c9ed148e2dc45d88e2f176501b6000835700da32ac3c7406d80020d441ab806d0123365c0468f0703560b8c517901f164d022e052837f27c101d630780ce80673a8c6e980331c5901be35181bf090100de3b88213000e00dc01a806f00ea0244278808a8123001c3b8803700de01d401a89c901220d4c4f58601079902461f392ed0ee200d44e48091055e090c4f48c830bfe1fc444f409187ce4bb43b8936f13c501d61f38065008501be01b84cd00f208643b8857107ce01d40328c83113e1eec46b8091011a167c5a893e51f8201cc03780cb1926090c683409187ce01949004075806e001c3b880350356275c4f5803707ce4f949768357008500de1a08349006e2b641a19265030a01fc47b888700f1014e9328bae806f01d419e834d069200dc0298213000e02449328baf1676199c4c1891681230cf41a68349006e014c1098007011727544f486671306277203ac34d069200dc5768ee91391014e2788aed2402272201bc3490ee2001c03f926911ee226c450807910421ec43a581e703d603a4415830d06f649c456d84f1165100d60c39268800f00d4029834d000e00dc0008067035601fc0664067869a017e1a8804280a7001c01a834d0eda017c4f3821100fe0ba46648b4d17321b640bb805319422cda029c001004e4eda003c035069a1db401b83e700be014c03c8d85028e0dd48f68065000d014e01a834d006e0f9c02f800100a62ea44b9821301ea02346b78b9b0d7605dc032837b049e02c480b898708be229a029c035069a1db402f87190b3e2354461833706f62d6c37f90650e3d00d601b805f00022ebc5d5876f00ce2d4427883511676336433389eb043a0f143ac824f00a600d403c405387ce051c4a1808b11ed00d65d58979006a014a033cbab07ce000418c816706821b8401480cb22d601e410b8065048601cc6838c9280bf00dc00087191c321e0c3c7835100be1acc81a853f00f2212c4068b4a80bf0f9c70c806500020d4419e878f0f0600dc38c8b5113d6466c3dc87c70d6640d429f807903362e92029c2131bc2227442d821707ce014c03981e11926193c06284491c25014e10b871900c2078432e8c930c9e36f406b8d77022e067201bc001110e011400083570f02498c0fa8719070231dc0298079006e0f0c02acb4d0682010a029c0f1006e01e4022871913ce13340c28c810f021e841c04037877e0002013c33d000a00041ab8351004e370404680290bf6039c4f38b4d109a2902014c9eb17562d445228ce11c51009e000835106ae0cf4002802900aa01d464d808d006e27ac5d58a45004e0f0c03c402780020d5c00289eb042a0d4402291e1012e086405a837b00be02dc02980df06260244013838b0dee32f496c8c230492146c16c8ba50402019a048c00f00920c040f0852f1845014e04b81db23f2266404880530516052a05bc097001a43ec4cc405f808a4784002809712b6055464282d90ec602dc02f80c302360b5205ac54703c22e9491b86fd0f2500de0468c9b006e28c45a68213079a35bc33d8749045d00de64d8005006e050c1bd8c8e806f1afc01b8fa9218e266a046cba9025a2eba03ac00100520d5c1a88005199e0cf464d808d00ea2ea44f38bab169a29043b780b480eb04dc2958573113e22743dd88d7118614ac03a81ad05ea291203acb4f16a219ec99e4055800218640148075000a17b414991df067a0d4408e8a45175e2e2c1098665021a015208ec5ed01cf0f344d68a31042a30fa03ac005005217b400086190526477c046804505ae345404b8bad175225a44b689e7170e2eac3328351169a050c5208385057201d438282fd17310236000808d175a2ea44f38b8f17561dbc1a88b4d148202d60a78798811b0cf40468b93079a28ea046c137067a00041a88c9b0a5615cc6d3889f042a1eec72d8a45035a2d4202fc5c7062500a639e873f06fa1cb41bf800500020d5c1a8819301c2078401f80292142233c23a402985aa172c3fa850b0c4a387a002c2c50002097c02280ff03de50f40799131000a0dfc014829316e60a2c10e902f02da0df4173873f214220140f08e0b0fba0cb475a805e80531d9c002c0e7008a50f412180010c5203c4046814d000a0f9c03290f50ed60f9c000834301960bdc9234005800205340788045287a090c89886291be2026481790fb000a0dec96c82c0800b01140008629287a090c078814d1be202648179131016a0b1407f825f05ce20143ee8809106e02340f780790f7e382ca248029000a0a4c1a1811c800b000412f82a91d6a001411c83ab028e38b208ece570002097c02280791c161efc0a48a1c821b48dc0f0408d81e20114a1e8001012e04740ae8d0b053a02645b9808d146a205c0008045287a093489880f30c52025c10e810d027a0d0c510415d81ce03c452286bf1486291c3b78001008a50f41218629205e03141a18e0914660dec03c814d08e229020a6ce19028311b4032411d81e2291452380e7008a44c415b8dba821b0eb42b4808d0245)) (q (ReplayFast.packedGroup 6 0x218202cc9b300b1021e0758665010d03de25a81f081e72ba45118ae315de200c56d40cf95d2288c577803715b902de0008d571b120c3c8d38d66813317ac79e409380e210e2041c3c123fe070c1e540718cf6014a036c7390e7a1692005c883001626e201ac06d148600d40a484ab035e0294038811a806b01b403889e9006a0cf4521820b16fa014c0418b6d00fe24a43d888a11c3236bc5d4408380da06bc03889e9029600d419e8b9116fa290c02980831752119c3c78b890a2a14fc07582531745020e0d780e1041614c470f85751142131c3d8908d125101c601a8a4300e20d345d74071982600d601a806d035e05344f4814b01c2014c6f64035975201b45be8531006a2e6c5218169028e3602036c07902aa01e40368baf0f0201c419e90d680e3290c0418b91029e01c45be8035173605a49be8ba901262db443c8211029a27a2049c071148601e40368baf01062e440a7803517364df45d4878108da41c402189e917460d5c10886fd08fa2bac03e8876810701e40368baf148649d45d4803716da020c0ae8042810701b45d7878114860d040b586cf169d01c60368baf00f22df429a852f172249d45d4406d80f201b45d4912f17622df43c193db00e214d42f9407180f201b45d4912f176200d45cd86bd06f62d7437f809280db05543ba8a43006a2e6c5be867f113e235c4314035948601c44f48083175e01b45d4821300a6351c45087b1006a2bac1a7807d011b4774915403580da020c067804300da2ea40418baf1a8e226c42f8035068e2d3c62c8b3911323e5c5c4403580e227a40368ba9010633845d7821300a62db403f803524d2492c19e834f11422d3c57587b118b2044c0748b3880e301b45d480b701ee020c036808d0132020c5d7806d175202dc4b981771a8e226c42f814108d22e2444c8b3901e601c43974141813240bc59c889908d22e22041c0b700da020c5d480f796da00dc0aa40838106186403180830c32057400940838f0250fca04814080db02dc3c1903500da119c4968b8916fa2e8c20680f70d9a0e540b0816d1baa0d5c0db91a715d63ef41fe80830a3d05b605b8783206a03dc036892d0d9a0fec0db4161a3de0feca0440f7816e039e3c19035117101b65b680b7125a1e3c0a689e908e6039c0748b3901ee01b452c40e7829a27a403f8211016e1e0c81a8b9116fa0e8c02980e7022617b43d787bb10920fcc1dd91ef169e466c2d3833d28862eba07bc14d13d201fc05b8b7d125a1e0c81a8b9104360ee46ec900107762d3ca3f884f0f820d048cd4083810601f45b6846d13d102de05b8bb100f205840b680f706a62ebc4258ba3237a1aca07bc16d169e03dc0a08bae81ef058405b8bb100f20fc44258b9101ee2e8a0a0c357028105b670c8161975205845c88079016e2ec40a38d85006e2ebc5b686cd0f0251b40b5815d0df2395c30c83cb002505ae19e83490df21864575416180f202dc5d88717113e1eec43d81ad0a7240a45a740b780f202dc052814700a639120aec35706a605060478aea816f050403c8ba9028e02dc5d181f90d52338205bc0b70922400404641418972029403c8147029a046e02989e901c2052c6e140538002014c1a8811a80a7014c5d4815d225e01e408d8b4f00020efc1be8a43175e2d74810814113d105760ae80530f1e2ea20aecbb1169e014c5d4800102ba0efc5d7837b1c122d720aeca43176201e45a78053175200041df8baf07e2212c5c8853f1745046e0298e191751014e521805300f20dfc5d88001110e2ebc1a6849280a70004107811b13d2290c0ae805306a21dd42d48b4e82bb046c4f48a430002014c3b38d851761046e521831f02ba0004022816b02c2059c0b48b4f1736046c1ab933728da1e0463b936c823705ac0f280ff035e2ebc08d857682d703fc0d7816b175e15dc44f87bb040905ae0ae86a907862ec20aec001172221540ae86dd06ae1e040299263110e27a41048a4300f211445b68619287e2e6c0b4887d020e45849a4415d972200045d78ce102ba0d445218b4f029e21ca0aecbaf00d6290a0aac37f1761052e01f8b7c828748dc5bf413d972204de5ca81358c9e2dd2096c94b0df1011e10680c9008d049e093837f0a2a1e3c577852f15d1049e093942515d1049e2988078823b1dc43929054823722743e3920c821b18fc05740f584be078a078cb4316f220445ab40ed8b42176c5cf40e780fe1d2c8cc83f6819f0d440464059853a1a6201ec27300b100ce2118032805f00f4017401d803a0bea066c5c310d1032e032890e818b149422940c3807e27aa05bc6cd09d102d61a9808e8137210c23a406d88ae11bc5d08f5b0afe15f410140478c9e215a014c22d004100460228011005226ac022801100520004020804d00da0aa404d83e707f6011a027cd97069a03b2023c00104be0134020804f008e049c655809c813701040368e1901360e340238c9300da38640088041009a0004154829f01361df412585ed193a1f1400380ec81370114008802900020104026806d053e092c15485ed1c32013c87a8d9701da0d3401540298f0232042c6836d02690046020804d000201b4154829f0bbe0114005825d0022498c0fb860b05b1004604d877d0cba011c020804d00da002c000829f0552177c12e800501361df40148011001a0e0464286b28053) (q (ReplayFast.packedGroup 6 0x11a40f0844100e2388482c80b90c7a3f84071407181fe018406d80bd00da0fe403880ed89aa3ec46dc8f9d02123b32074c0ff00c2036c05e806d07f23f2426180c109aa385c06cc1e1087210d47368dad0ed23e5206aca37028e01e2066c0db00c213540a940c19b6a39e47d68faf1f321da479c40bf95920744220815f1c4235340848e0e817b01942e780db00c2054a05dc5fb0bfe2bb205ac01702e20f82053c64f1e7902261ab8351193501de1598eac809f0c441858e54807705040004003880e007c00180318c32004a001c01f0086000c200840707f60f9c00f85bf0bda033413d90c301ee013c3588cf90d661a4c255803b00ee35cc65b8eb91d9a3ac47508ec70062016c2db92e9045604bc1d5810b020a1f544178839014e21ac3ce848b261a34bc26784d1032e298407c8011098e0bfc7648a5109d619dc33e80d480ef3a4c06e404f9c321df43b38131071e00ec027835f068500ee0d48e9c8007100420383fb07ce007c2df80b506860c6403b80f70a4600ec05d8f291db23c8c0018e4480ef007c009403b8b7e007c1f383fb080e10041a18077063202d405d80bd0076000c6bf8efb1b0e05f42db8089087e1c4c6ee403b9f3a36ac2db8d8702fa022421f87131c1d000e01d82d30fd61e6c41b8d2f1b7216dc473945b0756353421884ab000607b409d8dac817b16fc00f834301760f9c1fd8407080201dc18c8e391abe39a40188115020e1c4c6e54077863202d47c68da51efe3bac16987eb0fca1e6c3ed8d2f00ee398475880bb866633e41bf908a816b09a413740a386163942039c0fd183d01766b88f3d1d3a13cc6c68ed90c9a3aec43f8482803f1bd42df801f021a186a00fc0730e7e1e3c02e801f08e90176039873f00ba007c07086f508ce036c18a829323be0d441138091045a05fa039c05d0dea16fc09886b107021a4c348868f07160b2c02280730ce61c54233855909dd01ce00f84750b7e1bd4358869100ba0e2c34782cb008a1acc057801f01c2089c3c7831501b614fc14981c90251007e02e86f50b7e0a7418a829307f611a400f86b10d660e2c32389cf0e460e241a8902f273a263c8bb82bc803f4e6437a85bf0262017439b801f0d4a191c0528072803f11a418a86110b7e0c54149849f0dea4a9439f80db053a0174113838902fe0d441be8159014616b4075801f21a602ea051c73f0e6e1cb406d829d27321bd42df813100ba089c0518c89270e048c47080ef01da1e5c24880bc8147263c8bb87fb022e132c05a8c87027e028c32140b582f2124426d80c10596028e02283b280e70114499405d8dea017403980a3052618441bf86b3098607641c58cef044e01140e48376814701cc37a90270dea15448734073862a1bd41bf838b19de01141bd85bf0d624f443598227067a0d4403981450992074c11680f080e71bd41bf85bf0d621a4c35980d90995017637a85bf0c360dfc0574039807238b200ec941013d00564f080a3147600540a58035017e007402e8ac102d23c7444f87bb022229dc78e889b0ffe227c40c877714760d5c05a8a9b068250bc714926700e603a4552405d8146005451d814b13c202fc00e80a5028e0172074c24311b902d627883391662090c33382e30ba9017601a87771476017419e83570822055458c405d80ba28ec78e889f113a22843dd87c70f6202d44a38b1902d2060457e8001055902d60f381eb030204040da405d9476017459884f1038e3c7444f889d0f761f1c0c08e45020e250c0da818f016a0df45ca405d84be395c3bb8a3b0dba0e1c33382e301d20de440088cd0baa41bc02e86810446071c31585b10ba6043c8778755031a063c15a86071fa21fe2087c34117b9017617186670baa090c1ce805d0c2a502200ec0a5147600d45628147021e395c76f834116362f7c2788b310bb2199c0ff80a5158a28ec0a3810f1cae3b7c58d834117be13c459880e9070e1b3c6238169100204940c7819117d6312c00e92eb24f20df42ae40bf802a02944f080a31476052c01a80bf158a051c0878e571dbe0d0458d8bdf02ba0abc2788bff04862cc42ec807f2815043e0a3835702aa2c6a05fc9e1006a1ddc0518a3b002a02fc1be80790c96463c5ca906d121a00dc45081e716ca1ec44a3815d15c502fe03c8b59006a1ddc0c78160816b2f240a3834102ce244472b835715ed005610c816b017e02d401a810f06f60dfc09a85af147601f400a80350eee3b7c9b78c49026e17b40438c371f2e023a09bd409011d04d6836889d11862e545ac901d16e902d6051888716361e0405a90d6817f02fc087c21924c62b8a05fca3b04be005405f40a3821e2e540b68035026a043c5ba865d026e028c233892d17061c745c640a3844228ec5b2807f24c6028c6dc416d826a08840b5c887209a023c4e6413580f228ec0a38e1906ae0294087803502d628344e68015026905ae1ab80a5021e28ec01a8155163a000409ac227026a392a0aac01502d5043e51d912f1c320cf41ab8353000208944f0815520822b8c5a3810f02ce0a1a0b5c07d0f0905866d88b7482bb18641ab93ea82ab18dc51d414186ae05020a7c08f06b1052e28386db1a5505263118d8e81d703ac827822c828300040138351012104b679b82a882371e04096411382262c0c6cd411387d60fbc7a940f782e618644d540eb81ee) (ReplayFast.packedGroup 6 0x3f0c006873f002a1aa40078051009a012439e80750d9a1bb49758397013a28da03ac04d00a21cfc00a809f008a06ca006c00d17c201646b6400d80ea32b400640758d5201d4031400d8e7e005435086a91bbe0034000922f0b7642a40d9400d86fe1aa40528227001a00b401a40a18d52207a00ac6a90029026e1fd8284813325d407c4057841a015a039c67300e501de0fe845a80df16fc0374071908e0ab2036c0c316fd012e339894c807b1e2c01e40398f0640d43c7853f08ce00e407880a101da212c0754039807202f406080771096044201cc06d0072012c51b406d81c602fc89d8070809700e403c884b00d900e638e80d8805f05bc0178038803b007407081d900020d5c1a8878f004e024200ec0e1003a012c0e981d926d204bc7b189328097089c07081d9003a074c0d9837f027a3cf200ec0db25620074201928a803b03840ec878f003a03840e6804b022e3eac06f82a325160fe407081cd022e026c09a8de2803b03841bf8227013203840e281cd050a22b4142804b01be045408b80b3065603d2001c0030325006600c801c8077000c01d414180062fda08dc0190235005600180148107000c041409b8006026a09fc00308ed0246001809080eb006403a40c38006030a037c01900dd02c600180b0827700640f9413780061c1a09ac003279504be0018c68825b000c0c241298006272a092c0030781048e001853a822f000c4be40df8006037a08ac0032721044e00c897a81c3000c0704111800626da087c0031391043600189ec8217000c4f34109800626b2083c00313d5041600189bc8203000c4ea40ff800627ba07ec00313f103e600189f481e3000c50540ef800627c2076c003141103ae00189b081d3000c4ed40e38006281206cc00313c9035e00189f281a3000c4f140cd8006274a060c003138902fe00189c6817b000c50a40b9800627da050c003137d025e00184728127000c23a408d8006277203bc003142101c60018a1280db000c50040658da60c3c032401980060062027c915009e01da032c1131e9a3d241f68d9480c3351c45087b101190176001847880b7172c098400b8516002a02bc0c9234500f62048008804b166c12886b8801b221c8c74009801201943b392011c3200d451a8b7116de008c5b540098002002451a8025001a0df41bd8b6f168201e44068b70801b00940048a35001a2d5401e816313b62dbc8108b40807b0dfc2f7400d801a2daa012c00d077e2daa004c00d09e20d4470c80088047351c44e88c3113e235c1a689190cf60f32006c00d0ae21f1451a8b6f004e13c46e7400d910e1f1401a8a3500f213c43bb86e11681002660389fd05c62ed2002c3271859000e00480530006089c00280610f0d00260308d8d000b00940018061000a4da40a94005804a00f40018227001a0184032936907ce1024002873100da2bac0008d7506fe0172002c38b00c200340018065081211a410e87fb022e249c0508009131e0f9402d837d000a0ac426c8491074d001600282c50046003402b90270365016e030811700ca11a400680030812002400282c500e2016c02b4009812e08740e280090125016e02d8023044e00340a6838125b203ac25d85e08127035c93088a7217901b6012807126d200f40118003044e0034030873106b200046ba85eb06323c9c7a080d11db9009610e8061024603bc6449387116e016c0118227001a01b40128429084e350496c91a90e7e4602036c21d029a01840368c9280e312ac01186b280db000c006840880b7024c87a8759043a01840368c89270e22dc01e8003044e003407f8071213e0aa415381e1146e02e478f805b09ea42f402686c08173008c3b38a3700d6050a02dcf271b223d04795805b111901c63b3821d00c201b46449387116e00f40a68070812700f456f8023029a3672036c06d00ca11a40f087fb022e00f410e814d26d207740388351185a24ca038ca3703c22bac58685eb0a522c1a036ca3703c21fec0308280807b000c142825f043a00340a68061007a08f483d806d192500f601e8003050a097c032800d00c201b68178a7a807b000c12f806120f62c22011d20100ca0874932904d0006003403084091f7a008c354803c80470184006822724ca48040328003043a41342048fbd050a008c575806d145200b2036d2010f021bb410e806100da048c6f3800d044e009201ec003050a499436e8227001a018407f80010bd600f2036c00324ca08748268061001a480403284091f7a0a145759369044e045c616802313a1000e3288003003e1d9c87340038b7e000c10e814d00c201940969079192500f67a08d911dba00f4793402d892e3912006c0bd07f201b406d806101fe3f2407680b90dba003483a90b904be01c479d8d8d1c8a3ca42d8802c801b02e436e80ff00c2036c05e806d07f203b47e48b0908c600340388f3b1b1a3914794802d805a1eca038c0ff00c2036c05e806d07f23f2426180c1097a0ebc076807101b1003606680b901fe018406d80bd00da0fe4076846906d6003475f8e170126078205ccfc90b9602f41fc806d01b6018407f80b91f6e42e49108e1703c2409c05f40b981fe018406d80bd00da0fe407683e7075e130c25e80e900e23cec6c68f290b62016c26a8d8d161237f474e407181fe018406d80bd00da0fe47e480c101da)))) (q (q (ReplayFast.packedGroup 6 0x3a4c0238ee080d300241138f3d07ce19a4021807106223a4c20a8ee10366370c026806880f7203c021400980e619a40108351019601ec041892f001200ec07d80b1000e009a03dc1250cd2008474b835100e7386402e407180860c447204061890a0dec9ca405f972e42749684047844e14dc75d804d0b11008e142802180422ba4011812715bd008e0878023008e2bac836889d118601e41bd8adb203a2b7a011c02315dd011e0118aef15be00840878001023a2ba2010c0210046288c0288aed0f1e145404f854d0a7e119c03c8047025202845898b1f00e22c5a023c0230f1e027c2a680210a7e119c03c851515d6011c0668b13163e2c5c06482710151011e3c7809f004214fc1138467008e078479e404795d62b8438e8ae68043008401180ce80430004087805100c6288c56e807f0041008e00680fb06fe04dc5118aed15be2ba403c812711c9005678e88a300e9003e596800f002a03ec59e801500a203ec35980150f0640d43c785150a7e008c1a68b2d006a04040488078804700540288b3a802b008c1be8b3d145e011c3c0801515ae0d5c59b805f0c321be4367804306822c9a02fc0371655011e59b805f00c22f12011ca2f00462cf402380fb166d011e0308023001a2cf2011c073008e2cdc10c801515ae498c011404780f22ca403980350af203e40238bb680e700d40288b3b00e6193c59640738ede2ca43c180731662089c3c790350a2a4a3c47588c9020201ec233808118fe062c3404081808e2cb203dcb2b0bf601fc7d880591b7101ce38c84ab00a21aca030cb3b00bf005456b805f145d008e59d8023002a2b5c01a806100bf0d3480f805f164d0186113925b1e79008e0298023145d005612f807316760054596403f80f6351c44f90ed11ae22c200ac015012617f412f8001007e04241a782271e7a193c04780fb06fe026404085310f6a1c9a01fc01500fa003a00ac6dd04be000403085fd015a021c030803f04be005452580f9069e453c5df8f9728e6010a00ac061013601ec2fe825f0002005204dc07b010e01843b985fd02120d3c41d8ff501fe3e5c06b408780c217f401f825f0002026c03d808701ca034c07740878212021c524409b949603e41cd8bb880c300fc12f8001017229345e18215069e018201fc6dd04be000407d809b0696029c05c8a4d042233245e080b300860d6401f91ee81671b74031862316da0f4c6c740a784be2cb411380b30002029a059c0fb149e03ec5e385fd01fa1b7412f800107362eec23380ad80c6052204dc7730eda2f1a049c0b900fa2932047c0fd00fa293a040c10500fa286a03dc21504260422039cad700db0484047401586960052010c021029100c602c803080930434523807d15dd00fe6ba809a804f28dc007c035001e009c52080511489009e013800f0c9e290407d8a46804f003c520878f009203ec3b98109004e00fc29f8079148e28fc1068660809303ec5238a3b01f6197436e8109004e00fc0708535204e3892013c00f148203ec32e8a470c9e3cf407d8a4702120b8c0008887145e13c41bd8a451b7628c2007c571001e01cc03680270002221c024406d844e01b40538a4680e704240078215145e199c1718983217501b61bf800f821200fc070806d0c9e291c03c859d0a62267c517889d0f8e216c0398a45001e102c22283a1044e1cfc04e407380f21aa48c781bc80db0424070803f044e388a007c571021200fc02e8093042a376403983bb07a201ec0078a3c80af027c3c781af00a203ec03680b3015a020403e8b7114d628dc536846705ca015c532406d8a7e1454036833d017600d4048c76d0192149c04893f1037a051c51f40bb841a06bc06a81b916f101b602880fb00d902ce29f805101f602cc5368c3118b601fc0a38b71018a119c62140b38a7e03ec5d3851506a203ec0c880b3146e2f5c03f8b7108ce1f4c60840b381f602cc0a38a468167064428a835101f60cf471380c50f92235c0598b7100fe29ac5298773102502ce07d846717b631043b988fa815b014407d8aed013e1e3c29f8515014228b45898b1f028e031403f8b1708ce2dc2050caeb0ee6083405080010121028606a8832813f01448e44091933a193c476863080af015c8478e3680eb0b8c3338801119a175434182430bda0a849c682a680a308843c1838f06ae089c00080fb00a23cf2002c201000901360ec8122805300a41bf8e19044e3cf402880e680530dfc70c8783148e00d4086800104220d5c1a88bb316a61dcc0b386bf206a1f0c5ca402181762baa008c7fb0482013405284c90042089c26084c7009a00a411382d508ae089c16a801111f2055c09987968043130426384c9009a00840a083cb11f204cc04881e1044e3254233803a8043007c11384c9098e00f411684c900410136120822703a601d404f804d098e1324014409f815a01d2048c227005101d61bf86b300ea075c939407586fe1acc00f940906ae023c1bd80f2809b01340004071828e0312036c783006a050c5d98a45020e1dbc108878f206a14fc03c806d0cc22e92028c35306ae023c2f5404d804e221c1a88090809313c400cc343008500569af8de10e9e1422007c6bd025607ac038400d801e1bac00c801f001a38640098619027d003e006800f02a60034050800f0d520dfc1ab800116120544722400f8d4e) (q (ReplayFast.packedGroup 5 0xb2002c01f000a09dc13c8016800b007c0028009046a010472c827f0271006e00e825f003608d400482a9053e03dc3fd80db000a0024012830b004600ac6c480c703c100ae06d80051bea3c547b088f3082a3d541f393191621009606d802a8047001406e401d8046006e008803d003a007c0128041044e097c0028009046a0a8c00b8b77006600bc20a88f307ce006c98c8e708083001411a801f1ce500f6008802501b608d40028d7a806700146aa402f800a0b3a012c01104be08d40048033005e17b42da8227000a009401e8731058a35a40814033802217b411a8009198e507c3c7803b004b00144974023800a240c0518042803700140048064802f001400481ba800b009400280db001208d40118005004a016c00b83390035009600280db001208d415480170545008e14d8020802f209c19286950b96025402d8d450d6e1bcc59a80170cda25fa009c009046a054a002c0130009006e0a7802080271fb400482350036004c1928d710041004e00d80090025006e1a8801b000a08d4004829f004a0aa408f86170261006e11a8009055200c403940058036007c0028033026205940114033800a006c00f8695046a002437980011d0a00cc74b869d09ee005c59a8b4918ba073a019c3250045001611382350036007c75a8695012a0024017825f054608e4413869f1a8a0c9464b87db0fc20d6c1b48fd3106e00cc09886b3131612ac4678389025e001405a80ab07ce00ec73389a91e7a4cac77f4033846a007c00482a31a8a005c192869f0d2a2cd43bf804b1692025a016c5bf218600c430f401b8012004c34a8095001208d415490f9134600c43c0915b07020db40378084800b0e24002838b012a02bc34a8e87001208d41518351104e155c59740098036100c004401b805a00440168041003600241f3866900860c2c78a80331d2612ac02381d32629011e94c8041044e517c0ad80a512c6022c16a856b00ee10aa019c01b01b900b6016801d008e000400483e70cd2089c00d802d008e007c11a80331d6a08e43ee8fd1009a3b8474984ab0522013c36e90270139013e1f386691dc208d401982271d6a08e43ee8fd107fa017a026c2351d6a19a46128b770cf62bac302829117f100b600d8009044e0f9c3348235008601a4027807b06160c447898415064610ec6e2804d1ca5006e030800907ce19a400d8e93095600b404a8be10d6500b600483e70cd2006c02c86030fba3f4474984ab00860c4404a86b30dba00b42c18e7a805b0c4402c82270059006e038801b003e014c113819e8037006c021407180120f9c3348235008e01040e591aa808f00241f386691e46) (ReplayFast.packedGroup 4 0x3607d8002800b193c0464003806a00140858109001a041c0018001021e17f41a7803e80070014084800d020e019c001400d801e00344438079000a04240a383570f02042c086803701d200c4a1f80d118be007c09640118e32469c873801a800b00140318021002200ac005c001002608fc00080b70026002c9cc82848023001408c400f80da0082002c027000a003c01d808906fe005a007c035001e00443bb80150031003e01a8005003a008c171800f004a221c03c80350eee1b840068b52804700140118025801a291a011c887002f01e40a38e450482005a00fc357003e502200ec005001a2eb2002c035044e001401d835706a23cf43278d98800b001400e8019801e006200ec035000a00443b78014802300945204005806a1dbc38c8227110e1e049318079070207dc09d802d2416228c03a8023008a0044165801d0d92044c08d85cd0009008e00b938d0046009a016ca41005a003c02a402d806a221c016402385023394011402d80f245fc5bd402b80fa009a012c06b1755008e12082a8803f00c402e400f89e2003a002c005281d007615c800e8037001474f4017800a3a72009c0051acd004616c800e80131e3c02888be800b006c0108011000a006c0048235002e098a008c013000b00740088004803b006c01040178bbe))) (q (ReplayFast.packedGroup 2 0x260018019002e07840138015001201e200ac003002600543c7851500ae1f2a00cc0030026003400a8029148e01e43c78057170214543e540178026089c01a800f00063cf41a8876f0c9e1e3c5bf8b43004e059c35f8e0904221f0c5ab8b7506f614fc03c884b16f1005619e80139c32000a007c0510005) (q (ReplayFast.packedGroup 1 0x3c000810d0212001400380e900721aca002c00d044e00d4000810d000a3cf2000c00d006a003c00980090002018c010800b00fa012452285fd0021) (ReplayFast.packedGroup 0 0x3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34575 : (runProg 6 (evenMask 217) (s34575,get4 s34575 0) p34575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4871 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1856 104),Z5774,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2667,Z6980,Z2667,Z2667⟩⟩,⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z987,(R (R Z5076 u22 22) u86 86),Z987,Z987⟩,⟨Z2095,Z6024,Z2095,Z2095⟩,⟨(R Z2883 u40 40),Z7168,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z354,(R (R Z3911 u22 22) u86 86),Z354,Z354⟩,⟨(R Z1282 u90 90),(R Z5274 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,Z6547,Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4336 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R Z2503 u108 108),Z6776,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7738,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4918 u76 76) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1911,(R Z5807 u102 102),Z1911,Z1911⟩,⟨Z2697,(R (R Z7028 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R Z191 u76 76),Z3761,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1018 u88 88),(R Z5148 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2130,Z6136,Z2130,Z2130⟩,⟨(R u122 Z2992 122),(R (R Z7222 u44 44) u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4125 u22 22) u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1364,(R Z5307 u120 120),Z1364,Z1364⟩,⟨Z2355,(R (R Z6612 u44 44) u108 108),Z2355,Z2355⟩,⟨(R (R Z3200 u30 30) u58 58),(R Z7523 u88 88),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4668,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z5408 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,(R (R Z7808 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1944,(R Z5836 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R Z7085 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z5172,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u122 Z2172 122),Z6271,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3030 63),Z7268,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4254 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),(R (R Z5342 u22 22) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2377,(R (R Z6684 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u94 Z3223 94),(R Z7564 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z702,Z4761,Z702,Z702⟩,⟨Z1772,(R Z5496 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2570 113),Z6884,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R (R Z5028 u76 76) u102 102),Z971,Z971⟩,⟨(R u104 Z2013 104),Z5959,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7132 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3868,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,(R (R Z5200 u22 22) u86 86),Z1189,Z1189⟩,⟨(R Z2237 u108 108),(R Z6380 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3093 u58 58),(R (R Z7327 u44 44) u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z512,(R (R Z4287 u22 22) u86 86),Z512,Z512⟩,⟨(R Z1468 u30 30),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6745,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4792 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1814,(R Z5650 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6930,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4878,Z758,Z758⟩,⟨(R Z1868 u108 108),(R Z5789 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2672,Z6997,Z2672,Z2672⟩⟩,⟨⟨Z165,Z3722,Z165,Z165⟩,⟨Z995,(R (R Z5081 u22 22) u86 86),Z995,Z995⟩,⟨Z2105,Z6080,Z2105,Z2105⟩,⟨(R u49 Z2927 49),Z7180,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z367,Z4018,Z367,Z367⟩,⟨Z1287,(R Z5278 u102 102),Z1287,Z1287⟩,⟨Z2341,Z6555,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z7459,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4442,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2514 49),(R Z6793 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R (R Z7759 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4928 u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5812 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),Z7037,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1022 u88 88),Z5152,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨(R u122 Z3003 122),(R (R Z7233 u44 44) u108 108),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5315 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2359,(R (R Z6655 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u122 Z3208 122),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4733 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z6846,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z7815,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z4958 u76 76),Z941,Z941⟩,⟨(R Z1950 u40 40),Z5842,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2756,(R Z7092 u88 88),Z2756,Z2756⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨Z1135,Z5177,Z1135,Z1135⟩,⟨(R u122 Z2182 122),(R Z6296 u88 88),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3045 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R Z4266 u22 22) u86 86),Z472,Z472⟩,⟨(R u26 Z1408 26),(R (R Z5346 u22 22) u86 86),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2384,Z6718,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z7588,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R (R Z4768 u22 22) u86 86),Z708,Z708⟩,⟨Z1787,Z5591,Z1787,Z1787⟩,⟨(R u113 Z2574 113),Z6893,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z975,(R (R Z5054 u76 76) u120 120),Z975,Z975⟩,⟨(R u104 Z2063 104),(R Z5976 u88 88),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2826 63),(R (R Z7140 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5204 u22 22) u86 86),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2300,(R Z6388 u88 88),Z2300,Z2300⟩,⟨(R (R Z3097 u44 44) u58 58),Z7354,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4297 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R (R Z5377 u22 22) u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6751,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7644,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1821,(R Z5678 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R Z6949 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R Z4895 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1875,(R Z5795 u102 102),Z1875,Z1875⟩,⟨Z2683,Z7006,Z2683,Z2683⟩⟩,⟨⟨Z177,Z3739,Z177,Z177⟩,⟨Z1004,(R (R (R Z5085 u22 22) u86 86) u120 120),Z1004,Z1004⟩,⟨Z2110,Z6093,Z2110,Z2110⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7192,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z377 u40 40),Z4044,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1302 26),(R Z5283 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,Z6564,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4508,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6804 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R Z5816 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2727 113),Z7050,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),(R Z5159 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2145,Z6203,Z2145,Z2145⟩,⟨(R u122 (R Z3013 u90 90) 122),(R (R Z7252 u44 44) u108 108),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5320 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2363,Z6663,Z2363,Z2363⟩,⟨(R u94 Z3213 94),(R Z7542 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z680,(R Z4743 u76 76),Z680,Z680⟩,⟨(R Z1759 u102 102),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2542 49),Z6861,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7846 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z952,(R (R Z4988 u76 76) u120 120),Z952,Z952⟩,⟨(R Z1998 u40 40),(R Z5857 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2774,(R (R Z7102 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R Z271 u22 22),Z3854,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1171,(R Z5187 u120 120),Z1171,Z1171⟩,⟨Z2204,(R (R Z6331 u44 44) u108 108),Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z7288,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4275 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 Z1425 96),(R (R Z5350 u22 22) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2393,Z6729,Z2393,Z2393⟩,⟨(R u63 Z3242 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4781 u120 120),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1796,(R Z5621 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R Z6903 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨Z979,Z5058,Z979,Z979⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5999,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2850 127),Z7149,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨Z2305,Z6444,Z2305,Z2305⟩,⟨(R u122 Z3108 122),Z7371,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),(R (R Z5381 u22 22) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2454,Z6756,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4805,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5756 u102 102),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2655,(R Z6957 u88 88),Z2655,Z2655⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1893,(R Z5801 u102 102),Z1893,Z1893⟩,⟨Z2693,Z7012,Z2693,Z2693⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1011,(R Z5118 u102 102),Z1011,Z1011⟩,⟨Z2116,(R Z6115 u88 88),Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z7202 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,Z5292,Z1341,Z1341⟩,⟨Z2350,Z6596,Z2350,Z2350⟩,⟨Z3177,(R Z7502 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4608 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5404 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7787 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1934,Z5823,Z1934,Z1934⟩,⟨(R u113 Z2738 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,(R Z5163 u102 102),Z1064,Z1064⟩,⟨Z2167,(R (R Z6215 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u122 (R Z3017 u90 90) 122),(R (R Z7260 u44 44) u108 108),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4180 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1392 u95 95),(R (R (R Z5324 u22 22) u86 86) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2367,(R (R Z6676 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u94 Z3218 94),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4751,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1763 u102 102),Z5484,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z966,(R (R Z5022 u76 76) u102 102),Z966,Z966⟩,⟨(R u104 Z2006 104),Z5865,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7115,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5195 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2230,(R Z6364 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4282 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5356 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2398 u102 102),Z6736,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z7610,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4787 u22 22) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1808,Z5628,Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6915,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,⟨Z983,Z5068,Z983,Z983⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6015,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z2866,(R (R Z7163 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1247,(R Z5268 u102 102),Z1247,Z1247⟩,⟨Z2319,Z6488,Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R Z7389 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4306 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1499 u95 95),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2478 u40 40),(R Z6765 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4812,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1845 104),(R Z5760 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2661,Z6969,Z2661,Z2661⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4872 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1857 104),Z5775,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2668,Z6992,Z2668,Z2668⟩⟩,⟨⟨Z161,Z3718,Z161,Z161⟩,⟨Z988,(R (R Z5078 u22 22) u86 86),Z988,Z988⟩,⟨Z2096,Z6035,Z2096,Z2096⟩,⟨(R Z2884 u40 40),Z7170,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z356,(R (R Z3986 u22 22) u86 86),Z356,Z356⟩,⟨(R Z1283 u90 90),Z5275,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z6548,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4356,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5390 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6777,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7743 u44 44) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R (R Z4921 u22 22) u76 76) u86 86),Z811,Z811⟩,⟨Z1912,(R (R Z5808 u102 102) u120 120),Z1912,Z1912⟩,⟨(R Z2698 u120 120),(R (R Z7029 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z192 u76 76),Z3762,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1019 u88 88),Z5149,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2131,Z6139,Z2131,Z2131⟩,⟨(R u122 Z2994 122),Z7225,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4126 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,Z5308,Z1366,Z1366⟩,⟨Z2356,Z6615,Z2356,Z2356⟩,⟨(R Z3201 u30 30),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4682 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1723,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2535 113),Z6840,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R (R Z7809 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5837,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,(R Z7087 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,Z5173,Z1075,Z1075⟩,⟨(R u122 Z2179 122),(R (R Z6275 u44 44) u108 108),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3031 63),Z7269,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z455,(R (R Z4256 u22 22) u86 86),Z455,Z455⟩,⟨(R u26 Z1398 26),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2378,Z6695,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4764,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1782,(R Z5503 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2571 113),(R Z6887 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,(R Z5032 u76 76),Z972,Z972⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨Z2806,Z7133,Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3873,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1192,(R (R Z5201 u22 22) u86 86),Z1192,Z1192⟩,⟨(R Z2238 u108 108),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3094 u44 44) u58 58),Z7329,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4292 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1469 u30 30),(R (R Z5374 u22 22) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6748,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7627,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4793 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1815,(R Z5673 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6943,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4881,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5790 u102 102),Z1871,Z1871⟩,⟨Z2673,Z6998,Z2673,Z2673⟩⟩,⟨⟨Z167,Z3724,Z167,Z167⟩,⟨Z998,(R (R Z5082 u22 22) u86 86),Z998,Z998⟩,⟨Z2107,(R (R Z6081 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u49 Z2929 49),(R (R Z7183 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z370,Z4020,Z370,Z370⟩,⟨(R u26 Z1290 26),(R Z5280 u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2342,Z6556,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z7462,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5395 u22 22) u86 86),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2522 49),(R Z6794 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3321,(R (R Z7760 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4934 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5813 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7039 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,Z5153,Z1023,Z1023⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R u122 Z3005 122),Z7235,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5317 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2360,(R (R Z6656 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u122 Z3209 122),(R Z7537 u88 88),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4734 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,(R (R Z5413 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u113 Z2539 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R (R Z7834 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R Z4962 u76 76),Z948,Z948⟩,⟨Z1977,Z5843,Z1977,Z1977⟩,⟨Z2764,(R Z7093 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1153,Z5178,Z1153,Z1153⟩,⟨(R Z2184 u108 108),Z6311,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7284 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4268 u22 22) u86 86),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1409 26),(R (R Z5347 u22 22) u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2386,Z6721,Z2386,Z2386⟩,⟨(R u63 Z3238 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4775 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1788,(R Z5618 u102 102),Z1788,Z1788⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6896 u44 44) u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z976,(R (R Z5055 u76 76) u120 120),Z976,Z976⟩,⟨(R u104 Z2065 104),Z5991,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2846 127),Z7142,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3877,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),(R (R (R Z5205 u22 22) u86 86) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2301,Z6412,Z2301,Z2301⟩,⟨(R u122 Z3099 122),(R (R Z7357 u44 44) u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4298 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1479 94),(R (R Z5378 u22 22) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6752,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z7647 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4797 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,Z5689,Z1822,Z1822⟩,⟨Z2645,(R Z6951 u88 88),Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4896,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R Z5797 u102 102),Z1885,Z1885⟩,⟨Z2687,Z7007,Z2687,Z2687⟩⟩,⟨⟨Z179,Z3741,Z179,Z179⟩,⟨Z1005,(R (R Z5086 u22 22) u86 86),Z1005,Z1005⟩,⟨Z2112,Z6095,Z2112,Z2112⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7193,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4052 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z5284 u102 102),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2347,(R (R Z6583 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7486,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4574,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5401 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6806,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z7770,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R u113 Z2731 113),Z7051,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z5160 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,Z6211,Z2154,Z2154⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7253,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1388 u95 95),(R (R Z5321 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,Z6667,Z2364,Z2364⟩,⟨(R u122 Z3214 122),(R Z7544 u88 88),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z689,(R Z4744 u76 76),Z689,Z689⟩,⟨(R Z1760 u102 102),(R (R Z5417 u22 22) u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3397⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z960,(R Z4990 u76 76),Z960,Z960⟩,⟨(R Z2001 u40 40),Z5859,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2776 u22 22),Z7103,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3858,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1174,Z5188,Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R (R Z6332 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z7290,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z492,(R (R Z4276 u22 22) u86 86),Z492,Z492⟩,⟨(R u96 Z1427 96),(R (R Z5351 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2395 u102 102),Z6731,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3244 63),Z7602,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4783,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1798,(R (R Z5622 u102 102) u120 120),Z1798,Z1798⟩,⟨(R u49 Z2598 49),Z6907,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨Z980,Z5063,Z980,Z980⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6007,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u127 Z2852 127),Z7150,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1236 26),Z5237,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2313,Z6455,Z2313,Z2313⟩,⟨(R u122 Z3110 122),Z7373,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6759 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z7665,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4807,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5757 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2656,Z6961,Z2656,Z2656⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4906 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R Z5802 u102 102),Z1894,Z1894⟩,⟨(R Z2694 u120 120),Z7013,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3758,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1012,Z5120,Z1012,Z1012⟩,⟨Z2121,(R Z6116 u88 88),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z7203 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,(R Z4104 u76 76),Z390,Z390⟩,⟨Z1356,Z5294,Z1356,Z1356⟩,⟨Z2351,Z6607,Z2351,Z2351⟩,⟨Z3185,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3185,Z3185⟩⟩,⟨⟨Z643,Z4622,Z643,Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6815,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R Z7788 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4945 u22 22) u76 76) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1941,Z5824,Z1941,Z1941⟩,⟨(R u113 Z2739 113),Z7065,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),(R Z5164 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u122 Z2168 122),(R (R Z6216 u44 44) u108 108),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1393 u95 95),(R (R Z5325 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2368,(R (R Z6679 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u122 Z3220 122),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4752 u22 22) u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6878,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,(R (R Z5023 u76 76) u102 102),Z967,Z967⟩,⟨(R u104 Z2007 104),Z5868,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7116,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),Z3862,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5196 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2231,(R Z6368 u88 88),Z2231,Z2231⟩,⟨Z3068,(R Z7317 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4284 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5359 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z6738,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z4789 u22 22) u86 86),Z719,Z719⟩,⟨Z1809,Z5631,Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z6922,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3488⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨Z984,(R Z5070 u120 120),Z984,Z984⟩,⟨Z2083,Z6019,Z2083,Z2083⟩,⟨Z2872,(R (R Z7164 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,Z5269,Z1273,Z1273⟩,⟨Z2326,Z6535,Z2326,Z2326⟩,⟨Z3124,(R (R Z7390 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z576,(R (R Z4308 u22 22) u86 86),Z576,Z576⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6766,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4859 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1850 104),Z5762,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2664,Z6972,Z2664,Z2664⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4874 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1860,Z5779,Z1860,Z1860⟩,⟨Z2670,Z6993,Z2670,Z2670⟩⟩,⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z989,(R (R (R Z5079 u22 22) u86 86) u102 102),Z989,Z989⟩,⟨Z2099,Z6052,Z2099,Z2099⟩,⟨Z2912,(R Z7174 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z359,(R (R Z3988 u22 22) u86 86),Z359,Z359⟩,⟨(R Z1285 u90 90),Z5276,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R (R Z6551 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4364,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5391 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5810 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u120 120),Z7032,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z193 u76 76),Z3763,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1020,Z5150,Z1020,Z1020⟩,⟨Z2133,(R (R Z6151 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u122 Z2997 122),Z7228,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z406,(R (R Z4127 u22 22) u86 86),Z406,Z406⟩,⟨Z1369,(R Z5310 u120 120),Z1369,Z1369⟩,⟨Z2357,Z6616,Z2357,Z2357⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z7527 u88 88),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4704,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1733,(R (R Z5410 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3376,(R (R Z7810 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R (R Z4950 u22 22) u76 76) u86 86),Z922,Z922⟩,⟨(R Z1946 u40 40),Z5838,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2753,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z1129,Z5174,Z1129,Z1129⟩,⟨Z2180,(R (R Z6276 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u63 Z3036 63),Z7270,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z459,(R (R Z4262 u22 22) u86 86),Z459,Z459⟩,⟨Z1402,(R (R Z5344 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2380,Z6696,Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7575,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4765 u120 120),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6888,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z973,(R Z5035 u76 76),Z973,Z973⟩,⟨Z2029,Z5963,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3874,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1201,(R (R Z5202 u22 22) u86 86),Z1201,Z1201⟩,⟨(R Z2240 u108 108),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z7338 u44 44) u108 108),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4294 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u30 30),(R (R Z5375 u22 22) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6749,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4794 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5676 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6944,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4888,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R Z5791 u102 102),Z1873,Z1873⟩,⟨Z2681,Z6999,Z2681,Z2681⟩⟩,⟨⟨Z173,Z3733,Z173,Z173⟩,⟨Z999,(R (R Z5083 u22 22) u86 86),Z999,Z999⟩,⟨Z2108,(R (R Z6083 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z7185,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4022,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1291 26),(R Z5281 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2343,Z6559,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4482,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R (R Z5398 u22 22) u86 86),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2524 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z7761 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R (R Z5814 u102 102) u120 120),Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z7043,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1038,(R Z5157 u102 102),Z1038,Z1038⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨(R u122 Z3008 122),Z7236,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1376,Z1376⟩,⟨Z2361,Z6659,Z2361,Z2361⟩,⟨(R u122 (R u94 Z3210 94) 122),(R Z7540 u88 88),(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨Z669,(R (R (R Z4735 u22 22) u76 76) u86 86),Z669,Z669⟩,⟨Z1737,(R (R Z5414 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2540 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R (R Z7843 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z949,(R (R Z4963 u76 76) u120 120),Z949,Z949⟩,⟨Z1989,(R Z5847 u120 120),Z1989,Z1989⟩,⟨Z2765,Z7097,Z2765,Z2765⟩⟩,⟨⟨Z269,Z3831,Z269,Z269⟩,⟨Z1154,Z5179,Z1154,Z1154⟩,⟨Z2189,Z6327,Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z474,(R (R Z4273 u22 22) u86 86),Z474,Z474⟩,⟨(R u26 Z1410 26),(R (R Z5348 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2387,(R (R Z6726 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3239 63),Z7594,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4777,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1789,(R Z5619 u102 102),Z1789,Z1789⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6898,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z977,(R Z5056 u76 76),Z977,Z977⟩,⟨(R u104 Z2074 104),Z5992,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2847 127),(R (R Z7147 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5206 u22 22) u86 86),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2303,(R (R Z6431 u44 44) u108 108),Z2303,Z2303⟩,⟨(R u122 Z3101 122),Z7359,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4299 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R (R Z5379 u22 22) u86 86) u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6754,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7650,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4798 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,(R Z5753 u102 102),Z1828,Z1828⟩,⟨Z2647,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2647,Z2647⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4901 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R Z5798 u102 102),Z1886,Z1886⟩,⟨Z2688,Z7010,Z2688,Z2688⟩⟩,⟨⟨Z180,Z3742,Z180,Z180⟩,⟨Z1006,(R (R Z5087 u22 22) u86 86),Z1006,Z1006⟩,⟨Z2113,Z6096,Z2113,Z2113⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7197 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),Z5288,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨Z2348,(R (R Z6584 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4601 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5402 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R (R Z7771 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R (R Z4942 u22 22) u76 76) u86 86),Z864,Z864⟩,⟨Z1932,Z5819,Z1932,Z1932⟩,⟨(R u113 Z2732 113),(R Z7054 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R Z5161 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6212,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 (R Z3015 u90 90) 122),Z7254,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1389 u95 95),(R (R Z5322 u22 22) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2365,Z6668,Z2365,Z2365⟩,⟨(R u122 Z3215 122),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4747 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1761 u102 102),Z5469,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2545 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z964,(R (R Z4993 u76 76) u102 102),Z964,Z964⟩,⟨(R Z2002 u40 40),(R Z5863 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2778 u22 22),Z7105,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3859,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5189,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),Z6335,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z7299,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z503,(R (R (R Z4278 u22 22) u86 86) u102 102),Z503,Z503⟩,⟨Z1429,(R (R Z5353 u22 22) u86 86),Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6732,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R (R Z7607 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,(R (R Z4784 u22 22) u86 86),Z715,Z715⟩,⟨Z1799,(R Z5623 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2609 49),Z6909,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3463⟩⟩,⟨⟨⟨Z146,Z3706,Z146,Z146⟩,⟨Z981,(R Z5064 u102 102),Z981,Z981⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z6011 u44 44) u108 108),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R Z2855 u120 120),(R (R Z7158 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1239 26),Z5241,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2315,(R (R Z6475 u44 44) u108 108),Z2315,Z2315⟩,⟨(R u122 Z3112 122),Z7374,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨(R (R Z2476 u40 40) u44 44),Z6761,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4809,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5758 u102 102) u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2657,(R (R Z6966 u44 44) u108 108),Z2657,Z2657⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4912 u76 76) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1896,(R Z5803 u102 102),Z1896,Z1896⟩,⟨(R Z2695 u120 120),Z7014,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z189 u76 76),Z3759,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1016,Z5123,Z1016,Z1016⟩,⟨Z2122,Z6123,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4120 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1362,Z5297,Z1362,Z1362⟩,⟨Z2352,Z6608,Z2352,Z2352⟩,⟨(R Z3198 u58 58),(R Z7509 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4626,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5406 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z6816,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7789 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1942,Z5828,Z1942,Z1942⟩,⟨(R u113 Z2743 113),Z7079,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),Z5166,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u122 Z2170 122),Z6228,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3024 63),Z7263,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4190 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5326 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2370,(R (R Z6680 u44 44) u108 108),Z2370,Z2370⟩,⟨(R u122 (R u94 Z3221 94) 122),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u122 (R u94 Z3221 94) 122),(R u122 (R u94 Z3221 94) 122)⟩⟩,⟨⟨(R Z696 u30 30),Z4753,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1770,Z5490,Z1770,Z1770⟩,⟨(R u113 Z2568 113),Z6879,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,(R (R Z5024 u76 76) u102 102),Z969,Z969⟩,⟨(R u104 Z2009 104),(R (R Z5934 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7128,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3863,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1181 u95 95),(R (R Z5198 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2235,(R Z6371 u88 88),Z2235,Z2235⟩,⟨Z3071,(R Z7318 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4285 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1464,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1464,Z1464⟩,⟨(R Z2400 u102 102),Z6739,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,Z5632,Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3713,Z158,Z158⟩,⟨Z985,(R (R Z5073 u22 22) u86 86),Z985,Z985⟩,⟨Z2084,Z6021,Z2084,Z2084⟩,⟨Z2874,(R (R Z7165 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5272,Z1274,Z1274⟩,⟨Z2327,Z6539,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z7395,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R (R Z4310 u22 22) u86 86),Z579,Z579⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u104 Z2494 104),Z6771,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7685,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4864,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1851 104),Z5764,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2665,Z6974,Z2665,Z2665⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4877,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z1863 104),(R Z5783 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2671,(R (R Z6996 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z990,(R (R Z5080 u22 22) u86 86),Z990,Z990⟩,⟨Z2104,Z6069,Z2104,Z2104⟩,⟨(R u49 Z2926 49),Z7175,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z365,(R Z4016 u102 102),Z365,Z365⟩,⟨(R Z1286 u90 90),(R Z5277 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R (R Z6552 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3152 127),Z7451,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4438,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5393 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6791,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4927 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5811 u102 102) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R Z1021 u88 88),Z5151,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,(R (R Z6152 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u122 Z3002 122),Z7229,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4128 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5314 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2358,Z6623,Z2358,Z2358⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z7529 u88 88),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4732,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1734,(R (R Z5411 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2537 113),Z6845,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z7813,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z4951 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨(R Z1948 u40 40),Z5839,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2755,(R Z7091 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z251,Z3828,Z251,Z251⟩,⟨Z1130,(R Z5175 u120 120),Z1130,Z1130⟩,⟨(R u122 Z2181 122),Z6288,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3037 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4264 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1404,(R (R Z5345 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2381,Z6714,Z2381,Z2381⟩,⟨(R u63 Z3235 63),Z7576,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4766,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1786,(R Z5507 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2573 113),Z6891,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z974,(R Z5047 u76 76),Z974,Z974⟩,⟨(R u104 Z2061 104),(R Z5975 u88 88),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2815 63),Z7135,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5203 u22 22) u86 86),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2241,(R Z6387 u88 88),Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z7353,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4296 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R Z5376 u22 22) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6750 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7630,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4795 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R Z5677 u102 102) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6947 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1874,(R Z5792 u102 102),Z1874,Z1874⟩,⟨Z2682,(R (R Z7004 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z174,Z3735,Z174,Z174⟩,⟨Z1000,(R (R Z5084 u22 22) u86 86),Z1000,Z1000⟩,⟨Z2109,(R (R Z6084 u44 44) u108 108),Z2109,Z2109⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7189,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z376 u40 40),Z4028,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1296 26),(R (R Z5282 u102 102) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,Z6563,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7465,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4490,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5399 u22 22) u86 86),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),(R Z6803 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7764,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,(R (R Z5815 u102 102) u120 120),Z1929,Z1929⟩,⟨(R u49 Z2719 49),(R (R Z7048 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1044 u22 22),(R Z5158 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2143,Z6195,Z2143,Z2143⟩,⟨(R u122 Z3012 122),Z7249,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4162,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5319 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2362,Z6660,Z2362,Z2362⟩,⟨(R u94 Z3212 94),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z671,(R (R Z4742 u76 76) u102 102),Z671,Z671⟩,⟨Z1753,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1753,Z1753⟩,⟨Z2541,Z6860,Z2541,Z2541⟩,⟨Z3394,(R (R Z7844 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z951,(R Z4965 u76 76),Z951,Z951⟩,⟨Z1990,Z5853,Z1990,Z1990⟩,⟨Z2767,Z7099,Z2767,Z2767⟩⟩,⟨⟨(R Z270 u22 22),Z3832,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1168,Z5183,Z1168,Z1168⟩,⟨Z2203,Z6328,Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z7287,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4274 u22 22) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1414,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1414,Z1414⟩,⟨Z2390,Z6728,Z2390,Z2390⟩,⟨(R u63 Z3241 63),Z7595,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4780,Z712,Z712⟩,⟨Z1791,(R Z5620 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2577 113),Z6899,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z978,(R (R Z5057 u22 22) u86 86),Z978,Z978⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z5995,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u127 Z2849 127),Z7148,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5207 u22 22) u86 86),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2304,(R (R Z6432 u44 44) u108 108),Z2304,Z2304⟩,⟨Z3106,(R (R Z7365 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4300 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),(R (R Z5380 u22 22) u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6755,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7655 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4800,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,(R Z5755 u102 102),Z1834,Z1834⟩,⟨Z2652,(R Z6955 u88 88),Z2652,Z2652⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4904 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1892,(R (R Z5799 u102 102) u120 120),Z1892,Z1892⟩,⟨Z2689,(R (R Z7011 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨Z183,Z3746,Z183,Z183⟩,⟨Z1010,Z5094,Z1010,Z1010⟩,⟨Z2115,Z6108,Z2115,Z2115⟩,⟨(R u113 Z2952 113),Z7200,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),Z5291,(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2349,Z6588,Z2349,Z2349⟩,⟨Z3175,(R Z7498 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z633 15),(R Z4606 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z6809,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7774,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z879 26),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1933,Z5822,Z1933,Z1933⟩,⟨(R u113 Z2733 113),Z7058,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,(R (R Z5162 u102 102) u120 120),Z1063,Z1063⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6213 u44 44) u108 108),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7255,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1390 u95 95),(R (R Z5323 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2366,(R (R Z6675 u44 44) u108 108),Z2366,Z2366⟩,⟨(R u122 (R u94 Z3216 94) 122),(R Z7553 u88 88),(R u122 (R u94 Z3216 94) 122),(R u122 (R u94 Z3216 94) 122)⟩⟩,⟨⟨Z693,(R (R Z4748 u76 76) u120 120),Z693,Z693⟩,⟨Z1762,(R Z5477 u102 102),Z1762,Z1762⟩,⟨(R u49 Z2547 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z965,(R (R Z5012 u76 76) u102 102),Z965,Z965⟩,⟨(R u104 Z2004 104),Z5864,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7113 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z275,Z3860,Z275,Z275⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5193 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2229,(R Z6363 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z7308 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 Z1438 96),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2397,(R Z6734 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3248 127),Z7609,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4786 u22 22) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1800,(R Z5624 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩⟩,⟨⟨⟨Z150,Z3707,Z150,Z150⟩,⟨Z982,Z5066,Z982,Z982⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z6012 u44 44) u108 108),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z2863,Z7159,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1242 26),Z5251,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2318,(R (R Z6476 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3115,Z7375,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z6762,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4810 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5759 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2658,Z6968,Z2658,Z2658⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4917 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z5806 u102 102),Z1897,Z1897⟩,⟨(R Z2696 u120 120),(R (R Z7027 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z190,Z3760,Z190,Z190⟩,⟨(R Z1017 u88 88),(R Z5129 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2128,Z6132,Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R Z7212 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4124,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1363,Z5306,Z1363,Z1363⟩,⟨Z2354,(R (R Z6611 u44 44) u108 108),Z2354,Z2354⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z7510 u88 88),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4644,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5407 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7794,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z914 u90 90),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1943,Z5833,Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R Z7082 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z5168,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2171,Z6255,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z7266,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4192 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),(R (R Z5340 u22 22) u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2375,(R (R Z6683 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u122 (R u94 Z3222 94) 122),(R Z7562 u88 88),(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨(R Z697 u30 30),Z4760,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6881,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R (R Z5025 u76 76) u102 102),Z970,Z970⟩,⟨(R u104 Z2010 104),Z5946,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7129,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3866,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1188,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1188,Z1188⟩,⟨(R Z2236 u108 108),(R Z6379 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3092 u44 44) u58 58),Z7322,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4286 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1466,(R (R Z5361 u22 22) u86 86),Z1466,Z1466⟩,⟨Z2401,(R (R Z6743 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4791 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1813,Z5634,Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6929,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z986,(R (R Z5075 u22 22) u86 86),Z986,Z986⟩,⟨Z2086,Z6023,Z2086,Z2086⟩,⟨(R Z2880 u40 40),Z7167,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z353,Z3907,Z353,Z353⟩,⟨Z1277,Z5273,Z1277,Z1277⟩,⟨Z2328,Z6540,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z7401 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R (R Z4312 u22 22) u86 86),Z586,Z586⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u104 Z2495 104),(R (R Z6774 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3296 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4870 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1854,Z5770,Z1854,Z1854⟩,⟨Z2666,(R (R Z6977 u44 44) u108 108),Z2666,Z2666⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34575 ok34575)
