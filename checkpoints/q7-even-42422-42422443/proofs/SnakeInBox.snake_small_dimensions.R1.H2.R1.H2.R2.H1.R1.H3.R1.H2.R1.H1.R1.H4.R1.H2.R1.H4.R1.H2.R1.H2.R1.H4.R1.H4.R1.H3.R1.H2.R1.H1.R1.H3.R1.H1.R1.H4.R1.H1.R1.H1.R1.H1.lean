import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7231952416195958210572) (lf 57349)) (node (lf 2214830097) (lf 136352529055828) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 16107044928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 882795693293994020) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1122313) (lf 3309929) (lf 7231952429390097743908) (lf 1122313)) (node (lf 101716168319113) (lf 119852807847952) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297806) (lf 6443040832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 14966980688) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512712200) (lf 837761900606865448) (lf 111063828348996) (lf 10035389081661512712200)) (node (lf 11289920813158002606098) (lf 783718698971414568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 122606687084582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 909835989198389318) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 8117459212916736180292) (lf 12550627475)) (node (lf 35738222026781) (lf 11543511084) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 891789698409218060) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 7231889363602151653384) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3424585) (lf 8117504218126684389388) (lf 1597575)) (node (lf 10773096719422698307588) (lf 756690501989793808) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033081294923) (lf 16643981388) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1099000915631702052) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3539321) (lf 107763280150566) (lf 5033385995)) (node (lf 102816082665643) (lf 92369446043676) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388905489) (lf 117653516157000) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104933028083) (lf 1004410480989077554) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 878304193461829676) (lf 127557308317776) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 819747495453573160) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1004392885984198664) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 945866978798223434) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127663781805736280076) (lf 10939334720) (lf 9003002008747719229510) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 1135001672419442732) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 860277698713649172) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 8560117987306438590472) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 6936804515414115024916) (lf 4630683653)) (node (lf 56628540203047) (lf 94562832187408) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 138553095848026) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 12819185706) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 94568939094032) (lf 108863060230186) (lf 42334217805837)) (node (lf 103915460059301) (lf 10469605404) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033618231379) (lf 138546787385416) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 891817741928415288) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 107214061273134) (lf 7674728341350577111096) (lf 1499287)) (node (lf 1515577) (lf 92364614467624) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 891817738707189768) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 990907379560972370) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 113262784528456) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 11677728814) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 882810540257738772) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8117513223126915891208) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 31338833174565) (lf 100060390408208) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 1116992771199696950) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200673872) (lf 14966784056) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 5301739535) (lf 131952334995472) (lf 108863999754296) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 7896134290838605381660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130745) (lf 891820484734795844) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220745) (lf 13826023502) (lf 9002956965054864048184) (lf 1220745)) (node (lf 32439015923739) (lf 92365419872296) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 860268902083624972) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 8559919828922833928200) (lf 2023647) (lf 2023647))) (node (node (lf 778255) (lf 136352529055820) (lf 778255) (lf 778255)) (node (lf 13222035588) (lf 138550679928886) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 1044916484390510612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 6789149493632830849036) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 8117396131735627300876) (lf 548869)) (node (lf 6509830161) (lf 1080981571400237142) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 13825065032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465768) (lf 1004411579561197604) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 40134926016521) (lf 3441009) (lf 7674692301558441803812) (lf 40134926016521)) (node (lf 828755251310133384) (lf 138546787221520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523156041) (lf 117653516156992) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 14765514844) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 107213658619944) (lf 127556503011396) (lf 3422724115)) (node (lf 133602945163411) (lf 11274813480) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650887) (lf 105015977697340) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 1004417079401119814) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 7748569367438147846212) (lf 14698373275)) (node (lf 68723570860061) (lf 819749695819005996) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 1004413776973873164) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 107761266884616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3244363) (lf 91269397528596) (lf 1335443)) (node (lf 10773348923200854310916) (lf 774711497837576208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918146) (lf 119860592590926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980517099) (lf 1004403883113906214) (lf 16980517099) (lf 16980517099))) (node (node (lf 11476770955) (lf 3416479) (lf 134151559610406) (lf 11476770955)) (node (lf 102816082649227) (lf 756690504405811228) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192777) (lf 136347495530568) (lf 62128917192777) (lf 62128917192777)) (node (lf 16913441010) (lf 1004417078058942514) (lf 16913441010) (lf 16913441010))) (node (node (lf 10182981046450943836164) (lf 107213927055404) (lf 134154512400466) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 7896026211044618059816) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 9127583752) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 1004423676739420234) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914386186389) (lf 13086916672) (lf 9003002010946742485066) (lf 103914386186389)) (node (lf 516155) (lf 1135001672419475500) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 7674692286165279014920) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 9002839851673342902292) (lf 11074084997)) (node (lf 100617059377319) (lf 1135001672419213328) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 136355548954736) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 882810541734133802) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136196747268) (lf 107214866432016) (lf 134151828045866) (lf 81000834017453136196747268)) (node (lf 12684992683) (lf 138548935098396) (lf 12684992683) (lf 12684992683)) (node (lf 102158438002440724053245970) (lf 6443139148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 936853738202202168) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 9002893914660080746552) (lf 12282159239)) (node (lf 66524816023593) (lf 1116985074618269736) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 909801897895477256) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 1098993770618060882) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 13087014984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 837765193840148526) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 81373255860236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 7674611236765148987428) (lf 4764917767)) (node (lf 57728185999399) (lf 4832362512) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300615) (lf 981884780768084022) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248952553) (lf 13154902084) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 10940022812) (lf 120958627840056) (lf 13892706443)) (node (lf 131403384971407) (lf 981870487116922908) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 119853210615892) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114409) (lf 1004413780731969604) (lf 16712114409) (lf 16712114409))) (node (node (lf 1515657) (lf 14631329882) (lf 7674728343549600366652) (lf 1515657)) (node (lf 138001394393267) (lf 9298140890235679752232) (lf 138001394393267) (lf 138001394393267)) (node (lf 105181121531399715726983244) (lf 1004393985764278284) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445859000902036996286) (lf 6125057697579801018376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 981897981551394894) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 12482936890) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 860280998322323492) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309875) (lf 97865930522636) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 8117414146134136815628) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 786504) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 945860936114782244) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083120300038) (lf 3539313) (lf 9002893903664964468772) (lf 9740205152083120300038)) (node (lf 1044936279962468488) (lf 138546787287056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412361) (lf 138546787221568) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415253) (lf 15570108511) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 92369916264488) (lf 134153707094086) (lf 10403094675)) (node (lf 1089971177395601554) (lf 11274977320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 120959097626716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 990900776048754758) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 927843788759089210) (lf 8117513256112264724548) (lf 18143888187405)) (node (lf 68723570745373) (lf 9297996777246626889772) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450596896) (lf 945860934504169484) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3482023) (lf 115457848393736) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3375437) (lf 103364025614356) (lf 872488965)) (node (lf 774711505958748292) (lf 92364077334544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314800843) (lf 14630469716) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913400042) (lf 1004413778718703654) (lf 16913400042) (lf 16913400042))) (node (node (lf 11476885643) (lf 3383707) (lf 9002839861568947552294) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 94568469331996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461298487368) (lf 117653516222536) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147447) (lf 990889780932476978) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843716) (lf 981891932693938220) (lf 7748515314347014651954) (lf 1243039678521843716)) (node (lf 135802102669479) (lf 837761895305265192) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 860288693024784392) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549853) (lf 945870283775557712) (lf 16980549853) (lf 16980549853))) (node (node (lf 121508719730843) (lf 13087014976) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 981879283209945132) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 14966489108) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 7674728314962298044424) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 8117450179329202356244) (lf 13221601413)) (node (lf 127005875314855) (lf 589840) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140365) (lf 100060658925622) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 990896932791222314) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 10939367440) (lf 103366038880306) (lf 774704907278172292)) (node (lf 11611185293) (lf 1116978477548437532) (lf 11611185293) (lf 11611185293)) (node (lf 120410953375891) (lf 119853210615884) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 1044940129259290680) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416376981) (lf 13087719478) (lf 9002902921859335503928) (lf 12416376981)) (node (lf 12416639145) (lf 981877083783921704) (lf 12416639145) (lf 12416639145)) (node (lf 51133398229021) (lf 945830694914506760) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 1098999268176199772) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 113262784528460) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 95663954657326) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 936830092729516052) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 7748299120674179547148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 107763145932836) (lf 11208302727)) (node (lf 57727112224777) (lf 5637734416) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 102260219117626) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 13288333382) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 927837190347636870) (lf 89620667170844) (lf 108864268189756) (lf 927837190347636870)) (node (lf 1071961176664260750) (lf 6862963506918730334248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1080981565830070358) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018041) (lf 945863680263340100) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107144219) (lf 16107724912) (lf 7674737350748855124028) (lf 6107144219)) (node (lf 138001260109979) (lf 102266124582956) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944732) (lf 14966423564) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 7674584199774221926408) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 138550948364346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 860285396368900132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 108861046964236) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8117450174931155845132) (lf 1335429)) (node (lf 1368227) (lf 138549404860512) (lf 1368227) (lf 1368227)) (node (lf 12101532530700077023300) (lf 688204) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2056427) (lf 1004423674189283364) (lf 2056427) (lf 2056427))) (node (node (lf 92368171745412) (lf 3342709) (lf 93469628776486) (lf 92368171745412)) (node (lf 32438613270539) (lf 131948912312336) (lf 32438613270539) (lf 32438613270539)) (node (lf 53331750412305) (lf 138546787385408) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681428) (lf 16376389748) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161207443) (lf 13087637548) (lf 127556905664586) (lf 14161207443)) (node (lf 31339772796967) (lf 131952670539816) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619420) (lf 1098987173548294214) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569877) (lf 107214866743354) (lf 9003056050843736145988) (lf 51131384569877)) (node (lf 139100905906333) (lf 94563100852268) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 990868890211549196) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7231952413996934955016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 115458653700116) (lf 1409392645)) (node (lf 30239724216359) (lf 1134999473395925008) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 16912449620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913399980) (lf 1004423674323501094) (lf 16913399980) (lf 16913399980))) (node (node (lf 15944059559947) (lf 3506559) (lf 97867943788586) (lf 15944059559947)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839694) (lf 117654187327560) (lf 16107839694) (lf 16107839694)) (node (lf 16712130775) (lf 1099000916571226162) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 8560136028093227171896) (lf 1237015)) (node (lf 9076653869361651925158) (lf 92365419708456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1004406080123928584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 990906273606893648) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 138549404860480) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258149) (lf 860288693830090772) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8117459179931387346952) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 9002956945263654748180) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 786448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052440094493458444) (lf 100061195862070) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974385) (lf 12819251250) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 117660831105040) (lf 127555295051826) (lf 774704907278172292)) (node (lf 25841409253391) (lf 85767544733724) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 138546787385420) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130805) (lf 882808887433527356) (lf 16712130805) (lf 16712130805))) (node (node (lf 1515671) (lf 1597504) (lf 8117504242315940200504) (lf 1515671)) (node (lf 136351858475176) (lf 1134999473396219944) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 6051162634893771505672) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 10939531340) (lf 778273) (lf 778273)) (node (lf 97926681079912863791333380) (lf 12214501430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 6789140486433576091660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 115459727441956) (lf 11208417415)) (node (lf 128104447402149) (lf 138546787188752) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 9298239979323086733370) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 14966931530) (lf 7718199347) (lf 7718199347))) (node (node (lf 44532435656717) (lf 1135014318951071772) (lf 120958896275516) (lf 44532435656717)) (node (lf 63225878470707) (lf 774711500521963560) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 105012756471820) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1044942878508122180) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 16913031292) (lf 8560226102284798001212) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 113261241024556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 860290892316508172) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 6936723444023752441864) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 10939531348) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 688192) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751456828358694338600) (lf 1004403882979688484) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 120955675049996) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7453313345080875483148) (lf 90117)) (node (lf 4362346525) (lf 138551552344148) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 16643981376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1004410480049553444) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 22541129293831) (lf 3342697) (lf 7674674287159932289060) (lf 22541129293831)) (node (lf 128105521160357) (lf 6443073552) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125265038) (lf 136347495497792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 14094426194) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 92369916002344) (lf 114362363281476) (lf 1204243)) (node (lf 11289920815357025861650) (lf 783718699776720936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 105014769737770) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 909835982755938374) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 8560181070686570725444) (lf 14698111123)) (node (lf 68723839311931) (lf 131952938975276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 97865662087176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3457353) (lf 9002947933666353479692) (lf 1204363)) (node (lf 10773348923201055662114) (lf 10469212176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 58829174317131) (lf 16912449612) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 12819152934) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3187075) (lf 114360350015526) (lf 5033517067)) (node (lf 96218878664843) (lf 6715371533333206204444) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192781) (lf 119852807848008) (lf 62128917192781) (lf 62128917192781)) (node (lf 138555110105330) (lf 891817741525762098) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 94568939257900) (lf 134154378182736) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 819747495990444072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 1004393985495842824) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 1004418179181199434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 13086818368) (lf 7748569370736682729546) (lf 85837127663780156267462668)) (node (lf 1135011022429847708) (lf 927836086473424940) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 738671709124853780) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 9002839845076273135624) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 7231952420594004721684) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 94563100622864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132727140427) (lf 16107044960) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 11409285162) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 1335312) (lf 114360618450986) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 10469670940) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026200147) (lf 981897974504865868) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781943) (lf 891813887665029176) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 927848737299611694) (lf 7748515317645549535288) (lf 1761431)) (node (lf 35737953558569) (lf 963862685005971496) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817037) (lf 891787499385962504) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 990907373118521426) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 10939433032) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 136351119769646) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 882786897200971796) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 8560280116893024223240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 7674593222366639472676) (lf 4764803079)) (node (lf 22542605918217) (lf 100060658843664) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 927841585239539766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194345) (lf 12819333180) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 136352529055760) (lf 111063023042616) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 981870486714220572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 963883576398102606) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283625) (lf 1004411581708681284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1515669) (lf 1597524) (lf 9003002001051137835064) (lf 1515669)) (node (lf 67623924949035) (lf 1116985074618368040) (lf 67623924949035) (lf 67623924949035)) (node (lf 51132995575837) (lf 666609717040283660) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 6051198663690790535176) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 138551552344140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13222035588) (lf 12482773050) (lf 13222035588) (lf 13222035588)) (node (lf 1908841) (lf 1098983322371915796) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 8560036924712169029644) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 8560117989505461846028) (lf 90119)) (node (lf 6510092321) (lf 119857706958938) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874311) (lf 688200) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582760) (lf 1004413778584485924) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9740061023700435124228) (lf 3457393) (lf 8117414159328276348964) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 113256140750864) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412365) (lf 119852807848000) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 14764728412) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 927848736896958504) (lf 134153572876356) (lf 5570207763)) (node (lf 133603213598867) (lf 11274879016) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430036119) (lf 107764958093380) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 945864786217418822) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 102265520652346) (lf 8117504248913009967172) (lf 1286173)) (node (lf 35738221912093) (lf 837764092986343468) (lf 35738221912093) (lf 35738221912093)) (node (lf 12986944728738600452128) (lf 936853735249412108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 108860778528776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3260747) (lf 93468420816916) (lf 1597587)) (node (lf 95119098552453) (lf 11274616848) (lf 95119098552453) (lf 95119098552453)) (node (lf 99739700883462732043010058) (lf 13825212494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175161517) (lf 882796792805621798) (lf 16175161517) (lf 16175161517))) (node (node (lf 13624254603) (lf 3506557) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 756690504942682140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 138546787221576) (lf 53331750363153) (lf 53331750363153)) (node (lf 16913465589) (lf 945860937054306354) (lf 16913465589) (lf 16913465589))) (node (node (lf 1243039678521843730) (lf 927848737165393964) (lf 127558113624156) (lf 1243039678521843730)) (node (lf 101717107957911) (lf 837761893963087912) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 14966390792) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 1044946171204460618) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 117660831105088) (lf 8560280156475442823248) (lf 121506572230805)) (node (lf 516151) (lf 927836087681400876) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 860280997248581652) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8117414143935113560072) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 7674692292762348781588) (lf 13221568645)) (node (lf 96218610196615) (lf 12214255632) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688525) (lf 138555109113976) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 882798991828877354) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136398098436) (lf 10939269136) (lf 7674692304856976687146) (lf 81000834017453136398098436)) (node (lf 11611234445) (lf 9150422815860589019164) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020455122562727954) (lf 138546787287116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 936849883938816056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 107214061436974) (lf 7674737348549831868472) (lf 14429642887)) (node (lf 1405158271937331240) (lf 1134999473396187176) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 68725718605909) (lf 936823495659749384) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1099000918718709842) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 131952334995528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 9297996778346138517550) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1004411578487455764) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 6789068428839538032652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 97867541135396) (lf 4765048839)) (node (lf 57727112241161) (lf 6442975248) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 1116994970222854202) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175145169) (lf 13154115652) (lf 16175145169) (lf 16175145169))) (node (node (lf 11745222791) (lf 13087506460) (lf 127555697705016) (lf 11745222791)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 131948912312404) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114361) (lf 936856481008582724) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302433935496) (lf 1335392) (lf 8117450201319434911804) (lf 828750302433935496)) (node (lf 103916399583387) (lf 1134999473396383784) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 860280996711710732) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 90169080578056) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 113260637192270) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 12483035194) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 12819136548) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326259) (lf 101164465455116) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7453367388276404027404) (lf 1106053)) (node (lf 352291) (lf 131952334995552) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 16107044936) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 945846088077295652) (lf 7449960523) (lf 7449960523))) (node (node (lf 9740205152083120300036) (lf 3178869) (lf 8117504231320823922724) (lf 9740205152083120300036)) (node (lf 1044936279962452104) (lf 117654187327504) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434569) (lf 113256140750912) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867093) (lf 15571083368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 107213658783784) (lf 114362765934666) (lf 12013707411)) (node (lf 1089973376418857106) (lf 117659019165736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2040023) (lf 127556167467103) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 1004423676470984774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477269) (lf 963877535123947578) (lf 9002956971651933814852) (lf 33537319477269)) (node (lf 103916399599773) (lf 94562832351276) (lf 103916399599773) (lf 103916399599773)) (node (lf 843877) (lf 945832893937762316) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 120955406614536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 107762072190996) (lf 1409359877)) (node (lf 92370051022980) (lf 927833887449874448) (lf 92370051022980) (lf 92370051022980)) (node (lf 120410416439435) (lf 786516) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573144236) (lf 936839988334166054) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 13624369291) (lf 3408255) (lf 8560136018197622521894) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 774704902646890524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107839694) (lf 119852807913544) (lf 16107839694) (lf 16107839694)) (node (lf 7986667575) (lf 1044940128856637490) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 94568939520044) (lf 7231970454783723536440) (lf 10537312403)) (node (lf 135801968418983) (lf 92363809095720) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 828737104602660872) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549821) (lf 945870277333106768) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521223348365) (lf 131952334995520) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 9298140892434703007788) (lf 1564847) (lf 1564847)) (node (lf 1089999768120737954) (lf 860285395295158292) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3293461) (lf 8117450172732132589576) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 9002893894868871446548) (lf 11074183301)) (node (lf 100617059360903) (lf 622608) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 100061195796534) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 1044940128319766570) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 13086851088) (lf 107764085456946) (lf 85771370446980)) (node (lf 12684992653) (lf 85767007830044) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 1135026961187029068) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1044936275599810616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237141) (lf 12483584058) (lf 7674755362948341383224) (lf 1237141)) (node (lf 136901614297257) (lf 92365419806760) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 1004418174752014344) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1099000919389798492) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 13086916684) (lf 270363) (lf 270363)) (node (lf 46734412128261) (lf 102266795671606) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1004417076045676564) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 9002677717688710758412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 108862657576996) (lf 13355786375)) (node (lf 57728185999369) (lf 6443040784) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 102261024456762) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 14966898758) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 107212853215260) (lf 111063291478076) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 774711499179786280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879364) (lf 1135024762163822678) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712016057) (lf 1004418178778546244) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959644179) (lf 16644333688) (lf 8560181066288524214332) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 11543248940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 860285394758287372) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 8560027915313891016712) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 1117005970372755534) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 589888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820872) (lf 1004400584444756004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178809) (lf 111060070252556) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 9002893890470824935436) (lf 1597573)) (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 12101424440460528091144) (lf 14630469708) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925323) (lf 1044940127917113380) (lf 1925323) (lf 1925323))) (node (node (lf 1138699) (lf 3252619) (lf 97867675353126) (lf 1138699)) (node (lf 58827831877675) (lf 136347495694352) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434513) (lf 1135039055815114816) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272316500) (lf 860290894866645042) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013756563) (lf 819749701120606252) (lf 134153975529546) (lf 12013756563)) (node (lf 31339772796951) (lf 136350717116456) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 666607518017028104) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 1099000917913403462) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 1080966176089964602) (lf 8117504250012521594950) (lf 51131384569869)) (node (lf 103916332482716) (lf 927836086473392172) (lf 103916332482716) (lf 103916332482716)) (node (lf 942183) (lf 1044912086343999500) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 7305739390291907379208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 120956211920916) (lf 2483134469)) (node (lf 30239321546759) (lf 11543085072) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053955576127045770) (lf 14362083414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 1044926379995160614) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 13086752803) (lf 101166478721066) (lf 24740957921293)) (node (lf 33538124898317) (lf 102265050841116) (lf 33538124898317) (lf 33538124898317)) (node (lf 16107839694) (lf 119853210615880) (lf 16107839694) (lf 16107839694)) (node (lf 16712130743) (lf 882810542673657912) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 1116999921515298860) (lf 9002857885863061717048) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1134999473396121640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 1044949469739343952) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 138551552344128) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 11677466670) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 828743701672427540) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 8560181037701221892104) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9003001981259928535060) (lf 1105927)) (node (lf 8486322021408760414342) (lf 16107044880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052440094493409292) (lf 100062001168438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657386792662138960) (lf 14966734898) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 94568470126724) (lf 119859854393360) (lf 134152364916786) (lf 94568470126724)) (node (lf 61026049810471) (lf 981870486714155036) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1135043453861691468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554745) (lf 891817742196850748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805747849) (lf 1597512) (lf 8560226100085774745656) (lf 10805747849)) (node (lf 1531963) (lf 927833887852838952) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 1044909887320743944) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 6124949611188743929864) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 13087014988) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 12214599734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 990873288258060308) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 7674584201973245181964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 120957285662756) (lf 13355901063)) (node (lf 101716168335497) (lf 113254932774928) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 5100863552) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 13959299135) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 11274616867) (lf 127555966140476) (lf 82209907356971112272592904)) (node (lf 63225878437907) (lf 774711501327269928) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834326425623) (lf 122605479125012) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 1044942872669577284) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 9002956967253887303740) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 11543412780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 7674593206973476683784) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 13087014996) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 14362001472) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487591464) (lf 860290893927120932) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326265) (lf 127552744914956) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 7674674273965792755724) (lf 155653)) (node (lf 6509830173) (lf 981902379597906006) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 16912449600) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803241) (lf 891817740586237988) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 40133315338247) (lf 3285391) (lf 8560118002699601379364) (lf 40133315338247)) (node (lf 128104447385737) (lf 131948912148496) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 138546787188800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 14093639762) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 107213658521640) (lf 115461874925636) (lf 1543675923)) (node (lf 102816619585683) (lf 100066832859176) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 105015306608690) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 100066497658934) (lf 7674755369545411149892) (lf 12550627467)) (node (lf 33539064438813) (lf 136350985551916) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 909832137485139980) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 101164197019656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3162443) (lf 9002956940865608237068) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 85766739034128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 13825114190) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250155) (lf 801731999512805414) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3219847) (lf 115459861659686) (lf 9597722763)) (node (lf 102815948431499) (lf 756690503600504860) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395921) (lf 6443073608) (lf 53331750395921) (lf 53331750395921)) (node (lf 138555110105330) (lf 1004411580500721714) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46731190509587) (lf 107213926957100) (lf 120960372670546) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 819747496258879528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 860280996443275272) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 990902981514461258) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736230924) (lf 13086851136) (lf 8117504252211544850506) (lf 85837127663781805736230924)) (node (lf 138551150084252) (lf 94563637755948) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892547) (lf 1004392886789505044) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7231970428395444469768) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 7748461254658811691028) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 94563637493776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 16643981408) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 14966669354) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 1597456) (lf 120957688315946) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 10469769244) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020456222141603906) (lf 113256140750924) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 1004411580903374904) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 107214061338670) (lf 8117450199120411656248) (lf 12282159251)) (node (lf 66524816023607) (lf 92365419773992) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 1004423677276291154) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 119859854393416) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 138550143057966) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1004410478975811604) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 9003001974662858768392) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 57727112241189) (lf 102259682131984) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 100062001266742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 12617244732) (lf 16175194321) (lf 16175194321))) (node (node (lf 5301985295) (lf 138551552344080) (lf 114361557975096) (lf 5301985295)) (node (lf 96218744414351) (lf 85768350105628) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 1080977167783559246) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 909834889686761540) (lf 17249018101) (lf 17249018101))) (node (node (lf 1319049) (lf 14362894422) (lf 9003056044246666379320) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 1134999473396285480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 860277698176778252) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 81372987424776) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 113262784577614) (lf 1319067) (lf 1319067)) (node (lf 13222035588) (lf 12482838586) (lf 13222035588) (lf 13222035588)) (node (lf 66527500755017) (lf 1099000914557960212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162419) (lf 93467883945996) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 9002839847275296391180) (lf 155655)) (node (lf 1319069) (lf 119859854442586) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 14362001480) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093864) (lf 936838888822538276) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 8560136017098110894116) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 119852807913488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434573) (lf 6443073600) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 14967079004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 92369916166184) (lf 114362497499206) (lf 5570453523)) (node (lf 837769598262853778) (lf 11274911784) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650839) (lf 122608834625599) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 945864779774967878) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944730714125) (lf 107214866481210) (lf 8560226106682844512324) (lf 15944730714125)) (node (lf 68723839311917) (lf 837764093791649836) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695200) (lf 936825694683004940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 111059801817096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 97866467393556) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 92363272028176) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291179273090748661770) (lf 136353267253326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980467885) (lf 1004410480183771174) (lf 16980467885) (lf 16980467885))) (node (node (lf 11476787339) (lf 3539325) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 756690505747988508) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843385361) (lf 113255335444552) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 107213927120940) (lf 134155183489116) (lf 1243039678052057092)) (node (lf 135802102669491) (lf 837761894499958824) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 860285394489851912) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050845) (lf 1098989372571549770) (lf 17249050845) (lf 17249050845))) (node (node (lf 103914386186381) (lf 119859854393408) (lf 9003002014245277368400) (lf 103914386186381)) (node (lf 516143) (lf 94564443127852) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 12819005460) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 8560136001704948105224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 9002857866071852417044) (lf 10000375941)) (node (lf 127005338443943) (lf 12482723856) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140421) (lf 837769591886659638) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 891817740988891178) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049483) (lf 13086752784) (lf 8117504234619358806058) (lf 95118293049483)) (node (lf 103915460010125) (lf 85766739329052) (lf 103915460010125) (lf 103915460010125)) (node (lf 102158438020456222074355730) (lf 981902372551442508) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 945860937456959544) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 7748524324844804292664) (lf 14429905047)) (node (lf 1405189058262908968) (lf 927833887450169384) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398294557) (lf 1004417075240370184) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 1044956072647655516) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 131954482479176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 95662612480046) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 909808494965243924) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7231790286609372577804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 101166076067876) (lf 9597689991)) (node (lf 31338833158153) (lf 5100863504) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 1135009369000771642) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952529) (lf 14966882372) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 134152767569976) (lf 13892706439)) (node (lf 855780147877691534) (lf 1134992876326617116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 138546787385428) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018089) (lf 1004417079266902084) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 1597536) (lf 8560172059089269456956) (lf 1269787)) (node (lf 138001394393243) (lf 95669054717996) (lf 138001394393243) (lf 138001394393243)) (node (lf 16913244378) (lf 12818939916) (lf 16913244378) (lf 16913244378)) (node (lf 8658067553) (lf 6789140484234552836104) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 113262784675918) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 11006631972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 103363488743436) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7674728317161321299980) (lf 1138821)) (node (lf 417827) (lf 131954482479200) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 16643981384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342520455) (lf 3277173) (lf 8560226089090658467876) (lf 11342520455)) (node (lf 1400875) (lf 119853210615824) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 136347495596096) (lf 44535523123217) (lf 44535523123217)) (node (lf 112434676557187077582389332) (lf 16376127604) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1080971124227833896) (lf 115462277578826) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 119858042454056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2031830) (lf 630578720997998600) (lf 2031830) (lf 2031830)) (node (lf 2072701) (lf 1044943978019749958) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 981891933633462330) (lf 8560280149878373056580) (lf 33537050976269)) (node (lf 139100906021037) (lf 1116987273641459756) (lf 139100906021037) (lf 139100906021037)) (node (lf 876645) (lf 1004418175020449804) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 127552476479496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 108861583835156) (lf 2483101701)) (node (lf 94569074278532) (lf 92364614205456) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461643) (lf 16107044948) (lf 129206509461643) (lf 129206509461643)) (node (lf 16108044460) (lf 1004417077253636134) (lf 16108044460) (lf 16108044460))) (node (node (lf 13624500363) (lf 3441023) (lf 8117504232420335550502) (lf 13624500363)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 1712334) (lf 6443139144) (lf 1712334) (lf 1712334)) (node (lf 16712130803) (lf 1044932977064927282) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 107213927219244) (lf 7674692312553558081592) (lf 10537312389)) (node (lf 135801968320663) (lf 92364077531176) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1004403881100640264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 1004418179583852624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 131954482479168) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 1135001672419639340) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 801722103908155412) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 8560172030501967134728) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 8117504222524730900500) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 13825064976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249052440094493458500) (lf 100060658991158) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040714415) (lf 1044928579018416170) (lf 16040714415) (lf 16040714415))) (node (node (lf 94567463469188) (lf 113260637044752) (lf 114361155321906) (lf 94567463469188)) (node (lf 846771849111306380) (lf 85768350007324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089990970954113218) (lf 131948912312396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417144) (lf 1098983324787834936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416376969) (lf 13087752250) (lf 8117477220718175928376) (lf 12416376969)) (node (lf 16711622839) (lf 1080956277062467624) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 990866691188293640) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 1099005865245966440) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 117660831105100) (lf 270359) (lf 270359)) (node (lf 97926681115943860034904130) (lf 12214337590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 945860935041040404) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 90169349013516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 111061680865316) (lf 11208351879)) (node (lf 101716168335525) (lf 131948912115728) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717255) (lf 102261024522298) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 13557555274) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 107212853477404) (lf 114361826410556) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 774711499716657192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 1080983764853325914) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445854497302812360888) (lf 990899676537126980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107127819) (lf 16644595832) (lf 8117477222917199183932) (lf 6107127819)) (node (lf 9224227824150620029098) (lf 11543314476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 860288693293219852) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 91268592222216) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 117660831105108) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 622656) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 860288694903832612) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211577) (lf 114358605185036) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7674755338759085572108) (lf 1138823)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077006856) (lf 786508) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925291) (lf 1044925280483532836) (lf 1925291) (lf 1925291))) (node (node (lf 2885787659) (lf 3424633) (lf 101166210285606) (lf 2885787659)) (node (lf 32438747488267) (lf 138546787385360) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750395977) (lf 113254932774984) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101522781798484) (lf 882810542271004722) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161240211) (lf 878301994438541356) (lf 115462680232016) (lf 14161240211)) (node (lf 65424767508531) (lf 138549740404776) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961242) (lf 860277697908342792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227422780) (lf 936859779543466058) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127537679366701088780) (lf 1116999922454822970) (lf 8560226107782356140102) (lf 85837127537679366701088780)) (node (lf 138551150198956) (lf 94563637723180) (lf 138551150198956) (lf 138551150198956)) (node (lf 942187) (lf 1098983321835044876) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 7674674271766769500168) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 127553281785876) (lf 4630618117)) (node (lf 56628540153895) (lf 837764092583575568) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173196812426) (lf 14630518874) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1044957720237375526) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 107212852920336) (lf 103365502009386) (lf 42333143965709)) (node (lf 33538124849165) (lf 10469507100) (lf 33538124849165) (lf 33538124849165)) (node (lf 1966289) (lf 131948912312392) (lf 1966289) (lf 1966289)) (node (lf 16577880279) (lf 882806688410271800) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 11678277678) (lf 7305793459875714990136) (lf 1237139)) (node (lf 9076653869361651826838) (lf 92364077596712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 1098992671106433104) (lf 1056879) (lf 1056879))) (node (node (lf 121508719763613) (lf 10939367496) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 11677564974) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004403881905946644) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 8117504215927661133832) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 91270471270436) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 16643981328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1116992771199664182) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723024) (lf 12819300408) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1171471) (lf 10939531280) (lf 103366441533496) (lf 1171471)) (node (lf 11142112669538808283150) (lf 85768350040092) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 963883575726997582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 1044940129527726140) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319061) (lf 1335372) (lf 9002947957855609290808) (lf 1319061)) (node (lf 33539064487979) (lf 927833888658145320) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 1098983321566609416) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 76974940848136) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 131952334995532) (lf 778267) (lf 778267)) (node (lf 97926681115943859833552900) (lf 131953610063926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 9002749775282748817420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 127554355527716) (lf 13356032135)) (node (lf 128105521160359) (lf 5637767184) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 113254932742208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 13960208464) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728588) (lf 11274838056) (lf 134153036005436) (lf 10035389081661512728588)) (node (lf 11289668611578869858322) (lf 9297933724652820332584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248672326) (lf 105013293342740) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332411) (lf 1098986074036666436) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 107214598045750) (lf 8560280145480326545468) (lf 12550643867)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 8560036922513145774088) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 131952334995540) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 14630469696) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205353373736) (lf 1004406082002976804) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 134149814779916) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 7748461250260765179916) (lf 286725)) (node (lf 4362346513) (lf 117660831187030) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 622664) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880550) (lf 891802892548751396) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 40133315338245) (lf 3375473) (lf 9002839860469435924516) (lf 40133315338245)) (node (lf 128105521160329) (lf 136347495530512) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 5637767232) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 14966997074) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 107213658587176) (lf 120959433146436) (lf 1812111379)) (node (lf 133603213631667) (lf 102265856147496) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 105015709261880) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 936857580520210502) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 107214598307894) (lf 8117477227315245695044) (lf 14698111115)) (node (lf 68723570860077) (lf 138550008840236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 909804096918732812) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 103363220307976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3195211) (lf 90169885884436) (lf 1597579)) (node (lf 10773348921001831055364) (lf 85767544340496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 117661569302606) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 1004400584578973734) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3391869) (lf 127554489745446) (lf 10403029131)) (node (lf 129205167038635) (lf 756690504137375772) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418129) (lf 131948912148552) (lf 62127843418129) (lf 62127843418129)) (node (lf 16645005554) (lf 936846585403932722) (lf 16645005554) (lf 16645005554))) (node (node (lf 1243008891726479364) (lf 94568939356204) (lf 127557442535506) (lf 1243008891726479364)) (node (lf 93696104730988573316399126) (lf 819747496795750440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 12818907144) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598973) (lf 990902975072010314) (lf 16980598973) (lf 16980598973))) (node (node (lf 86322065875085) (lf 113262784528448) (lf 8560235117180634153034) (lf 86322065875085)) (node (lf 532543) (lf 94564443062316) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 747678908379611156) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7305757404690416893960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 8117396136133673811988) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 94564442800144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 16912449632) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 860285396771553322) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136398098442) (lf 107214597963792) (lf 127554758180906) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 136349911810076) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 119852807913548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 1004413779926663224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 8560172056890246201400) (lf 14429642899)) (node (lf 66524279136297) (lf 1080956277062434856) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 909832137216704520) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1044950569250971730) (lf 974943) (lf 974943))) (node (node (lf 6936696433977169445004) (lf 10939531336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 819750795330633774) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 891817739512496148) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 6051198665889813790732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 93469494558756) (lf 2617434119)) (node (lf 31338833174537) (lf 1135009369000722448) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1116992771199762486) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 14966816828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 115461069619256) (lf 11745222795)) (node (lf 131403384971431) (lf 1134992876326518812) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 117654187327572) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 909834883244310596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1515681) (lf 14631067738) (lf 7305793462074738245692) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 981877084186689576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1004392886252634124) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 6789068426640514777096) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 12482871354) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1004393987374891044) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277107) (lf 7674611223571009454092) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7674692288364302270476) (lf 155659)) (node (lf 303139) (lf 1080983770423492698) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 14630469704) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880488) (lf 1004417077119418404) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 9740205152082650513412) (lf 3506545) (lf 8560172045895129923620) (lf 9740205152082650513412)) (node (lf 8560118005452542083208) (lf 6443139088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523155985) (lf 136347495530560) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 15570821224) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 107213658685480) (lf 127556637229126) (lf 10134659219)) (node (lf 1089973376620322978) (lf 113260972589096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 115461539487826) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025429) (lf 107214866546746) (lf 9002947964452679057476) (lf 33537051025429)) (node (lf 68723839311901) (lf 9150422824656682041388) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 1004417075508805644) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 114358336749576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3342667) (lf 101165002326036) (lf 1089541)) (node (lf 94569275629730) (lf 92363808899088) (lf 94569275629730) (lf 94569275629730)) (node (lf 99740291233317385788735498) (lf 138552290541646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517037) (lf 1004411579695415334) (lf 16980517037) (lf 16980517037))) (node (node (lf 13624270987) (lf 3359103) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 9297915703657241051164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 113256140750920) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 990896933328093234) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 963877534184423468) (lf 134155988795496) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 837761894768394280) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 801715506838388744) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050813) (lf 1099000918181838922) (lf 17249050813) (lf 17249050813))) (node (node (lf 121506572230797) (lf 10939531328) (lf 9003002015344788996178) (lf 121506572230797)) (node (lf 1564859) (lf 1135001672419541036) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 9932890132) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 7748515297854340235284) (lf 11074117765)) (node (lf 100616656707719) (lf 524304) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388872717) (lf 100060390490166) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 945860936517435434) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 13086818320) (lf 101167015591986) (lf 95118293049477)) (node (lf 12684992677) (lf 85767007764508) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 117654187327564) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 1004418177973239864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659209) (lf 1116999921649516590) (lf 8560181064089500958776) (lf 10134659209)) (node (lf 1405189058732695592) (lf 92364614500392) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725718605901) (lf 945860934235734024) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 1044956066809110620) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 138551552344136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 95663149350958) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1004413777510744084) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 7674512144379207122956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 103365099356196) (lf 10134560903)) (node (lf 57728185999397) (lf 113254932742160) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 102259682246714) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 13289119814) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 107764756545596) (lf 13892968591)) (node (lf 1071961176664260774) (lf 94569274638376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 981902372954128470) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185273) (lf 945863686705791044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 16107462768) (lf 9002893916859104002108) (lf 3959660571)) (node (lf 102816351084699) (lf 100067101294636) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832844956) (lf 9396019212) (lf 14832844956) (lf 14832844956)) (node (lf 8658067521) (lf 6936714436824497684488) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 1080977171206242382) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 14966620196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 107761535320076) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7748515293456293724172) (lf 1204357)) (node (lf 1351843) (lf 136352529055840) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 16912449608) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 990882084351082532) (lf 1958123) (lf 1958123))) (node (node (lf 11342520453) (lf 3309941) (lf 9003056033251550101540) (lf 11342520453)) (node (lf 32438747504683) (lf 1135026961187029008) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 119853210615872) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681444) (lf 16375513183) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 11544059948) (lf 120959835799626) (lf 12013723795)) (node (lf 1499191) (lf 11275075624) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1004379691844468744) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1044943972181205062) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 102265520914490) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 139100906021021) (lf 1135001672419377196) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 990896930777956364) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 134149546344456) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 114359142055956) (lf 4630585349)) (node (lf 1368103) (lf 92365419511824) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 16643981396) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913350828) (lf 1004418176765280294) (lf 16913350828) (lf 16913350828))) (node (node (lf 1155085) (lf 3473791) (lf 8560226090190170095654) (lf 1155085)) (node (lf 33538124898341) (lf 9150359765465805717532) (lf 33538124898341) (lf 33538124898341)) (node (lf 16107839694) (lf 138546787287112) (lf 16107839694) (lf 16107839694)) (node (lf 16712130791) (lf 1098983324385181746) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 1080958479508570156) (lf 8117414170323392626744) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 92364614402088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860290892048072712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980353213) (lf 990906280049344592) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506840682645) (lf 136352529055808) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 100067235512366) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 7674737322161552801800) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 8117513229723985657876) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 688144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344237589254090412032012) (lf 927841584031531062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855513644349823500462) (lf 1098983323848310826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94568470126730) (lf 13086916624) (lf 120958225186866) (lf 94568470126730)) (node (lf 1433647) (lf 1134992876326420508) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 136347495694412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554793) (lf 1099000916973879352) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237129) (lf 1335360) (lf 7748569360841078079544) (lf 1237129)) (node (lf 16711622825) (lf 1116985074618302504) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 1004423672310235144) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 119859854393420) (lf 270351) (lf 270351)) (node (lf 97926090784102505085681668) (lf 12214403126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 945837291984273428) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 6567779557548658819084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 114360215797796) (lf 13355835527)) (node (lf 92919941079177) (lf 136347495497744) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 1135009369001033786) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 13556768842) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 1134996726765027356) (lf 115461338054716) (lf 44531361882121)) (node (lf 1466419) (lf 774711499985092648) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 1135026961187078234) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 1004423676336767044) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 16912769148) (lf 8117504244514963456060) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 11543347244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244316) (lf 1004403881369075724) (lf 16913244316) (lf 16913244316)) (node (lf 8657969249) (lf 6789149491433807593480) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 119859854393428) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 13825065024) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807456308923179341512744) (lf 828752497765449764) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277113) (lf 115458116829196) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 8117477196528920117260) (lf 1204359)) (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 16107044940) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1098983323445657636) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3449251) (lf 103365233573926) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 6346436651858344083484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418185) (lf 5637767240) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936103172250566740) (lf 882803389875388466) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 120960238452816) (lf 14161436819)) (node (lf 30239992635415) (lf 6863008542915004121128) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 738665112055087112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824769596) (lf 1004417079669555274) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736280084) (lf 1135009371618508858) (lf 8560280150977884684358) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 94564443029548) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 1099000914021089292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 7748461248061741924360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 134150351650836) (lf 2483200005)) (node (lf 30239724199943) (lf 94562295316496) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 136354072559706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1099000915765919782) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217707533) (lf 107213658325008) (lf 107763548586026) (lf 42334217707533)) (node (lf 1351112876580175884) (lf 10469572636) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1728595) (lf 136347495694408) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 878301994572759086) (lf 7453367412465659838520) (lf 1237127)) (node (lf 9076653868811560468630) (lf 927833887450136616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1004410478170505224) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 1099000918584492112) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 13086851144) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1004406080929234964) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 8560226073697495678984) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 6789149506826970382372) (lf 1543577607)) (node (lf 1384489) (lf 16912449552) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 100062001201206) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 12348809272) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154255887) (lf 13087014928) (lf 107764488110136) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 1134992876326453276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 113256140800078) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 891820491177246788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 1597516) (lf 8560235107285029503032) (lf 12416360585)) (node (lf 33539064422427) (lf 8855364989270316662824) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 1099000913752653832) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 6789032397843495747592) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 131954482479180) (lf 188431) (lf 188431)) (node (lf 1614018) (lf 136351656640566) (lf 1614018) (lf 1614018)) (node (lf 15503777959) (lf 1044940126843371540) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 91268860657676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 134151425392676) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 117653516156944) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191291231262545068174) (lf 5637734464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 13959422032) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728584) (lf 13087604776) (lf 108864805060676) (lf 10035389081661512728584)) (node (lf 11289920815357227327522) (lf 95668786282536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672278) (lf 122606552866852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 1099000917779185732) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 107214598144054) (lf 7674737355146901635140) (lf 14698127515)) (node (lf 35738222026797) (lf 119858310889516) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 891817738975625228) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 93467615510536) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 131954482479188) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 786496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 882810541331480612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 6936804511016068513804) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p32711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488e10e9222a4170ec490552ff80a20f8202ac05507c14bf605e8c20a5f7192c33852f982120c04928812ea5ef06a40ff52f580820f6a979c12f25e33f141ed52ef82162b2a976c5a30d49215e43788568fdb227c3f652eb85420dca974c17d038d4b9e12a801304654b9634d92e387b64b8640b8896a5bf042456552dd8f66225a96dc075259e096296cc5dd0baa1bd296bc6290b654b560c391f0a5a71da417581fea5a301f42ef8402a59f03ac073802c87b70ef41ed52cd8b4a008412c52cb87621aec0a0833aa59315ec3bd858ca58f40ec87c81951ff14b161c092c0a5871c142b5873889b30f2c26c52c18ab231aa95fc04901b54af6274919083ab1dcc2bf92bb0982216442d88b111522194429858d03aa13fa3ddc80f0f7531ae1058c6aa57705dc37f84c10a394ae638383748b2315ec2c843e380960f8a95bc5850a294ad62ea860c8c8b191c32285b2a5670ec40a083368da315ec3b9858d0da24ac6434889d913e22725c7c5d50c112b4682d919709ce46ba565c3bd008204b47e283da89b31a2c26c4ab7971e2b44565837f156d45ee0bd80cd038d45be6f28f4b09ce3bfa826d04d22f6139c8b752afa21640fc273912889b3047c26c52ad8efe489c94c85b298d715ec3bd858d245e470a5cac3c90c4e16ca5c7cc6b172a0e045c752ab809e0b4406d4377875e0dda954c1e503de05aa953c1ed03f605aa1f2c05707c94a9694b92a3841a07bc0e552a1822a136a94fd299253b01c412d529b8b06161426a52998bba17643b44301842a0c0294bc20d02d531ae1c2838b18d54a561e5811509b14a4e3838376a44f1dfc913529187961362947c5c700c617e4946c08f251722043ccc8630f314a260a0833ca50f0f1c2e983fe910f08642ea82568fbb221c3ee528581be0b821bcc3af06f14a0e1d7870706f14a060be81cca4ff189c05a82b085e70ecc179527d8b6e17e293dc2ef24f3194c32785b287af0ef41eb52778426027414f527594da2b4c05d8b98a4e710542db83daa4e3085c13a833b04b9461e228844f088a461a937cf8501ee3faa936d0a104d64422935c3af0cfa1a041ba52698426028c14f5267842e0b3411a481790c6205a932c0570465498e085803f09d247fc930d1f702591ece43187b2845b013c1164235809e08d292fc7330d49497639a86aa9f8b20643dac8010f693f067e08fc509ca3eca8e2c5df2389496e31f8790a4b318fc1d680df05bd0ede3b683a704160e341db52578af61ddc257858ea4ab03347b180750059494e22780f7150549463f287aca49f48f43be87688ddf0f1c2c3858508051b7e36f86ef0ed11f9645187e4a49b085c0298232a49716cc3508630a493047c26e432587560c92923c795102548b61d3922ca48b00dc1ec5243815610e2920c8b10fb906762bd858f033a48fe43387b791521eda91ec7030e0216ca91dd0772146098c7c742318c3e195a06dc2170461035e06b801501b5096610c8258a47302ac21d51c58432471291bc1db01f912062c380ef090148d6055843ca467186c31a52318af6082c916858f245f202c436c86f10d948b610583b8a4571bfc0bb8364a4530ebc38792278c8a1da2912c583075e1c443b452238d16047c18841d18cf616cc35b86a6839f073c0f281d0a44313c4084812ea43f16e4113521d8b9a01ac1f8521b8f8a1e564528794a433018c04752178e0e1da290ac2710449484e3c28810a423070c2ba520f841e0adc114520d86d607fa3c4c789112a1a72905c6c5029a0cea412c82511462042904c15b029e07fa903c5bb008213c41ee52058cd2198c3b452038d121c44189520189d2042c09751ff8b7a08a28fec20503c616343de88b110c947ee1e186750216132a8fcc12f23ef1f243d8c8850f6147d638a862d0d2e19cc2d951f38c960bca8f8c7050a7147be30391ed8dba47ae3768768a3d30f2431380b5087547963878374800f001c00291e4821f044408781fea3c31f9445188928f9f47843e744818caa1202178c3b305e1479e2c3865509093d8e0d381b3019a07fc087821901a600b40d381b31ec546f610e91bca3cb19dc18051e38b0e12023ead1cb03fd1e3e3c787d4910f22c4443481b914620923c2c78510354786451887a906b223441a47d791461f5a8efc81d104d47760a181fe8ff71e3c3fd48498f122122004c009000221f62e383ee8f0f1e1c43e47e78f121f9a40ec78710391f66414889b108d1e363c687d88fa322943e8482d859e3fb2176c3b305d91e363c6882ca3b7228c3e743e1878a0f828ecc2170469475e2e485f8a3ab045409b51d38202474643587a7911a1e9a8e7c147029600b28e6c149028a00b28e5c13f027a00b28e4c70502fe14e28e3c0df01fd471603e825aa3870e9c1db51c18c7e128c3bb857d0412163c3c8c86b0f22222c32e51bf82260c428dec1130d020c428ddc1e703de07328aad1bb228a11248aa51bb8896114c89f51b982f605fc21e4cbd83d207c40e64225841e0892653c2190b460c1c12e4a7594ea46dc6538ca5095e29b2653c4a90926331253aca7519aa2a142558ca694eb2a2c65e84a514e92a2e24e84a109122a2a8dbc49f0946123465751b58eaa1d4c8d9c0751ec701e40ff4f59809a04da7abcf591eae00c401a8fc69eaf3d647b1803b1ead3d660198039007e3d628d8c20b0769) (ReplayFast.packedGroup 6 0x4dae1038c02a6d34da4229844b22014da68838449222d4d9e3878378a4b71ddc92d8590a6cb300c3bc820126c7037c31f87aaa53f08049aa8389253d4d7e6108ac7188a157452e80bd040212f4601877b0b1e21ac3d3935d1786192c9af53618c5e312a9afc2010ef6163c43587a726ba2f0c98b80fd07160e0406e8b85265e2fba9aec0df01f94d6e3c5935990ca162a9abc05302d54d562af876d0b1d4d4e150932f0eb20de29a8c61d05594d3e105877b0b2147762c291dca4f71dbc93d534d840e02fc999534b826a04cc016450190aa14029a4c2ed05e6193c158532da65a30829a3c227268b1f3440c534381be0a5c07e925924821e929a0c1f702d54cfe37f84210a3d4cf68e6833ca6771c4429e529f8df6157c3b6929ea673050419d533781be4cca99ac04d01a54cce8e187db01f94cc6385818106160dea997c2a105e122b638e87bb8f7622b2996c4a118294c969928c4506fa300c995c77b04164c7a994c07104b148de91b81a0a4f7470c93d8804a64f175412c5325984230542508a5ca64705fc29d53218bbe1002984d3090cb919860c487110a75196e330873d0cb54c7e98c931d901621b42c8531b8ef2470a3edc7a910150afe8e182bf0fb6202298cc77b238548fe91f81a0a62f1dec8e1922f0b1d4c563178c48a627441c2278ff8a62302ac06c530f834248fc2c7530d8e0a14ea448c80111214c2e0248232a613223c2c853078df61c72982c06f01314c0e0b886f909821472447c86d111d4bae32582f0a5b7195417842e18c860b82969c5d30c194aee4248814a55b21a442a84fea53f1c74947c89510cd4a268e880fea50b09ac83e527b912a1c728e9c80b10da4b223dfc209094a02fc8e9858e80df01b403781fe802300443df527383c621e23d5c0fd0cba1eac44852718b764b92931c0bf1841495683885bb20fd49162729032a463192c1775227823e1a2c189522184324ab290fc04d24a9483e1d992d2a3ff49c412c51fd8af647f28e0c5432381075635781d4a38f0ec494451b1876649ea45cc40f251d22de10c929e833b08140ce48b584324b6a2c6c7730b1922ce1d3923091630ebc97548a98afa4aea453c03724e51c0e3819226914b0eb494248a3841e498a44fc3bd248921f61df887c913700fc8ff488d8b7a483a437c20f243d218e020922085fb085417e4221841e08821dcc3a707710b7e1d682de853f084c14f442f878210ba407c207238d163e2bd858e87d70efc1f543f1877e0fc2123c211048d090e1088242848b084412242e1875a0b8216ec3ad05b910b61e0842c864f0eac193432387560c8a171c3ad05c5089e10782268447083c1114229841e08a2181c21506050bfe10a82fe901b0e9c8d843b5874e0ed21ecc3bd07b10f561de83d487bb0ef41ee44c9878613221f6c3bf07d90fbe1df83ee87e70efc1f944c587861312266c3c30999131e1e184c68a3f15f428f44658b021192400c80f10191fc640787f08f57203c3d541e390de078a3dcc86f0f711ea643787a88f9b20043e647a390021e8a3cdc8010f351fae40087ea8023218c00847a190c61e82425c8631095222e446888a907b223441e4823911a208a3f0c88d0fc11f6e44687da90a3227c4284855913e2152410c89f1041225645488a690b722a442d484f9152213a419c8a910651ffe45487fe90eb22c443a478b91621e2a42cc8b110b120de45888368ffb22c43fe4885910a2252430c88510c11fde44287f69053226c414479f91361e7a420c8a510811fd645287f490e7228c439478391461e0a421c8a310851d2e45b874a915f22cc3a5487991721d2a43bc8b50e9521d6457874a8b3f21d42cf487390e6167a3e0c8790b3d1efe43b859e83c71f040f147bd8f7e078a3c5c7bd03c500463c580108f071e0c008436587520d921b3c3a906cd14762be851c89fb15fc27e44ff8afe13fa280c57f0a01118e2c0846288cf1604233442b878210aa214c3c10851132e1e184caa60315ec2c645898af616222c5c57b0b154b562c192d4a593082c96452b9875e4ae21f1c3c507c547c62c191f0a53b086494e43e5878a0f925cac21b17294a4e1d79292a5430f2c9504235842e08d2116c2170459495e1049256a45b1dec91652698c2a49a2921c3c9248549263459248a46b0f2491a5207877a481a901c21d240548ae1d4922aa4730f2491c521d877e48728f9c3b323e547961d791e4a39315ac8e442ef87660bba17ac3b305e908ce10b8232845f085c11744858b0e1212155c21b05550abe10d82ae855b086c15645358b0614d21efc3c507bd10fe1e4843e88730f2421c4437879210da8dfc21d237d11fe2c3847e88fb161c23e44838b0e120a19cc3b106710cf61d8833c867f0ec419f44d5879613521bdc3af06f50dd61d7837486e70ebc1b9425b8432096a12bc21904ad097610c825c8563086c158430d843a0c32188c21d062113761e584dc89af0f2c26b425584320952200c3c7080114462c28510866f0ec419b433b87620cea18ac21d06290c3e10e830e8627087418942b384360aca201c3c708050ffe1e383fe87f70f1c1fd43fd878e0ff221dc3c9087510f61e4843c89b70f2c26d453d8b0614f229cc5830a7114de2c185368a77160c29d51b9879246e2968c3c725a14b2e1aa92caa5370f2c94d527f843649fa932c21724c9)) (q (ReplayFast.packedGroup 6 0x4fa63aa876302c61bd29f3c6eb06b14f961d883b300e209529f1c63f0cb94f861d486fb10e94f7e5f9838317c94f763bc9333840e4cca9edd34504494f662d183ff09a54f5e10d821905dd134e2698510a6fb1a249be53d597ea293c2528bfea6eb00b49679374834302f410081a0a7a700d413685bd27a3023c9e7d21b044d4f360308037011e491c1eb53cb83121c4429c53958eda4e523edc7db07714f261ca9282a78f150c210848b23494f163bd93c2a36b1d448da82f28203082424c8100a78708242558590915b159c45653c1a21e102488453bf84da41f29dec5bf07b522b61c488aca7773e14875827120d91fc63f88870a773154c2a68ceca47f48fc9804ab58a8a157c55a53b7829a14429dac11d023207fa9d9c55b0aba150c57553b18ab615742aa8ae6a75f0ebc0be81fea75b05f41bc53ab8e161c3c2d95263855e193493153198caa03bc2414805857237aa3ffd06f1fda0ae485e432582760c921b3c29706fe1bfc0bb931906ce1ffc40253a981524d4e30e82ae997f0e5c9a94ca984164c6254dca871536335c2508cbe950f29bc54384ab195129be24584a5093a29ba9d3c17d25254e9634086a68fbf1bfc3ef523784021ea43dc9236a7474d549d0d1d101f94e0e0be938297871ddc1048bc2a73f03ac12982f2a6bf4d7c07e539d80c2091a41dc65510754e6e17681f7067d1c7637c871c828b051419b5399907a21aa9cbc11306194e56980928f0e354e4e96782f2a7230f2c1e48536907703bc17947df852e49643ef8366864b1acc19245018a0220ea9c7c18303fd4e360f891e2a7171eec0d047df8ffe1f7a456c16f0df622b40d053878f761c6a9bfc04d01a14dd615182f0a6d707c429d436584920bbc176875f03ee0cf20b9c17306c94d9615092db81de4b6a996c7a310314c963c3881294bb192c16582f081ff03fc52e5317875e4dfa98ac04700de00b297ed28f2601498e31391e2989701ec28585db080103fe99680fe8f6f1edc0d04c4984164c5a622c161206d30fe2d486a6985b1bdc1bc4c03854a4e1a5f7c04923b12e1614a8378958f3efc7b882651ef525d68e8935c92e7216c43347d5a38606843dc880a8203038407e40ff94ba03fc992897512e6300c0808b851d0239f487a838b071a0dfc5638c4b17de05f4383928325261f54054861d055e30b4325877f0ce21da434285d125ad30b607f8101170a300c99290f507162b1c1bf8bef02fa0e3462592831843187431a4c15a68a0f6a5e1c63d26c91f5607f8b8524c63fd2080ca5d25fa31140808c21019a033c05b936b01fe1f549ba911e8203311407f932521ea300c4ba8973182a2f0c0808bef0706312c3178c4918424dd407f911f24ae15ac4328c3f10b21bfc0bb933f0a3e30b420f8480982b4dac92d8c490c5e03fc601932521ea312c1c18bef02fa30549928c37841a071a60acc2101fe01548818c15079e30da97ecac7180629749b580ff264a43d41c7838118962fbc97e80b7262a2f0c150928303e20bc431d864b0caa3124616877926cb03843d5531594ba2b1c601932501fe43d41c78c4b25fa02dc9b29314a5fb03fc56392fd1fe94e260a18510a70f0c14016538385424a0a9bdc17902f600b29bcc7770f22163a9b0c37f26994d7e3d387bc9073216c41c535382fa4a0a7b1c133039504069a981e902012f7e37d83830e392c6e3b7838d269922c63b7838326650ede7fc8fef088e3fca0efc83708c904060be88b105424d4c0e3811305aa014c96740ff94ba4dac9af9325188a12f4601877b163603fc5c281011842077c1db8c4b17be4dd41d9877f264a300c3bd936b12ea25cc74690f90b1e0dfc4358bef0f4e05f4383929301fa1ce406e868123e64a6496b4bdf970a4c945e1933706fe2fbc0be9283015218a415743b78ab60e3487c41df94ba2e14080932518061dec9b5853f035e163c98b886b06fe0e343d38bef189603f49ae83af0e0e4a4c3bf928301ba03845e180a923e630b432580d50b0e1da400b83330d0a0c42080d32518061dec9b58d711ada3fb41db837f18962fbc3bf817d0e0e4a4c17b8c2126f614fc2c7886910d61fb43d380fd26ba03740ef8bc323e6192c11b87690d5a0ccc1938bde81ff2c6c622932526be12f4601877b14ba4dac4ba80ff019e033461087d526c23a24746858f116621ac1a087a701fa04049ae80dd01022f0c8f98f6325494d862ad93608fab300c3bd897512e614fc0d781bb0b1e21ac3d380fd26ba03740708bc3185a0ecc2c387d481ff2c6c622932526be12f47f68c2126f603fc9c18bc29637297458d9378a70b0a5c85e43b78ef60eda58dc0b7264a4d7c25e8c03188a29749b58c2116362f0c3259385197a4cbc5f793610ab60e0c87c5385988a300c29f931727074d849928c030e2a0e0c5f7817d05420de4388856c963712f49b09325016e4d7c07f8c21188a300c2ad90f907062fbc106928081ff12f407f936085bb1af43b440ff94ba4dac06f8c45264a4d7c25e8c030ef614fc2c7886b0f4e03fc0408865248222cc1a093170e2a0e0c5f7817d0cd615b43888379052a0b1416e829304ce2c6a9c0c4210c8611929bfc70b06ee4df63428768a6f74dd47fc5379a4c62e129bbc05323b10ede98e83b6a6eb155461b53738bf24dc63c387c4a6df46e4242535382fa4d4a9b6c03d0191) (ReplayFast.packedGroup 6 0x37fe39a94309be304240858df1285a38426d0d219248e0f6a6acc1c101a5351e33584bc9a5b089c3e587991a5a349a6a0c2d50c3a0aca696c08f081239ba692c66b0c0d0c6e1ef8e23063634946ff82751cb9349610c83b107664b9ca268d471d1e39a46a08da128f2356469682c5059e3494a448d369ab33684a3c944d1a8e3a3c7348d411ab23a8c16282cf1c9a522476d4d59a8f239647348d591a8e3a3c12f8da1042a0b447024e538d9222e2702c037289a350476a83d907b638147298ec09dab00dca354e5380c6171c01b83bd1daa1b2435386730cfe023c6c8879309be1e1443983ef084611747294ed5806e22e2760cd9d1d671b3c45c4e0580c6171c01b944d1a82381493e85f70d921b3c32c808f0f261e6c3c2881907de0f6422e848d08a6112472984b91e79394e1d883b30d4e1aac2d185a904ba007421d87311e49381601b946d110137fe10c83b107664b9a6fdc7d7053d350620384151a8136866a38da09bd3168431b4da19b4209d48ec81f903d64d5a6d0c3b10766095400980da9ab336846ac8e531b8f0b14a144d599b423be42dd8f55289a3c546a38d5908120ebca3c8eb329123b7416793ee9b4316dc7344d4784ee4f9218dc3df0636351c2dc85b71bfd351e77c85bf1c350c6e1ef831b1c4534ee2d086309a631a8c2d4863098cf0d0c6334c0d8c3648e21e9c7310d450c7629084d4863751341d894791a6237fc70d8e051be2101c69d8d470d92371c6fa851317e62f5c6038c0b181a304418d8343063a0f4c95688b91b42058468e4dc78dd6351ea268e051bfe386c20394791be20ebc1d883b30d4e1aac2d185a90e6609746fd801d29120acc6f44d3ba89a381470d840728f237c470f8d4701fe1b3c6fa81631a75351ea3c8df11c3e51347028e1b080e4fa469dcd5d1b4134c6a2687550ec6351c6988f151dbe3c641de80431a761bd4a408d4104e2089c3e58817114e13c40b18dc69a775134a3c8ea301fe1b3c760948102c635046e384151ab934c669d8d311d1d357627892de9a63101c69894811aba1b249f382711da94f9e021947d044d3b561d8851302c62fcc5eb8c11181a302c68c86b302764ab26aec40700860ec41ac825f044e1f2c3cc881707b648646ae84f1281134c620380430eaa1d8c37a80ff1daa34c477ec063291534c66ae86cf1a613b5602193e504be089c3e5881707b63bf476a84f102c236e277ec0ff0d9e3a5269dc7550ec63be477e94871a76520475d8f018dea391e36780fe9a8f39a47808d47289a39ba6a3cd47080e3a3a6a3c68f1c8e0ec4a4694911a8e097c13793e527ce34c2a48c03f07620ecc6ac93e500e2097c12e82270b461f2c40b83db09da1aa43988f4ca91b0424031948d28e23b4456584ed1e9a523e3759418a8e300fc13693d09e0339a4a388f011d1e523620480630086522e13893d09e0302043478e470086513478a8dc704e2105411387cb102e0f647808e4d02c651341d883b329123b6c39986a90526168c12b5489875e0d745f24f01a8520b2ca328d7f08923c02a38d44d1d1e39bc7348d4704be09bc9f28d312813058c68c4d47880e51c402183bd041e1d740f983b10766089c3e187cb0f8a1e1440b878707b2502436486ab0d4e1cc42d186730b5219fc12e88730a72016c00e807107de10f42118d46a90f09c401a840f00c64f42a42c5a90d49520e33f9294a90309ec9f254778e661aa2723d479289a3adca3b8eb31c8e097c13893e51a59391e723804329020892723c3af056a50a472382b727de3a6aa40c4070f961f1440b878707b6502436486a70d5619fc3988eab09be3abaa3fd3710be951f63e28787281151ee60a8226a8cf519c1135479875e0ec41d9830f061a168c00f825ca8ef0ebc1d894769d3b0ebc1d88efd28423a72a3bcea328423c62a3ac0a90565031604e80c4a8e71b243535471a89a0ec41d985c10b8e09740388d40a8df51841ec546d80c65172a33c03728cd51ae0319460a8d351844535467881e018ca275465875e0ecca31c627016a0acaa30c8190f36023aa2fd44f044951763cc808ea8b718542165459802e0f82a2bc7830f86089aa2ac5a10875514e2dc937310dd51462de8226a89f486c0474caf8212503243ec7c30f0a21f2425c84b0f9529be5378a8b195e123c539544d87620ecca25c5df00fa0972a24c03f2819511e30d9234a88b007406954438e2a15daa20c09f287f1f2c3d080c8a87b305411443eb8b8e0faaa1dc521246950e6281943780e61002a1ac673099550ce3e488850d2d50c6374942f8cfe1a8aa16c3af0762047c3458314a857186c318540f875e0ecca075429875e0ecc9a853f38cee04249f98347284f04b4a12d2dd0d35508e0fc81eb02d55086340830ea83f0b4411a541d87022fc2a0dc09d01911f1e16791d88f3f1e7c3e353f9a7f2089a7acc1c11eb1506639886aaa82f19fca0ac7310d51504e55e8abb07062b22a08c737073d503e05482aaa81b04b48fb886e87e3018c1f853fd82164ff2a05c03f27f5502620385c724f9501e0b08288a80b140c94a54038a0650062e98400a7ff19e408684c8a7fb00fc2de93fba4c2089a9fcc69b27ef22143e453f58e2a062c1cf53f386021fa43d9812ca7e3005c11953ef8e660e729f6cb1106862fe29f5c67f25414ab627684e7255a4b229e1d1d12785))) (q (q (ReplayFast.packedGroup 6 0x34926efc4bf0a7e377a724c7371ba9378e38285349bbf14d428c844b198d375630e82c90c6d36ce36085b29b23186c21d4d858c4e10f26bfc16702b207fa6bcc56d02fe15da6b5c56d0aee35860bf853c989b00340474bc98b8e103c03183ee978f0ca412d4b898b924e7244dc5c7081e17e23eac32906211f4678c884c8f831b149db459d808608a217cc04d026e008c06c423f847e35ca14ed2bb07b908fe14e8d7905f2365c2df804306361674760823f1b2219fc0b194051aea35fc18c82610b9a01ac11382470fa21f1211fc4df021a08fa2cecd970eba07cc20f853b27d6364417fc4df1e590be61d781c31ea90a760b18f31008616fc11487c30fae1f9414e8d6b23b60c6c6ba831904c20be4180859b0ce619e41238d9100d650146bf42f984360c6c006810d048e36442e083cb0cfe18742d9429d86360d7414e831902c635d214ec2ff05fa1674007829e8023004473442418046035211ec5bd0cee089c18087e50f8508ee0e2823a80231f046f582870636010c2df80111ae63584084823d1ad609046ba831904c2089c3e191db0fca0c042cd86730cf2091c6c8805b00d635fc1d783b30a06100494885a100460aca120c24109da13c46cb82991b3909061438d73047a35ac08485bf00860ef418d83af07620ecc5ec8be9177e0be411c82270f861f34120423d821208f411fc31b075e0ec41d98bd917d208fc5df423d821216fc02184e709da13c46c88d971b3a19fc11e8d7505331bac92e423d86360c6413082270f86476c3f2881b06020bf42ce859b0486091c14e805b00d635fc28183fd09aa117428b8521085e3612008c011047a36cc27684f11d5e477c75b423d802208f414c84ed09d6137c6ef8de3058e375214cc011047a36b427384f105323d447a68f41058f19fc14dc6e90d4d0a6627891df1d2908f66d6831b04ca16fc0218109044e1f2c3d9823b0316049a11dc3af1e49084610187d48023004472082c7281d004672c8dad0022392474a4011821216fc02183bd063608441d783b30cee2f1c44d8227056a2e2411d823d04722f2414c829b00212f1e0849260847f0a742df8043077a084411c823f28ad2e261d783b1076631345e38297171136ae0868daaa3bf0ebc0e28f558e6a0e7a6d5c67909951f067318deb050e07ac0f98dab1af635cc6b081c7008616fc79882290f861f2c3e687b30f81090618d8211075e0ecc12047c182120ef478a8f5523be491c1ae87c11ad5491e1de831b04220ebc1d98bb9047e1e0c04d8d2c8f830c6c10883af07660be41c08bbb0483090411f87c10f06184404d82b2a3bf04240934f55875e2dc45b9838115613cc615a82b7285235aa6d5cdeb050e36ac7344eab86320d32727c61b0c6d36ae1d78e4f1d5636cc5f4835d1b553aae2df8043075e2fa45fc837f070208a43e587b30261393e7278db309e23adc2738eab0cfe13b4a0a8eae9c9f3cc46d584e709e213b47274e578f961ecc0934e5187062dca727cedf1cae393ca0b8e509e931bac3534f3d8dd61aaa6d5cedf1b553cc61ae83af17ce0f3c5f248a18eea1b4c1dc880111412e461c78b909e5b14646184f2585a60e6a724c3af1c913c663da812c9e2b0ebc1d88bd317aa0e0455c4e498e663922785c3b117b122c610388b08f1f1e3c40c4ecd8ba650e268cc59b06010a1e1438d191bd53a7623484b49c930b4c1ce4d4f8586503a68cd41f1ad90c5620a8aca850f0bdc14385bf0b7a3a72143ce691b720c546b68dad1d1e0a1c3648e49285a13c4021831b0422346415a8ecd1135346606b8e83031619d4a129200850f50b414384e709e23be47a4428780860a1c68c82270f961ecc6a7818b0261370600e80d49a9f0ebc1d88ee50619346668c831a850f39241d88359008650b412f8287044e37043e58d4f102e0f6c20984091e623c547854dc19b82089a78ac5d31a493be61d783b1284139261d783b11c913b367418dc189d2042c9304db9875e0ec49cb4d1984c2397218ac3af07624e5c18a43c38d9e1a6a18ac3c3285a0ebc1d883151baa34642728dc09a33010c1de831b04ca36e468c8061082a51a26dcc3af076236e46e0d4211bc536e6a168dd50cea010c18d826510de1f24442869b0d9e05a46dc43158786010c1de831b04ca50b41d783b110de1f2c3e487b3102e22146e084f1114e38446a78169025a3b3408186cf062a19cc34d4dc1875e0ec46e094211b393706021831b04ca21bc3e587b31b823be41d783b1076602a415985a9061d3be6a1683af0762393c72b810b09ce1a0409783151ddf062c772c0170046034a6e0c04306360994437942d075e0ec46e094211e91370618d85c9075e0ec408584e7061e19cc3408dc09c930c3c3408e949b830ef418d82110f86210c43984cb0c2a145ca238f2c878750b477783c31af60c6c2e4826505ee08441d783b107660c349cb830f1d3a040c0118dc10ce616a401f84e9056621bc72487c3108621cc26586150a2e511c7724edf875e0ecc30e94749db7103c90c4ed5811a4a2c2fb4ec19ad651946c24ea38b8e17da726d1df0859388e33f92909c23042c0964d2d875e0ecc6a04d1d844e4d141ec431b9c460ec41d983df0636221c13c827f1cd234b402180371a3934b61d883b3110e09e46f585bf07620ecc2ea825d00b6221c12f827f289a34b2702c6e90c0d) (ReplayFast.packedGroup 6 0x1b34a4a83232952164c2c285830066179c34a85c50f961ecc3f694911e111fb608584e90259179e2e485c700b60c8ca5485c1293a179c71746cda916016a2f3c27524c9171613882268647171c2e493470646170e27884e7292a4b9c7844323a68e171c2e485930b0a161c2e1832325a24b7c713940925de3c22191d3470082164c02d85c70b920c8ca4a86eb0b860f6c40c87cd10221f942cd85c11c5e171496f8ea50d020c4407f801f0bce096c11382750d29171618b83291d4a042418045c38b8e17242e1805a8647171c2e4805b0646170e20a81691a450c8e9a380410bd21a542e385c900b617142e185930b3617042c2858725ca1b342f3832307f638ba191c04107b62054442869d068234042c285790b0e4b4413a8d0d10ee1fb496f8ea506460ca45824d0d84ea160c37c8b149a0316142c38d0d25a234022f4c5930b3617a29a3d32100b517a62f492e507b6179c9a345e98b26166c2f285e927f152be3ca87aea95b00fc096549b838215ba666cea525a2389a02dcccd1a8a016a784c5850b0e38dc9688f0e80b73c242e485c729363334691827300b6164c2f18ddd1b621a548de8035062e089c3e487f7069a17946ef4f098b92171ca4d87530ec2178c78094949a8b048c9534ccd80b650242e394891e1e05846668f091a8a042c2c98587025a1ec440a83e329520f6c25a86ca9e13139c1f194a89a8b351401f86949a8b17242e385e31bba00e40208d8325fe52a202dc5c90b8e17040fd87610676016c66694ad1c5e3c2401f80330d2a351494ec277253952b62e0949c9e13016c66681fb0ec20cec2e385c90b821d4c2f192a7291238bc752929d04be09dc34a8caf256e1bd497383e31e1e139ca54405b83f61d8419d85c90b8e526c2c985c10bc6048c6ee869504de05846918035044e1f2c3cc949d1c5e016c20b8f0880b7023c02d829304b552762c2858707f5348e2c285871a8a4b446914f09a92e3c22a4dc5850b0e3b149688e289b0716142c38d82a7d300d4a2753d18b5218da996c04328f54c860b18db08d2b16142c386949bbf377c990532581520aba990cddd1bdd4ab62c194471cf148561388d2a9d8f1e6c40f4ddf9b62377c02a8e6c9bbf4adc3648db1042a3a4c2c18d71288e377c137946b1d1a160ca2386eb1b3e160c76782ff1d8d377e02185b9044e1f2c3e288170f0e0f642fc94ad28d6111c6ef51d380c24f42614c0551b61108e2c18587084a108c6144de58382160c2b74ddd842a507c6b84dcfa64a49f26e2c6750d3508568ef82151b6251ac7944dbf89663bb26dbc45f293136a61ee932d0191353620a889e848b1724030826b048933ee2dc9214998716e4112475b8b6e1d6a570c6b110e9215e30e82b08eb70f64365c415080e104478494891a991a562e485c70c27379c9688e088a37082c3bd91d3077113f699683d8884f160ca4d949c87831cdc95642159d261d6ca578ddd1b9e330c6f28ddd1b8a02dc0f681f5039208546f28ddd1b8a13ac2258583198d085666684eb0b6a00f49f48815110a20643d188110f0a112c04f83c119f616142bc85830a32146c6ec83cb249236dc10a86770d2a1b2c36688730c26109c43c885715c213f427f840700d20fba570c5850b0e338c2a38ae0999b16142c385c90b8e36a49688dca8d2b19dc34a87150e2e154c6df80c9056a0e92661c44b0b0a160c2c394931bb214649908dcb199a330c1f48ca2a64316142c39320a95f1d6c79454ad8b0a161c2e485c71c624b4478254ab8b6e105413885f8a95316142c385c90b8e529671692d11dc552562c285871c7e4b4478d4f298ea61d84a4a4f23858a4dda6efc5850b0e17242e38e3925a23c4a3add4a500aa3a34791875b1e52377ca53d2e71d0d377e26f8dde9e53112c97380b70eb607b40fa85831de614646ef8cd10aae156466994a715b53c8e97380b71e463ca4774845309be07b40fa8583198e33242a2854719962b64a53c7330399529697380b703da07d42c18ddd1b9e07246ec8519294a2b8c26f8dc5291b0f8ca4654a59b9e37749738dd90a32112c3ad8ddf0b0615646684dab8a3236aaa51c6812943044c189459d8b7e1672921c5830b0e490aa4fc5830e6215caa4ed2ff03da07d42c180552559526e39a856ca93301ac2e683eea40319d496e9200a92f161c25a46ef89ae4a6c00f85a30ddd4ac695886d4a92b058c37a92b6a927160c2c29491a8b2135aa46d2a729171bac95b54898b0a161c7a654878ce218c2a40c789102951ae398946aa8fb11241ee4f5183da07d42c1856f1ea2071aa3cc5a3062151d61ee93450b393c6678c8818a8d7160c2b654698d020c4aa2bc7350ae551368de8376a863160c2c38439002a0f82a12c73d0b1d508644e86d4a82f485ca0f81c8a81316142c19250a7df010c9ed83dca7d3114c1ee52dda5ba1a729dbcfc502514d5e447865ea6430ff400983e09b3f16142c192609b2b13c42738d9f1b2a4b9e33f929aa55b071c2b75261822a135a928c3cb2491491e167822e9b07360c9688d68a42f0b3c9bb51df8b06161c7aac61b086d3d462c187370ad93d3603983fc8e3f1db438f4ae795ce15145714f418e2206241bc43b7a6d20eda798c219042e0a2a796c07d26413c963bf92169d83042433b812d1d6f49441814eafa64a17da692c66b0c62168430c86170dbe)) (q (ReplayFast.packedGroup 6 0x4d241554efd821e04da77bc6e925693b462e785d10ed13aae1308eaa9d7302a405282f09c7f163c9cc84669c730a1406d4e3782fe14e271ac07b07f938c60f781e7039138a600f814727b12a6630b85b29517175c1ff4a8580ee07fa541ca8b150a2a0c24a8cc4950b12ac2488a7a895b12b425584a9093a2a12256c4ad1532127c54144ad895a128466a4e2784e64efa631cc63092a316a231c0e10932118a70cce311c3238a42078e269c3338c470c8fb108163ed2718ce351c5238c47134e359c323eba718ce29082e45fa713ce27231938a62098e289c5b04242cf4e29882a10248ce4e27882e10348c14e199c323efc2038fb69c3310442028fba9bfb0a149854d7b863609941308ed0847f08fc6bd4ddf8636098c6934da183ea07cc6c1d37d062535a610c83c70bbe48f26abc627016a15ac21e4d538c9a16ca69fc0df095e4e8492b48b38ef622ca69cc0b30a5210f268bc04328e9340605482b0999b160c9c74caf915225cc2c54c29807e4802573c67706011fb620392f48fd30b2c06a46138d021a922cfc03f23f2089a094c1291cda30a4091948c884f2b9c57241298646178c2db8407084e529c3f681290b3e09bc3098dfd1ace085401c81950846042c979461384e60c8c20385b7087e178c6ee84230082042c309459f8252529c2138323080e16dc21f85e30b3e37742118041021632bc309c3db10321ed42f38d390fd2345a2cfc129294e109c19185b70bc6167c10a8d231ace184c02194668b3f0c8c20385b70846010408583db10321ed43e682271bfa1fa46b34129884e167c0948d010c26348c094859f294e109c19184070b6e108c020810b07b620643da87cd044e3332691c1611b61340619184070bc6377c657c0370646101c2db84231b41184e19184070b6e178c68b8d21042a00e465741298b3e529c2138323080e16dc21f805b0bc637742f384230082042c1ed881910261ed43cd8787243217e468b86c924ba184c0cb81288b3f1fb421f82730b3e1fb413794a7084e0c8c20385b70bc6359c10a80390846042c1ed88190f6a333609485830316515c6b381971c311fb6a538e6102c636c408587ec995f108ca3d47e9832a04ba213d4a70646101c2f18ddf0646101ca0f84270fd251ac70c47e98b06511c3f48e0a884f160ca23941f195e010419184070b6e108c1ed88190f6a2044421810b087e09bc90a812f0316527c73c8e8d1cc236ac37584271cb532be0208323080e16dc21183db10261e1c40c87cd0f6a2044421805b0bf21b242c19447021604bc113818b1c16527c70c8caf0a3250d492f4caf9c3206646fe459f8bce34aa21fc3230bc6167c10a8db11ad2367c71b843f199a32bc71684071bbd333671f84e525fe38b221fc5e30b3e36c46ee8de70b720c8c0b18e2904de32bc7168407087e51ea657c5e30b3e085497f8d688fdb16dc2118323080e2b2a366d3ed17b1167e21183230d9a38b420385b70b3e2b2a3f4c5830a32111c65146cd88460c8c2c394971c6a102ca188e3108be32b22cfc5850b06042c0848e3724a2389a21fc041008637746f3442784f63332211c4230d9a00fc2dc8427064610fc2cf8d3f081e3bf22cfd2e7007e16e427384071dfa354a21fc42325ce1b342dc83230b0a10fc27381691d9e09bc2cf47e7891a2d7221fc6cd007e16e421383230b0a05a475f826f044e32bc3e287870b72016c2c385f90bea102c32c8dbe8847109c73686cd007e16e4107842702460c8c1df805b0b0a160c2c384f1080e45bc71f83cb2492135c94d8eb90206008c00f85a30ce616a421f8f2f08460c0418b825b04be167e65793e688471fa43f388170b3e108c1ec46cd884e1b343f68d011c0613c47104d01824616142c18d011aae13c48b78d231c7d355e2c285831c5a3bcc691c27527e2135a680c12303f616143b085831a4638b46808ef29a47048c0fd85850ec2160c278916f1c7e34061e5924925364a9c19d85a325391fb6366842725ce3bcc70a8e370fda179c6a247eda5ce13b4a478f448d9b109c27384e309d2380c7168eff1dee179ca478d44884f0f8c19185850b060f9436692ff29221fb46a984e9084e357a3f6c1231eae1fb470a84e9291a38823f6c40f0b723bf2366d493024652343668f5309d23d12366c4ef09c63d2a309cd570b8700cc90c43238646184c2e185b707ca360a2e1c5e30646184c6ee86cd07ca170c6c146cd8646184c1f28d830fda348c20a85e30646184c6ee86cd15951bbe2c285830ddd32be36485148c2716142c38612864732bca4a83231e121fb4691803504e216e42f18f291b621b3427493fa995f1fb469182710bc632bc6d88d01043e058c1498b10995f0c8c7848123195e139ca468d82995f1fb469182710d9a00d4a06432386464b9ca4a43238b0a160c1e59249064638e465784f109ae51646c14caf8fda348c1388035195d38e66cf8db09c5f0e5c39c4d838b0a161ca524d0d822604da680c5e3042a360c6d885850b06161c6cf8f091a024b446148ee309be526c7894d018bc636c46cf8f09042a360c2c192ff1c5a137ca4d8e388d9b042c08486cd1e121a2c1914ccd86520d6243bc2710b72512400694708fdb522473946cd8b0a160c081810b09ba3c2234ac4e90d35179e13b930a864716142c38ccc80b7171c2e4805b02d2348c99085c70b92) (q (ReplayFast.packedGroup 6 0x98c7ce550ba2b642b41358f9c900f0e044034ac7aa162b1a7bdc2611ef5124e2498b4caa1b45047ce841522b5542ea85826b04e2418aa85d09504c642daa84d5091f5a3e942088fa8aa13542420b841522d154268b6841322f108c623a8230aa0f01042789270a9b71a2ca6d53fd89d24ff2a82c4092219540e4ce899912f654061a288b2a9eb437c87084091f09443ea8094f5221210148875501a20644342039120998f151c66354ff82de0842a4ed49d02d553f68a58411081644f2a7dd3b509ad415e2f6865ea0a3415c272905087731de41dc41d38b7e074aa7ccffb0d9e3ff2a7bc7790cb949169229038a9eb102c20890fe99ab33541e78cea911f223c32d531da63a48b2984c77726114c7e3bd931ea9e7224498d40c585720312a4fd2b9293e4a4aa78c1150d1953be4198866a9a3060ca6854ed8456025c14951538892454aa75c61f08d610daa67c7670eca188415994cf015a07fa987c209261d4e56349855727294c3e05e930e98fb126463e54e98436085c16a54e780d6091a64cc7751931539602280d2915f152445754e38c2e18c2a2cc20928b153861058590a9bf225438c54dd85260a2c04a825c81f703ec2c754db823e136a7d1cfa308124522a6cca4f01fe0d1452548078d620d1440353d980d64f6271fc76d1c7d535e331948ea99321b4a5454c794be0e3c51147b987ee01fa0d1c7b90345009600c802501a5511600994449383531ca6489c1093a27423ddc7590ebe1eeaa6ac4071d4532663b58c989747157c5d154cf8162533a1dac7750769100e2eb8402a9a71a0418848078eea201aa68c5770a75533e31082b2a99b175c1fd54cb8d26465aa64c491091626faa63c9db13da12244e454c58ace154c66854bb8ece1d643b28751297552de30f843aa33f467c20491949e8b029c05281fe94673d14a628a32a79f1d9c3b282e705d24f3a906c7670eca52dc7dd920ca98b122c51854c3946e124451954c180ee0ffaa5fc55d169d52f605881fea9774a6412e40d9834e0362649cc93191a122464054b983e20dea8fec139067d05c62a3817123f94c3e2ae930ea96f18841565349803a03ac9a4539b8436086410e939aa96b173c305446781ca124423354b38e6218daa58c4cf0d1952a610484990b21529e2d185a90cad22be2c08fb50dfe22baa52cb7908422dfaa4dcab107022dc2910c7670eb21d943af86452442086c10e949a82930cec19c814904b1527e0c282aea937526c19f419f8aca067aa4ec1430a29526e0f7837aa927086410e8338a923188499248af90b622baa47c5cf0c0d523630b86349aa719446a9492f849601fa48ec3cb078e24bc3e0891c927708741e5868b0b6524e649c893b0b6524d649989350b65147637f81770a39522e33f86a6a60f05fc0e452fd81e207fa5d4c5550aae2ea27ddc0ad055d20e67da88391f751eee29e81ef0a21119e09d8466833f1c6c3dd819e97571a4c5884ba3a5fa4c1a233c3e90d66119a5cdcb9b17462eac2448ba6974712745d1514ba2b6452c203914097372e7c5cd848b17312e8e2488ba2a8fb0f3c22d547b8ad64c8aa3aca5314aa122c52c54678c9212d2a2cc7730b21515e05e8ab2a89312542508ba29e8b12947a2471fa5fa1c7aa1ac55d017a408227fc13b09fd1f3e3e793488a031db42ab930088cf140423354318abe0e3c4065421879e158c80c540d8a7614d40c19290a7f71ddc2c853f98eee16229f6c14b04b94f3e9ba81fe81174f3c04553e780860f729f2c06325163a8a9edcbaf0ab62e929ecc5cd07e54e2e0a6833c9f03010c11341d38086074a3cfc03500863e0207dd1d101f51c76188837683a74f6c47840c5807603143cf8224834b05c49c5871c8347068c0e981a4a77f02f457b53b989e2345a9d4d35500fa195454553a180f2096a9ccc0ab01a94e3e0c4837aa6ab01f412c432f80f20cba3e7c0e726a909162e482450f9e17da9bac1f126ea0bb29c1c07b0a1610029c0c7cf048d1e3e3c787ec865f0cbc12d537586d602c49a440cb8ee6032a403c3b52842201a9aac0a905d94d1e1059346901b4b24917880ca68f1dec98e880ca5174a2c04652b1838a035a26ed3b509b9032e9588590818f032c00180c6a67f01cc9434889913a222299bc1c105f14c0e08b83109ca32e1c7288b70a5eb011406a52f380e60ffa972ceaf07b14a7659d83911549497e02980da95cf0424573524995fa2a7c1c78af2a43f0074157521585ce0ab2900c219243d0c562db8314a3f34f5c9ba43c38b6a0f0a11fc287047d32be2a08cae8bd3010c2f451c984e651228dac5b727cd2f0e24d8bc2a33b081c99b48b7a7ca22da54cc5cf1531368608d8da09a7f082469f4d178b7e345a2e2c5b90b89463601f8226a30700f4a3e47ed8b6e1fb2792c3af1e4945fe2a393b8a2df03ac8da4fbb81ca4e027dac177267d3ec6103935c9def1534981458d8af61632478c5bf11e138f613f8ef699f700d467d4b8984d62e22269c6bd09a50e561ca93829c7308149aa48a7877a229a406c77b101926e60248e38933f0b2c9d4498b8246377247bc583239110fe21f8e3c91e3010c1ec48ed91e223b44cf838111ed23b61c1838f11d923c64c589b9071223c27d7c39d074a05f41bd4d4d8b6e35327a9c5bf09da345a614c4e918513d165a6849916a53ca6290843c9e27) (ReplayFast.packedGroup 6 0x15ec9aa8cd087ab16d42c0857d1b0e10a4413881b103a2044ada40038b6a16042be883f10821e1440d881307d60f6444f920707aa00bc001803d09ca10acae093991b2656c46c08d150b4650e2ae0cd4902c23732790ce970b6a16042be857b0c6e18e430885a90c361964258883f10821e1440d881307d610a490383d51e06373427294051e4156fe2c0857d014618542174db38c6a18dc324877f0e0a1da435e8db2ab7b168431a55bb882256e61ef8e6aa98311dca6055b784de089aacbc04d2b2d56d61f5920707aa1394ad8559f8b0215f4acf55b39b9a50ec6eb537f83824dfaad8cd931ac650146c055af89e204aaad6c1611bc156ae2be8cb2a57713941ed92bb2b5315f42bf86750989569e055802cab4b05846e455a3814a02ac8f143eb8b0215fc1f555a184de4632acfc09f0855567695d959b8afa15fc08584c6ab33018c1f65597837e4c42acac6790601564e00f824f0619015e02b91d8a8eb51d45378ca509323272ac8c3b10d761da2ac7c62b0b65563630e86369b0b02d46c2558580fa5612ac5c5ff0b65090600b8240a36746cc12e5589a5fe01540e45587ab0e28ec0608a22ab0f02f405f8ab0a8af02fca2b55858bbe0ffaabac64b23e655d417755838b421832ac0d37d061d4fde60b957d181508a69fb8228aaff25e44b1957d8d2603faabdc6870d061da2abcc6bd0ed21a1c28852b185a64ac2abbc0e705e155d607382b0aae70a0c11755718baa096aab7c6f325a555b633e867b0ed155ae13e92b4aad31c1c1bd5567a46a1c3c3138378aacb081c1c691c285c3081c1bf91c281cb039417055638d6e1ad42d955618c5a16caaafc78125ae1ad435086f4aabb18f424d865caab709241b282c5051555661aa91c6aaaf0d5c1454ec98eee082425785909d771cdc0e44d759d9235d42278eba8127072405b80108123024c0008090aa4f16ec431867725b9313ea938c4f04de09a482e555587f65334aa9c5db0ed155167688606a2a355143074fa39f464542aa8cf2d05e61954a66554f826a04cc1d992cf03fe05ec9a5554da7ae00b4967807105e5552e2f68b1885eb086417a492f812a24ba82bc77120ad1f6e3ed80fcaa9305040b54e57807e395c1135547a206447c2769036aa8b0a242ea8606aa87168c30355419f16174c303553f97f22dec1bf8be8aa7b2dd45f9838d182d4fe62d194c0a0774fe4883912d09e240eaa9dc4ed220954e62d08632aa6f0264036807309054f7624d93dcaa4f43aca93906caa6b100403b91e2aa6701cc04c5531a20e4494273903aaa5f188c21b552d952a128c540552b8eea4c76105931c825304a474954fd8c0a51ee3c08670826316fc273810b281504ae098800502554ea62e9860aa263042c08491308b9f173c7024b2b832e066c8184aa5954a2cec1c48b2a99371ddc3b68c9a982b13c460a53a79ff60ae4863538ba2123fec2249118a297452ca7e9147080a453a614c5bd18510d9e105836683ab15040ea4c998ee6326290ac621242938a635e8e288b8b00d42e253558e0a51ea647c6c52715134e2ef9354828f051c2694c61872e4e9a628d0eb21be101c8704b25964a31846288c8e98c30d0c1a48c6098a30d1c6284c5da38e2c8a627d0a704c241f2591cb2318ba0d1c1a48c4e990717649d44c5d98ba0d0c64155298cc652d2a93c26521395496229844d2009548e2268443220154865048a0f098227faa8fc61f086d2d1e5a38b4509462cf2a8ec0731515546e202841122e554660389512a03b111c80e54ff8aa21574674479189461e42865c2b9219534762df80431a39405e2749016a87b010ca1e52af8b76010427892e30d3d4916a7f9245255d5446228845322051f9ea8884a30fcd4fe69fc903f09d640ca9fcc4ef09da442a593c345164d1e463bb879127f12c7e2ec825695472c7c1c08aa296472ccc5a483451645224644883b8aa2f3e14875826b213954565c988b3173d3d8659988b316893d6e7b082691eb52c965ab8b35068a2c92a88cb53092e2d32a7bcb3315ea0e2c553545b91224c6a977d0eb21be10547c252d589d60f72448c89129ed49c6051945aa12f4b546c84c158b3a16fc0218c14a10b16ec97750658b76425a822d04320921394822505f84da3dd27b9c10b09ce2b2a7b6c4e524e13da682f8f7d1ee63da41348f6c9efb419413782611ef94196a888fa0a0bf417c139826704da419282fd0af20be09ac84250af84e2098c85755138bb20962a88c2651eed543e01b9270a4ab49542de85bf22154586a8784f109ce4582a87d14909d2450a942c6770d3942369428f95211a3daa942d50f250a4172a87c27104c6429aa82cf9504de3daaa7fd2af09d213c4882508d84e209947ba50618cea1a727b7d0611f5a3dbc1328f78a0c353fc846826b20c153fe1318271216510b6412842c9f173e2c88194ff1f113e2ea8294ff080a3e2aa82d5051f1d53fe206841321fd4f0659f848b16894b169628f8f2242105488152c5a58a104420b8f88a58b3e542099108a16f42dc7ca8f8b080e3e2285bd3c1081e105487f4911967a2d1c2468b3e921b4e2428a4903870253fa480c901093a12a44ee490193b2127c50948e7921a244448188e7258a24027bdcf7b2a1d418e831827304ce42da831d15b04d642b27bdd0631ef63dc2831c26704da418aa87d0ad2106))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce00185cf0866121c281850918d211d4398938c98d31c1400185790ed21cc40f9853892030f7c2e784330e0a15e42bd84871202271c32483cf0906342c8f544338b9e121c505800318d210c421986e9290e10c41e480030af61924480924a8867000c1ef84330c9234c2219c5cf18d210cc1e480030af2121c241850307ee1a8c2d8867d2ada07cc6878d0b0a72139c2bb934b19f931a62438d1123c51f6635580028b9f121c2e78ce523c5173e1e485cf090e1f6426d85030052354c2414a0b8ca20fd424148478c9211d4a478829a36e10442058ee08fb3173c2bd857d1416121c0a18cf509060fd421445cf8b9e000c3ec867f0d0215f42bc857b028633d4ab683b10636341467e8c690632058c68347d9800619fc2bc814319ea55b468784e707be342a2e7c57d0af6121c24091e30c9232ec00185cf0fb2000c33f86810ce620a41ef91f48fb3000c33f86810ce610441ef8ee71d3e211c3ec84451af91f662be857f1dce3bc46be810d099a1f64acf48478afa15fc4cf92ff1dce3bc4725810d099a1f64adf48298afa15fc7958eb51e8e04342668847105256fcacf8e55133e366a214c3c90851060e0c1802c99ab07c423b853c800715f42bd80031b652a4e23e847f0ebe28660fb8510847707c429e4003a9c608ec0018a190c920f2c2bd8edf12024aea50cc57f0af6121c23e85031525000e9c494e3047615ec2438cf11e860f1c00191e324a607c450c82298e0a14f2001d4e304764e2467880030af6192411483df194a47d4289948e845308a424f857b183908a611d87590a7a060c0c394e30c9219349c48cf1090e3d0c1fb83c7271a337c74b857b142600b41ef8cd504523bc42748dc299e3121c2bf857b19e632e4382853d199e07c424f91e30c9233c29c4c57f0af630ec11d9597090e538c2bd8f43078e4e24a718487047654b4acb87591ac2510aacbc4870476538c2bd83cb2b2e140c267847d0c9224046a955978afe15ec61d552d8afe15ec9c6936b0a0630ea9b5c47d08fe1d649b5538d8a6a14dc3ac938ca677062499d54e38af616046154cdf8b0215ec66f8edf28ea08ec2bd8ceb890e27e465a89fb24a6192467554758afa50f62bd8ce8a713494c98ac9c711ba12844ec4ceb99d6127c66452bb899e354a8facf2b08823bea66dd1f52afa336a929c47d23c6140c1fa81f11b3214f28fac693184547ae28487689e871eec23e4d998e121c342d94d118c92538a413c64923c508ee1ef83c91dbe15ec8fa823b1d2e121c73588271e8616042bd8cc50afa334421989d91dbe08ec1e48e970af2121c28184d10a5e133c6648d5323d613ac2418ddb1a2236640f49253262a3552413c5810af633142be8cd113b24aec28184d1099e332441391eb09d601346ed52bb8af63d0e66484e509d63d0a8fad1f5089a114495d92ff1cd54c461699596a5770f7c6be51f584763a2a8f5c4f109de3bd28dbcf17080a3bea790c5bb257508ee11d8edf8afe15ec549cccf19721284549423b8afa15ec11d8db39976364e66884a1152933962be857b19c9356630d8cf9816610f267ac75f08ea1442672c64919ea3344253952c847735642198e970006186c67285270a4208ec27884e51bae3d1c68783c90af215ec67c8d93089e27646c392050c621cb43b48475271133e62bc857b038201342bb93110c5e24048db423b9ab23a5c001861b19ca0f3429083c90af215ec66489f9089e08ec7908d9b1e8e56a46d9884d056a0b443e6859d1c3908ee2bd83af19f23b7c1438d031a0a31d411d835d1a113c861e4861b0a4e15ec4fc8d87199215e49028d8199d6127c65a4d599d2e186c67285210b0215ec91c8d59089e364c2728cde99cb3c846c08ce51ab136067908e97000614846c083df1de213a46e18d0b1df6149c30d83c90af215ec2198901045246da480c901138d46de1e48d87239e14442e9847523d6181a114cd0b00063bec74b8579003200bc0298e010b7a18c46d9872d056a551476886c9045247d2672c5810af646dc6724f219b0214a429385210c36000c74b83df1df63bc42748dc31e42342c1e4857b0a2605740b091dd1a7a11dc4868ee11b0e10344e34f219a160f242c085790af627ac9028d878ba21af42d94d818af6332465a8d6389422a3a6acc5810af63312541ca8328e9345628185211e5216a426a4ca18206502a41fc8252b7d000e1ef8002904f354c23e8483015603b401644298c3616ca001d5bb1cd63a5c2da8003085239dc413844f089a20fc16880ab1942345427884291cee0b440558ca10c363a2cad9804d1ab1345616882b51a2a50f470b4d1585a2186c15a943b287a384a650c5b5257600bc02180411c2e35646d1483f885239dc30d85b51b3220fc6c992bb006e010468a81611ac520fe2908f29004602bc0598cf90af256ac26b84f10a0e358c0ae81fe904f209c021803d1bda0b446b748279d2e16d495d83d910221e141f5857f1ce23a142818ca0885316d4220842905a20b2c41383d91022206cadf8e42904f010c6f644298b6a11046b783d5807a567c41283d880073a5c001844f089a11046b78e770b6a15e41e4861b288e48e49cc8019005e013c02692bb002236cc1ea943b1d150f562bf857b1bae13c467340039d2e16042bd8f21000612c432c86350c2216a430d842901ae49d41ea44298afa) (ReplayFast.packedGroup 6 0x1a4443991a310f619ac2f991a688b34f1c29f88cd041257a44d389a5091e26d40708517084220c422c80bf124a20d6317856c906320c441a883710d6509423253c7abd2269c25a88cd134a123c013801b07924f1c4d695e311e6034ca1a55ed8812268a4dac8cd2bd2269c4da849b134a12dc4d195ed079e26a2af6c3c5220557a632a83c7079203bc24251a1878e0f2432484849f8357a42d786a307960f147e0957f15a13f062d786a3078a0f1c1e581611f8255fc8d08409232d46461e283cb098246441e789daabd7082465755e9abc657a4506854913b557a6af185550a82275aaf3c64908f957963ab890cabc705fc9c855e18ac215245085181881e4602aefc3c5078e0f241db90b7137d24b6317892cabbb16ac31a55db8a86274a8f3c0ef23cd216e2dd885aabb31a1c26a55b3ab662d4aaebd1c51075575610693aeaba7214c17855d1871e504aa0ed41d28254c1e1069306ab9f159456e55cd87064e525a3c4ad168d572e3b4852d2b85572639687250ed1571e16483a4ab8b11a46c855c3aaf6136a969d2d30ce157061c992e89a8335040e355bb8d8a0cf26a0c17d1a8156d6a188aa6ab672aa4a188b588d8b176c3629436ab631c9c6f445cf82de15741c280c10b9d2b8e2a1855d0aaa2b8aad5c561079e462a389c5230e2556a62ad855516c9106e1e7841aab4f1924a8e55978c2e18643b455958aae2d62aacd43114414bf67a292fca743192c9d0552da4f216cc30e82f0a9a320eca5b91e905dd52f633f84da886b03a421a54878d4216caa3acc43094a296aa32c83b23d1515e39a86a887b3113c01e83d8a5c74b8c34e543d8f021f62a13d4d10ae50bce30e82f2a8230b249a953e3891e2d727eccfd9089e420a9eec03d276f16dc2e492e4a7431dfc338532585864c929c6c74f0ebe19c2179c857055a02b41794435886a478a996c5bf26594e2626991c525b6482c96853878082114c27693b707b1100e3248402a6d718741658d00a6af0d1c5ea5315894e4f8a987c14127410c0633b8300a5e34bc40954dcf882a373c6a652f78e1e0dea520d45714814b86311852708794aee23495848873361496d8438a4a712fc48645298a5206ac2b7523f8cfe148426d52098dd249128fac6bb2ab147ae2ac88b2834b154c0d251b78c920fdc241516d8b521aa28b0c3af03d607cc167839b1d760e728a9c1c3282141166a7801090bb04a4ab642dd8b0a0b7241ec5a30c19075e21086ff02ee3ed4822885d03ae20f4232513f8cea042ca13410f821e04dc0a992f6909f42ec867835d21b913de98084f7109e219a832c0e127b9417e2a18421208b163c4b9851e9e8712949874edf8b461aa2447c4af111e495a155c2ab015a52f2764c26104c63e1272ad05f213936ce31f87771d9212bc9ab4da18a4613526c9d161208936062d085a9062605225d5cbab1639336e66d8c189afb536c3e04d65821a5652689c75f2a320cf2688c61b0879343e8b691690816459a685c6030b6534263ab8376847f08fc6b245ad8b5a18da683c7570a2134166829001200a11048014d059a0a4504222913e9a0b113c8a940c78822113c06344fd8b6e4192063c4fd018d340e2d5863099fb168430342f584360bd267ac6bb067533ce9bd81c699e300e40ca80c899d70c645ea4ce5859250a266fc6e90c19332e0238efd0356482263ac14107621da419f83711b4131a61a1823921392cae5958fc903323fb2632cad91996157c66443018b920c6413485f910f6476c3f28247001a0c02505c2c501b5084e109809d0f0527e63358638920316142c38578885b110421688f090b713948c192e120c11c7e3b6871e90a7134c077958487733b2491783b8908f152c454482990b6214a329c3b30ca61da23ecc6450ce1173e102923e8af3174c1fd4183830e060a214c0452b4d000e00185810af629bc66240038852000c37287290fb110ce50c8482885315ec2198829085233aca3a4429886615f42bd8ce90006173c21484330af633242bc86491b0115e633d86810af215ecab6922507620c6ca328d031a0a31d4632835d0632342414c8d068b9f20a4219857b090e211c48089f91aa6494c21885b30d82173c505490187960f241e38f42885310a4423c57d086650f2214c829090e10a49c6850326d510a6414842903e211e42e787570a0a14e2214c829000615ec2438a0b108e19f498a8428908f15e40018829108e121c50584330af627e421448478cfe14e40f781f319ea55b2414c4330afe15ec673480783121c441bb44338af615fc2198c3a88f719fc35441a1a70e0682219c57b0afa10cc65d84330afa15ec6c94433886611ec2e7850508f610cc2e786b90eae07f42bc80032ada07c41e985388b9f07f40fb8579090e1da42e783c707ea15ec98a8d988b9f1444296847c88f71d7c21981f708f61444001867f079619242bd84ad194a19242bd8d531426129c46e44338866173c2438a0b000615e42bd88290a06142442391e3194a27641ef88070dd22404685956d085124062bc84111e8e344c26f87690a4e3d3a403c57b00060f7c6528cd70d5615ec9128c730af2076438288f70ed22b741d88d0b191a317c2088806908f10cc2bd8649095a3292414c0030af6121c23f8483194a0f7c42386e9105110ce2438a0b0006050c480843308fe120c67a867f0851)) (q (ReplayFast.packedGroup 6 0x55fc246459197be4a3c964448d93f6156c37d8719115621b46fd448b834222544ac81d712d9118e3e0851485c322540d089d313b625640ebc6fb041657320eac4571052211a0d1c53f2bc657820d0c0fb034223e450181a30ada3f044e741a381f6068447c83c707920f2caf28d60834303ec0d086fb071207540d083890df603ec0c582e10aea11842d786a3112a068c0d08389112a1dac4fd82051745068e3b583c507920f2c34991a9235e465c38d844909ce068c45541a181f60b8450886ff03ae0682230c4610ace158c501446193c615944e942e181f60f1c1e588e283af0e044ac41a182de03ec44a81d503ae27ec50d88df0ac61dac34981a083af05bc3b982051e862e8c47241d5912a276c4f189d3040a4e5207dc0fb079623dc475895f112a07544ac838101f608a40b6896d1e8623120eac77512b103ee44a81d703aa283407d862f126103ee4eb877311b6129410484630b22252443880fb10020b820eac1d708c207544ac4463894a0824a2c80bf12e9075624592c910ca21642468fb508c657a40ea894506ce24b20eac89503aa18bc28d8c6b068a0dfc48e448d891622541e383cb13a607544ea87c112fe0d14406862f06fe24a2245c5412bb5118e44a89e503aa26041a2862f101a0dfc495446183ae25644ed8461090e22543ba85af0b56169446f894b0c5e4d8449a4461912a1dd44fd85490b5e16ac2d2869113da3ed442f88010c5e24d417088de88af130427f43a98c7a18fc4c095e9127d075e22b83a9112a0f1c1e581d713a6276c4ef890513ae234c0ea857b0a821bfc92b88af13a9075e44a83c707920f2c0eb893908c227fc50a8a0f03aa282425e8a9288c3075c49c95e908ae0ea444a848b0afa1bfc23084631356237c3a584a71116415c4e444618dfe15f4af48457075222541e383c90a86128c2c4886d08c221e431d84bd08f9118635786b1127e4704230448b93ee28344a488db0aaa128c31f894283af115c24580fb117618f424681d713ee283446d8555128708249bc448b88ae250c0eb89f7141a283c2aa848b04164de245dca15141e253424588ba915f1f044328ae112fd075e45785430916075a457c3a9112a118c45789fa92871d0c31e8a15141e082c245817720bd24e622b83a9112a27944f689f113d227442bd81d50946150437f89810b121ac443688790c7e250ca8080fa91c757947c0489592b2238c50b89e1094a28042aa82090b1621ac4f9894f1272287c3b687a710ce22541e283c907963ec45ef899d267615b49b4493993e6253c4718fb30b5616bc2d28939142e27842528a010aaa08242c5886b111625643bd93151d5527ce50b80fb0ef657a44f988e31f6616ac2d785a5127227842528a010aaa08242c5886b11161e9c1e283c9079655740808c6b143a02dc1db862f143e15b41c18daa9f67285c4f084a514021554104858b10d61e9c05f935d129e57a408089f29f030f241e5853d1af214d232ec4af0cb93bde7d98fb9080e3f0a755c62f143926fe42193fe919f233c25289be8953124425489f09c7f101c8194dfba59225626d5d33b1339271685d906d05723faa4ddc76d2aca48bca5449b7869250c2231c3c707961abc35884629297038406f894a936b16ac31b4981878e0f2c4c087c113cd11861e383cb08c124fe1e383cb127e1f044a349b1a9be219a4d6c7790cbd26ae31e863f129727b4af4894a91e7038406f88f29353237c05e89da934f027c224803b0b7e0ae430a83dd1bf62042108c0bb042107d60fa8768853b010c2df8447053a36aa4d2c5bf1f01268e35d8338931f05f41b944cd8afe15f4266498d8d923aaa4bec5bf27dd25ceae8941c82e31db40b849258b7e0892482c63f0c7a23ce4a095e913a117362e694e6919b0d1407f48c78d22274222cc53f0abe151422c48bd8c5e0aba45dc543107108a61e483cb045120de05f947c90630f141e483b68d230f1c1e495e68c83157c102876d1dee25cc98045cf8b5e00ac1888c608b970cc412d446587920f2c4c7933b1389118e4c387c1140d118646387c111b1116645e95e311b5115e22b8a170eee287222bc7710ee628521ddc3c90796378a09dd0b91fd20ae483540fb81f6192c4da40fb93622334af489a7134a123c1e483cb04124f1c29f8459135a4cec4c6813b13761db437d858f10ce225407d89b713521a4c38c40fb81f657a44d383bb08c223344d2848f136a008400d83c708ae18144d184b5120a02640448fb688af26d43c095e907a312d433843bba78e14fc46695e9134e26942478209027626ec3b6858f10ca0f2c1e48459135a4cec4c680e10b0238fc9f083bb13560fa44d143bb8776144c4db43bb878e0f2c35886af12fa1f044d5413b87960f2422c89ad267626341d48583278e14fc46682092bd2269c4d2848f136a03842c083b30efe23dc38288f30ed205bc09d89b70ee6173c31789248277564435c897d135604ec9ad40fba78e14fc46682092bd2269c4d2848f01c203ec39e8465106e4d6207dc8cd2bd2269c4d2848f278e14fc070820910620eec22b858f01f6219441b95ed08c50eeeaf489a7119a03844d2848f04124f1c29f883108b226b44da88bb07920f2c05e88f326aa35844dd89a90dee1db42c7886510ce20dc44a846308ca172c320865907760f241e584550e320f3c1e884e50d26) (ReplayFast.packedGroup 6 0x1c14254c6e10ed10f2e1e581f1005216c4289846708ae1c14948853c88cf087410d871106f5115e474802511da0e7c461895d017a3fb21e5c6490f0207f42c3846d07961b7c33843cb88da10c438487050e220e7c1dcc01b0c921e0433886372b160094a7440278a7a14dc3828576803725b44ac820b0036009c46283b912d90f1e2dd83da878b082407dc4af26c500ae207913c803700ac4ad801b004e03ec1e283c706ae53d2015c97101f605a44ad801b004e0f141e3860518a1008637990b68037256c00d80210132115c01585a504b6119c1e580fa88cf006c0108099004e0f141e394f488af245445f890708ae121c24a86911215115e22b891288b3190c233445792b2009c14f43cb80361bcc1e4c23321190d7e2aa88b2853f1dec98e42299f36101c7d041a3881210548a7402b8452256c0d180fb23ea0a7c966864b0d760d549658237004e16bc01583c507960c4c1af8d9312c5068e07d835502c2068c8fa829f259a192c35d92cb046e0f1c01385af00560f14189835f1f46258c27290de86bf03ec2d786e902523c94354429f92b6009c1e383c501f618141aa8c508453273414f80fb06aa0f1c1e587c10452009c07d83c5078e0f2c0b089ff2a42364c8a691430dd2101c8af422981f64b2c2d7802b07920f2c114429f81f64b2c1aa83c707961f042d7802b079227340d1952104534cec18941a3804e0f141e383cb229a450c2048f9e81431acc22b402792da256c1e283c7004e068c7c54027814257a401380fb078a0f2c0b082290bc61ba492289ff11ae36cc4a2422992b60f141e3910f0347009c25e40a192b21dec01380fb0a26256c1e283c709525384435888b014228244f3863d0cbe178c25d910e814303ec4ad83c5078e0f2c05089e503463e2c88781612411068e01384ba8143256c01384a9078e0fa4259910c804f03ec1e5851312b60f141e380270d223e2c88781610dd249144fd89e513ea0fa4248910c804f121c07d895912b60f141e384b52bd246840f882290ef6538443587a7004e235c4a2880f0102022485b8605121d009e24380fb12b612d4af48959234203740f882290ef6538443587a70142117428983c5078e009c46c8947101e02041e040a192b2256c07d83c5078e234c4a0880f0102022485b86051211009e4ac877b29c22194105931f0af6068c15a83a712b6009c2d583c5078e0f241e583cf0aaa43fc8809105220e13ec260878b014242fc159933b10690286050861506be0a7c3c6842e845303ec1e5851312b2256c1e283c9140e27ec4ed88df079e081c88284c1141a4cec9c882290a7a266429f8a1b0dee0e0c93d43c18cd642da0d1c96d2bba0f040d1891887832564105895b263e121c248849d118d068e0d1895907160dfc1e0834311fd0f064aa83c107960f2499d83af034603ec289895112ca23ac4b491f5028232fc106817d259a0b940ff896309823a1a1e0c91912f22564105895b071a4c7c63584ab08b1068e4da88c512b603ec01383c500360f1c06a81a30d6205940b095dd0c0a443c25a91a103e208a41e046b192b603ec1e283c72bba181485b41a381f616ac0d186b10c0a18d20d1c01b004e03541e283c901020edc4ac820712b6276c47981a325124f12358c01b004e0354aef46af8f02181437a45cfa0ee46d4881448b9d923952232c7f50f89118e3ac87388777474440743a98d760cf20d1c4ab119d06863b6930082db00dca3740fb92be03ec0b684870d22270207dc0fb0346258c07d85af0d4e06820d1c3c5079244020d0c3c9079644541e484e5223503ee4b180fb0a7e06841dd81a281f7258c07d83c907960ea428b933b1332118c24583cf08c9122e1e580fb11ee22543b9858910ce20cc245862f02d9122e1e583c9267623bc49080c108b5118e1e583a9078e238a1d4c96301f622542d783c50752122c2328463079e1a8c2b694cb1421122e0b683a92bd2258c07d80270b56122c4cc89c9079e1abc2e7856f117a32fa2e7c9c9078e009c1e2801b0796464450387c10b9e23d406989a928411abe4b188950b5e0f14351856d2996286a245c16d075246840f880dd078e03ec44a802700360f2c3b9858910d61e9c231856d121a14543ab87c1136a20c405b80d309162324246c20901f9122e2d7802b07261c72231c16d234207c41e395e90b5e00ac01385ab0796122c383862f055e0dec231831089170f1c07d83cb0a2a1f04a81895887530ea44b044618d620d1436943a9884225a20b6c16d12e1068e2308561034623e20ced155201105b64b180fb0b5e0ea4681816d077626542a486a70e3105b629f83a912c603ec44a83c507961cc4922816d0ade1abc4ac899909160d1428d416d824622543b880fb079623dc114899911de05b4251819d017a23221d4c3a9091a340c3988d03091a0c5c1e583c92676258c2d783c5248a15bc8df8c60891b258c2d786a707960f2499d871a87530f2c1e4933b12c60ea424686ff0e37068438cc3c5079644b489284e5220d1bfe1e28963079649141e4933b0056006c09b86af92c60f141e483cb038225a42609105222a11247fb448d8b5e1a9a1d4c3a907960f2499d8963078e12343e08a050a921e44503448d8752260c2a48791130d122e1e383cb13261f044bd42e18eae1ce20d0c5550a92283207dc48b05c222540d0876b01f6))) (q (q (ReplayFast.packedGroup 6 0x42c265436d86da0e7a06cc0a701b1244e3af87510de917f61cc81ce8bf717f42c985fa8e3b175caa940a18e3a028200dc01b2879243e00d952c9217006ca43490980364e4a483c01b1a1510a600d8428920b006cab048ff8036366247cc01b1b0d060e00d818291eb006c67947d980361f62479c01b2a9923be00d937a91db006caaf48eb8036558a473c01b2a9d239600d933c91c7006cac548e18036563a46fc01b1805237600d8d5291b7006c91048d980362a6246bc01b23f1235600d934a91a7006c93c48d180364eaa45ac01b1169233e00d92d68c8b006c32248cb803646c2464c01b2401231e00d924e918b006c92541d180360742460c01b247922fe00d91cc917b006c8e548bb8036473a016c01b005916ce00d85b2887347a421c951f2aed22c60b48c4e915f47c41cf48ad8636386c1348df48b231d6433841f583e607d218fc76f0b210816102831e853b137c14e48ab8c7e26b2454d41f22c1217618d885c87ab11241ea48958b7256da43cc0eb125d0b6616c8f7c85b74f3c16d487580862492438c6871b41217e6ef8dea908f03b48db44fd8b7e13f241ac5b92b4120c63bd8c9a886b193421a482980063742407c0031cfd1f7e0018eea8f57000c6a5479180063cea3c5c0031e711c660018e328b5b000c753449b80063b2a24bc0031c19122e0018d8c875b000c78e43ab80063cca1b1c0031e0d0d8600d82d705ea4b3a18fc76d17450b6e310920c85b309b485741a58ac653fa0bbc48b20ba41b41338f6a81f70bd410d85ad0f224e142d680fb1266249c4608209094a4c7c49140fb834a18bc07d413982ee1f7a07dc217043604e416a85ad05ea086485e909f05b603ec47088cb11a20b64a2d84a311b90b6610588dc81f703ec1048207135d03ee10c85ad213e086c85e84971cca02dc07d82d90eee1de44d742d98b5a277497f89fd13960f3c87740fb85ea0b643c8836305b60d842d683ad063e03ec4d989890756284a07dc2f501f61eac25389d8827316b424b87190f220bd41d6821d0432086c46089371246037c31f82070ef24c6c85e909f1cca200c1b083630f160c7c43a81390936246a38cc7910b5a0bd410d93848b5b1c643c8895706fe16b448b48019fca0adc7ea47dd894e02fc3d54791843a086c0d292b912a51c6610e821b034a4ae44a987dd05ea0dfc4b588c3122e25bc38c8790878b1ddc1e247dd9366232c4d7820905ea18fc25793088f23082ca7480b701f51d2e2d3860a8e331ddc4b745ad8c5e06921d5c57b05ea0eb410e82190ef632a4405880303c60eac43a44678c7e1ddc92c87dd0cb906960d282b50b59069648b895712ee53a40d28719016e0bd44a988c312ba037c45884a512d506963b794e9016e1d2c4748203034a259c2338953115a25723a5c38f11d1125e10e90d087571ab48fe4321807a506a17ac2f5127a1d2c3c884b885eb24f419082f5092e0eac24c879111c10bd646189570642082498f82f5043a086c31ed0d506ba430a17ac93d06420bd410e821904364f5c91882ed0eb252e44cd43ab8e96086410d923113dd0bd6104931f0e960df417a89910756247ca7480b717850eae5e1821704360aec15e9068864324f43a589eb0f22284c31e8581043a086410d93d705da237424b875f0eb203740f8939b06f626144cb89af0756087410c821b0ef2081c86a90c321460d8418fc363063e0c8493947918432086c918478daad20e6a24dc6ad067d125e49e874b0936125c46e449b927a1d2c257849b13d5125e24b88d485eb087410d837306ea07c43ac82f48e9703bc32a82f48e3b20a445441d58d66075238dd0cb201d069610b821b05aa02dc0d24719843a086c1c9898e8e1f142420044678312119a1ddc3bb27891bfe204803706321734a3687d28dbf140c79646b1808216ec9f946918db21b943b4465f8cca19b4ab646418d8a471a2d7c5bf0b6e41f222bc6b70bc100860f481f10392072c067839c8033006407680e908ae121c238802100360d04320934b0b5d19064e389bd13420d7c4e145af868230445f981e903e24d1c459837d0a7e072a254cc1111662fca010c3df0041012e0258098804305a401044578c920ee63c086f30ce100960129523222e11048834025a226447c22391028033144c00d86490f0203bc1aa80ed06ae09540fe8587077216bc238846d0de6006422b84a90ae61b843b485e124521c2c31b958f07be00941db44a98dc23c9222bc0190b5e121c1dc86490b0e0d043708f251582307432088b323d6319200cc6490f0207f42c384a90036161c0fe83550f021924ac086f30b5e11c41dc80ef01da0d5c12a80e903ee07c43ab85e108ae1c040b195d90242197c00c92d68cbf006c0b4802d042e423447344578b0e07f41aa86490de616bc23883b901de03b41ab82550ae6115c32f4641991632445678c870c82322232fc01b0eae17843c095970b6655b40b4816307be42dc81d8c0a8c87006c385870f2b1515962a685650ab233da2d8cb2b258d16be1dc864901da03a40fe85870b561b7c2ff840108fa188c21e45ab8c9251ea27dc38918090f2e8079177032e412a1dcc01b079613ec2d587570e1a1c24ac586370e220e7c1aa83570772006c32480ef01da095423885e12b1d16ae324878103fa161c25445a5840a080c1008a6a89f719243c081fd0b0e) (ReplayFast.packedGroup 6 0x10860fd8215001e16142c389a50f96205c210840508223d34749842d129e481c78d442d8b0e16140078f4d03f60854202858308823d5478244218b0e160c49b8e8d1eaa08540fd932d1a3a13c4220946b1e5d07ee740842d042a07ec74994970d9507ee2c28515042a0f34007842102c207ec25f84b309ce525c4c141fb801e10840b086c90b0a160c0fd84d50ce61244259d4971ba5124610a9507292e3cfa0fdc215126e3a342c18f4b1bb216ec957804109e21c540fd92f08843085400786e91d2616dc0b084b287d301c413f9326842b08541f1800e842b0fa410a85871812160c6078421180d0fa68ef8ee8842b003ca448ee312f625dc77f80810b0e05a475f84910bc608541f48599083a208c435934f17ed166600794891dc605a410a83e912f6161c2558a54842b25dc77f8ebf0922003ca448ee3042a25ea248c7530ec23c0474942158b0e16146138491001e02042f1841d104621ac9a78bfa83db168c305408398b608e45e8400f9a5607b44bb800f010609b401a83410ea616143b085150d921bd4953890100aa25bc2de82270f9222143fb834d062e020c2de800f06824a9c49b8e8d0b0615b42b7871502661a5c3398311129907b6007834103da015495341ed92ee003c041826d006a08544d287cb0f3207b490c899683db003c041826d265a160c49b8e8d0ada1c540f684f1134a1f2c3cc85bf006a264490c8f091b3e1bbc6e542158b0624dc746856d0e2a25dc007808304da00d477f89330b7a089c3e587c90f32221434b86cf1d26240490c8ee283f7062c2b841ed8cea23a2041c00f068207ec0f68993042a1b244ac8d211b4a26640418e9312021ba402a8e091c42380c4ad84e50812543a10ac9590ec2085474989010b3236946cf890c8b33003c1a08d44842b003c1a081fb03da05ac041c9590bc6048c10a85991acd003e4c59321001e048c4c0400f9a56003c97f898b12b2020c749893f292e3bb47078043082a09c4a2785c48b3324dc6f28e8c8107161c2cc80831c1d166697f85870b32020c7764599920216642048e728b3316fc0b184b3a92e374c7b98f3525ce502479f89891d5110b62c380838cd612ca007d2ad090e1d943a98587001e19c453a400fa5fe39b469589011ce625644ce8def0826110447888190f9a167415a87b510221e1468e80830b7e00dc49b8e8d08be0fbc2cc842d001e026c9bf8db1025a26142788e98933b1104480899d08be39ca4cec58714f5266e3e287871d45266670a8d9f1b49265ea4a8eff132b16fc4c8498b83da07ec4c58993824605aa4c5c9591bf234d42c2898b0a29264601a826323a5262e6de8d9f1d9e00d4364898b0dd2240402a8ed71d8a3afc33a84091ed9262e01a8e93042a016c1388d7728a64bfc20a8ebe931316ec6ae49839ba63cfc79a90851dd9258e2dd8aca878719dc18c8ae723c20f0a4acc98312c61d844c4805304664adc35789589313258c95349839306253c749498392c6178c4c592a692c7260c4b1828304be377474985b7008234ac49f8415130a3a642788987a8c20f1a4c2d2e71ee63a1a4c1c3e51cd9258e4b192ab130324dc7a88e8c92ff168c353497b8b0a161c61583e918751e3e3c785cc92f3486c4ba4977926e51ac7464975806a0184131808e92e3013c16191d892df357c77f84091e3525b637493a492d71a0435449698212255a4b3c3191ac925662c384bb12b125962ea860a92c724644c54961832e4e1a4afc04125e10f5e020812f1f8a0f5a4aec5bd2509256e33a86771c2a50246f9495994ea3a024abd20700823c624aac2651bdd254e4d285bf268a4f9a4a8c34918cd253e37492b6929b19cc33a867725363ab24a5c5570a822eca3d3c86b0f4e12324a1ca8d0aae2a5a49bc937128630724a4cb590a8a2d424a3c04501aa251600e8098928724dc4a185411831250e49b8583183525062a38adf0a8a2b6a2a3c5470abe334a49ec93d0ab2331a49ecadb0a822b6249cc5a90c6924de8ef89390b0e24dc22184471b7e477c49b89390b0e12cc2258443127924e649c87650ea6525c338493f80c2018c1914939927e161c2c18939086e250497f8ee9089a19ac78f49419b1219ac2288f1e927f111c22584430b0e24fc25a8eec927f161c97f84b51b1d24e6a4b89390886112c2238eed127b4bfc6c749398c3624dea4b8f1f08a2362422692ff1dd124d60098dc0926719d433b8ef328123a82498c6b70d6a2382497c4db0cfe1c0439c48ad8fb2180447046b39af622b227fc6b309fd24ae0b48c50922f4e948fa91bc8993042c27384c891d316fc02184e525c5230e0c487111e820ddc0ef922326751de6461877912ae23a43bd896a91d3245c17a80df01f60df44b5895d094a4d323bcc92b12ee18bc4b780fb12ae0e64474877912b924ae46180fb06fa25ac4ae892b12ad24b605d93a2925712942ad8c488ef31de407d837d05ea129c05e919c92534fa467d48918c7e2242493c73301f51f8ea6487e2812707cc0f5809280f701ec5424925817a48da3d2c1890e224f2c26c83768e7b02ec999462791de07220efc0b50c4e0aba07ec0e1040e02fc9a6842101fa1cf40ef87a492470dfc9954921841a4aa40e3491f81da00b248ec38b1891246e26984812b091fa605487e892330a0c9264001800200340964915808609b4a2789a48997)) (q (ReplayFast.packedGroup 6 0x411a54cc71d07fd2a5e36186bf0b652a4e47f853b830614ea373c62302e11b6e36d86e702e12a3602287e8950f0bcc1774a858d861afc53dc61d0b650dae1b58a6f8162215a535c36b02512986393872f02e11b8637086f102e127be4f78a611f4e10147d24a61881a104c8b34a55815a03c250fce691a6e105476e4a1d9a1e546c8bc840722e1286e96e812e942f00dc2db93e4941b18dc38085b2881728347d6840b1f5128365069173081a45e2506ca0d0817102c20b8fa6942b23ac37a4a13818202fc5124a1181762b32507c15302ba04a2506c40f22e10c0636785b50601282e473886b0c6d172e2ee85ca941308dc18d84910666281e47385b2940b009c2b748f3803e23ca501c1f103d2072a500c7570e9a1bd24f3ca0113ce2b32500c38d07162b5a4ffc1bb035e04a24fec4b3244a15b24fdc50325a127de94e838b071a2aba4fac9cd0c6d27ce10691dc939b1dfc32f8721139927c618585b293df45c47d4840922d127b630389eb91d608524f4c7290d95014602880d493af03ec4eb49e787223212285c50b07f927962db92e487b316dc75783d893c7005c4ce49e186a2512a4efc0610b923b524eed4a711b1276e33189c893af23441bc49d5ab7a181a4e9c3ef04b9274638180d4939f1e0438388eb02e207fc32388ec939b0fbc2d949cb82ca055c09449c981f61804334842b0b65271e4778128919b2dbc4668b729383060c29c49ab8e4e13724c9d0771fea0af487a498b935653642558a8713260d144c5453591fe14d24dec319157126d6a1f822087530ea419e85d10c0d26ce3ae853a935f16f48c649ad99020d1462d49ab992653644668c62935341cc86082b91fe126867fa90770572430a4cec491062126668e391f50ba218324cbc53103e9264e530849918ad262e63e8a68930b23fc29d406991fe01a24c1c3af0c8605c24c0c185030200b24b3c64929691256a61849509562d720adc04d029e056c381896701a6069c03744459fde440c222910092f7443ca8e92c492ef0e2c602496f83d24d02386c3b1028204a2218c5d3270508ee218870d047612124b3c7790e06013446a80d292b716fc9f3495980f201d40944955823e1a2c3ea494f882a09c4996494d880a262249fc06304e6103c49f49418b6a475a49fc033011d0dbe1b78128926f16fc96f486389e2218c7e283c69267320cae984d29203069c094408387660ec4041831a91e323c4480905909d6413a480c4df09c2414a478d05120b519f605881288cdf41fc89782711f2d199e35188f10cf619f4333866f02e123c6aa186a280f72c1407f83451611002e005807a8e3b002c38e465f8016197a348c00b0d2123a600592fc91cf002cacb48c98016572a463c00b2b8522de00595d490d7002cae4410f8016043a420c00b23d9208e0058d7e8557002c15546538016194a409c00b18e91f9e0058cca8ed3002ca7d4765801655e23b0c00b1b051d6e00595448ea7002c473470380163d12377c00b2af51b2e005956c8d3b002caaa4599801646ca2c3c00b2609161600595908b07002c77e44dd80163b42259c00b1e4912c60058d248923002c9be443f80164eba216c00b276910ae005931680df002c03744238016483a210c00b0e050fbe005929887af002c45b43238016232210ac00b118d07fe005920483f7002c914418d801647ba0b8c00b0ed104a600581fe820f389ca824069801655ec26e4065801601ec1ff405ba7662502007c107031a04ba005c00b1a46003a005c0650016107c02d843e8017085402d8587001e002c99f842d03f601947978f1b0882117c64e4065929e002a02dc05b00d2019472d40698b0a160c9288e8680cb0854216898880b708542dd805a8017477c005405b885a3dca005c1fb090e08540208e930b321d6c40c87a30842097c0078e7900164aac95f8d71056a0b3c04f8cf11ccd002e2488e930842255467f81fb090e08540208e930b321d6c4098841102a2214408881b0f0a16dc02d8421085a0c8c094842308be38841f7895b0016003403480652a0e1a7421583d70bde05c4258449183f6121c10a80411d2616643ad88190f6a20443c2805b084210b413283230846117c00083ee887f160c2c38f551e5d10862168215008207ec24389371d1a160c21f84211d2616dc3ad83d907b611046ca84f10ada490c3988f2e884310fc210842d042a124490384b30d951246248800e887f166421f44918dde0a1424846ef83f6085422085830b0e3d54705459983f6161c537449183f6161c9e0443f885a166421f84b30ddd10fe248859910261e1c40887e5084210b410a8e9300b616dc2fb8def0d92003c49b8e8d0ea60a0413b8e991cc210fc39892e70c263a1c4b38e5a8ea7161c3f381fa8923204c3c3842d042a1244749805b24f912462cc800f09221bbc1428b568ddf1084365c94f1c4112462cc842109221ba47104491801e10b42484599885a1b2c25986cb0b3239cc408842d08421e140fd800f0b06161c7aa8e0b08be36dc6f3827f16991b2e216842110261e1c2cc8e73042a3a4c02d927d0d9e37bc408881b001e01240fd85830b0e3d5473c8e6108be0a049388a0b1c891666a44800e8967003c248c285167910b610a804103f6003c2c285830b0e1014208842d1e9a3a4c4a78f1b09e2481c4b488191d4a1ed49288e111e1d) (q (ReplayFast.packedGroup 6 0x121c22149dd9576526a431c66313b91dd60208862801f00e400745478aba151a230c77508c11ac627886b092134f5c4844e4589e2549a465c779119519367228e5c84c3098472e423b8c9a08ea691c043277922a690b88a890f304fc43c436b85920daa676c6290ef216ca1f7c23707dd1dde274913e8cbb1ddc32e421187160842063c5b7018d0916135824491bf087446f4c95a05e437c8368c1521d931a624084d298a7409c81582b91f9127c65198b5292a32b7c6768ae4888b348c222911308923fd20c0c18113e10d1e4a88c53068e32521ddc4ab0775101620290e498b32f3c63f8c6918b139ce02280d3128b00544a24e6d8a422432562cc4717fe0e3c5624ddda1e2377487a48bf8676524c45f4e6799060e7a730c0fb11aa30da19bcd0304320cda22ac45529de163a644c443234a4084224918a8887110c6444e5b961a0d245fa4b5d89c62d748c94d0b8f0208743318d0a9c433f6484048e5a9262392228cdbd1c4211448004b6399da2bb42b08ae4964f2d8c5938b3693e303ec4f883789cab33e40944e4d823604a2722c31b04ce349a130c31b04c237aa4f1c9e3046538fe5538b4b071e2cca719c7810de9389e87290df089e3faa710cdbd228933b62b1856719d9020e0418b4493e30a9c4f883768a5714ac2b944fb89f62f8a70dc6ef0a693856379835896af02c41594ad195a22d5c95e88f095bf4ec456f4e11957e2fcc1c78c16954b25cc552442d885a231a56fcc650aae156456f4de58eda26c42c74c899bca461c64448cf8efe233c46082dc939b18147088f31139a383a708c77f124e19c24e6c23706361dfc31489cd1429249e3238913124e23b2707c28b17de0a42548ca9102e134d61d8877f1a692e865c38ba116e5383600b8c86840b0e241024e0b8bee4dc443a4e098c962c7a12cc95904b1380e8378d1721dd2eb65d48bac9bf7148c2b64405a1be10148704df9887e215a5c5c389171537d636586a690271c3454b881286930d2407f4b9187022e425d0c38f15612ace5d0838f156537ce6f98fad04ce42ca6f9c27304d23de2063c03d018d1e363c683a49bdf134cadd4257846e095c1f7c31b07dd2ebe38e8c2a956b2ad44a58bae97532ea49ed4de78a962ec26f2d18b230e40626efd0bf082a3dfa4f5c9eb0c19028e85e90ef21ea427c87880a321e5377622f90f29bb3060c29b49b383e626ca564d08b1f5609c48be4abd957a0e345644385870a2af255dc37f07162aea6e9c379030226741ba423f847e004267cc18319f137460118d90990f0c447d7444388a2110c226901295c7321c9958cc88a9b24f46688cc90a9a2b7249ecae31279372e86682b921252ab66e58b5316c2158c5564dcb9b962aa42aa8aaa9b971564a5f49038eea240a083c10727753706229844f1e6d08e659e8239179936fe0208fc68d831b042f04dbdaa4a456422790089b6f192ca8c4db3a1be438c87490cf21ce0a748364db19ffa36ae83f82b921913696ad98b349b4305a44e24d9f91d6260a6ccd077214609848724d95875e04a26c7cfef20e20ae485f4c558a265332045c03501152bae2a08aea93bf54344ef84170826451a4efcf9908223e82132c0430b9209944f2461584d6277a220c033227d028e22086150146117c7268db6847308e462a4d899b122cf26c6c6250559362663d834323ea31526c3cc1d0a362fd26c1cb3326562d126bfcb33053e2d1222ccb13160a2bfc58b8459161d35ee00e825496772dac9958b3a8a17002c285812886df0ec40a6836f241514c60f785110a62136a03dc07b01fe0d249ab4d77994a32ac569855f194a312463d4d71a1f63e1c20a90ee9acf43ec7c3826b213d0e461c894129abf41bc87d82711f0d31b62e886c687230e2c1c8838518d935767348d27082a3a3a03fc07f11dd354e83e9073080e41c24bbc39112ed352e72082b71bd5351683682b72175200683b82b721851ffe3ff8801057a0aec8334805856a50a44024d358c5223045fb4d2b8e4e186431b4d25a07a38fc81a4ca399462f346528c7b06ce31ba402ce41100a35b24e9c23706360974ad889d29a47111422784411fe5348602090269a1f1804331866b0ef216cc541861b23c5342e24888e29a072a5c19d4cff952e4ce2679d5731372508a665c161199533c647f82dc99a7011404c4c9ba552552464d495789e2255a287c50f02e1332e0b182889357326c1444771ab0618344d586368dab1dc436a4cc791a20dea64ec0a7141d326e2ea85989927239c31a4c918c0e54e439787270eb5036602680d880d301a40b84b2b875e05c40fdc1fb165529ae53582aa99171dfc63381709913110480f463391ce18ca641c711271d31f632f86a898eb1b2c352470f8e1e239a633c71d08021af44674c63a4163cb262dc6ef2521315e54c95b107fd16463a685909857002c200436992b2095219fc75706d20cfa613c3ef0b31300e314877f0e4e2fde54b817097bf0ecc17782f100ea2e8a5e8c07504b523ce00e88f297872ccc5a595b516892ece1eb8c4e97470fbc12d4b5d89da23c25abc8f109e22b425a6c1e903e2505a595c70b0b6523ce00988f295230b7436085b29287250c2a0854515212b9e47f94b095c3139c278902495b71bbc567c42d25212b2e7e68fd309ca3f4255ccab909da13bc8a44ab9a28a13c48b14aaf89d6) (ReplayFast.packedGroup 6 0x3f8e2848ad89f6f43d47c3841321dd3b567f690f501ee3e1a3baced5205e437c8768775219d33ae87a90a321aa25cc675499981b20b4411a80d8932b26544cc860d0ba63eda4cac99501b23db4117862f059e49344908ab921b9265695580d9851203644ca8f998ef2471c35f85d111c1389e54b91c692f305dc76a906d21be3e1484e897910e9036606c828902ee1de47138e5b00f611147cc91c69c4f389c7b68a3081b30a2406b820d1fc6054c06c804d01aa0294381870d00f639727f1c0d7041a0a24aa4899580f63b5483690df1f0a265484e4fb79f162c8a705cac509562ae25ebc0cf019a22f494b467d815a19f2559c0ff15032f5c1a28bf294d73eec5354a7f82261d82532cc8303be4cea509ca1324e9290686f8feb08a643a24f3d15d201a113c8a44229a5de382a0d1c9e7156500ae01581a30451284e5098a4094c73db476a8e2714d907565448a7d14ca298c53f81d5150115e62bc8401003a03b468891e29aeb3db43268d751461232628288c89f670a4451bd517146d3b7649384b29d3711b40944d379f6e2bba50fc31b1a6e287c76e8e9b00c217ec2e48319270128465088a689363478c57580ed080106863b689b103413afe403856c95e718949924a2195f60a7c57947b994422aa405d8a308d633ecc75f82670d611b9e37392348297052c3dc4215842a3f8a358cf971f061ac47b24fe391ce18da7eccffb082a3d727a5cf8f20ee44844a7910285e71de430e8f4b05e53b5686f8fd91f092796a8b82911c4e2792705d0df213a43ac83685af0b92382a51cc0b51da928de9778d7e945b28b451b955914711ee607687b89573531c5274aaf9572410c55790489fb3104c8724f998c362a5a015d14700563e627e6c0af08793e86250849d146d279632c8fcd13ca28c2597cb5316b22aa41028b2e9eef097c9558f6893cb3e844f280f71f324f747bb49e59ebe400401b89e51fc13e867d080f720153f4e057812893cb172480589e520013f464f487210e3a33b2122c5b704893ede7db8b1c9f9b542c8ad9141215a4f748024fc1a75a3d04a974fb995f22d9459b8b61146a26ec5ad4fb7871a2c22519cb370a362d824f8ca3313e117de94685f69f6b1c0c0694e818c963a027d9cf8904ce42827d8c64b12113eb695a8998972b3e8c5854ad9aa6a15e2519ca3327c628da24cc4991865289e5ca842b24fd0d3e1a78465044d030656c80c1017e289a56ccad9017629f27d5ca2f01762a9a7d4c3ef04b135166a290dc9c6b561471a40e181c22c6a625cc4b0909360ea7b8d829f4f1004aa8921e9f4b174c6154fa386922fca7cfc34916e53e7606f92889f371ad45ca4f81885a04a27bec48301da4c9a7bcd0771f1e09b48724f6da4de43927b3c4dd0b653d6e54b833c9c6b323c1fd8e350bb60cf2510c0c1017e28827a8ca2f094a2d127a5ca9716553d1653980bb15a91a7e34f8f5b04e6099c7f146c782e21c743634f438292221a79fc03700823d9a34fd00b1ebe09ac7f046998d3e165c34c4c6998d24b4279dd4af0255163e2a1858e9e73456c7ce82712105373e2e48dce9b034c9c00f8d809b7b1b8c36b821519131b2c3544c7b822e0c4a228c4511b7a4502253c4a709462962575c8dd08f915962b2855715d52b4e5f58383188d112e6558c7b071e2b4a221d3df182d079e2218c8903ce112a0d2c1a515c93cde5fa8ac1071e308a79ac7290e422fda0f3c453203906f60f781e6836306f40d881289e67186c69c4e4d837206b40944117822e3932798cc930c712d7681890ef21fa1dd48684ad18c8e1782478cad111e213bc5ae4f2f96124d1c58b4f258e0e13725afc7630eaa1bd20ced155033a2d7c22390029e3f16e49b98224886f1b9c21b4f1d96120a7c58b4f1b98220a7c5f94997a066137c81c442d932e10b278cc38f2655365608d81171b2a0c3a2f7c0ff1e1e2c2c2f78c129e1f17c4aa54f098dce10f2783c77d0de91b9e30f86e69e0b135c9224eff9dfe40ea780cc330a362fe2311c61f0c461b8277fc52124893a3629084d696ab3a34020803d1f91124e2498b54889740542259184982b45b43184653a20641dc8918c15206d0cbe329832f08453bf62c28ba29de7085453080fa9ddb0ec435d88e6983f307c52984af18393ab675681de9d573fd4889844b223d2d7e8aa900095af010c755449f8aba2b5a244c49f09122d7a775ceaf0c612e4e3be8a1495672acc5c94ee988d251549794ee38efa1ce25fbc3b117ed3b5e8bb9021032a415276ad4d11d4d08862ce8eab04413b46aeb93189d9f4b840b84ecb8ad6073a764cdad1cb225a627889689d8b4b6c93f91e69d7f426c85090290d6242a2757c5a10c153ab698c91e89b7f00f46df4eab807600fc7e64ea9a06e13bc8914ea79b0a201ca314ea5a1fa40c427890ee9d47168c3044ea183e20bc262ccc5916813a66876902f09e2437a749c6d90dca239c3184afda1be40bc27390e695e307ac0e34a9f953e2bec57e820515e13a367f7803920653a1e3ab87590bc13a069cf88d699271ca46494e7f8eea41aa73cca9711c92aee885911b08923ff250bc77911ca1b0e35f86c311c110468718feb0892437a0f3c1e7038d0f6620883d89307101c50b473d8f02260a247c38b0e791106274844081fb123c07e490f8ef2243a47ac0fb11e91d4e10687528887)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc7b48b0b0a261e0463e8a01156d05de06c806928f5020e1d780d90ef2020c06dc629139d020e06c8069075e1e048fa93d10d52244c500958d1ba501a60ea80d90f0247d43bc86050bfe020c331862f11c2036c588806905a20b3c926892104c901a60ea80d90c0a47d404187810cc617fc3bc88e101b618ac47586e91622144c6cf866b02ee09140348239246101a61068b0b067e01a40d48f8b1fd23e92034c77912de508c0349244867f0b54a318ad908fa1162122c1d501b218148fa80830f02198c2ff877911c2036c3158b0b1b3e19ac3178b2f0aee09120bbc1d501b218148fa80830f02198c2ff877911c2036c3158b0b1b3e18bc33582d3163a2c1c58483831f6d036e0bb864d0d96036a122caa51f420914ad58b3a84cb1ba42899423108223fcaec8a62848b2aac51a8b6116ca4a7c5984239a3e60a8c4b7821581d6235206dd24d13c61ac2041c0d90c0a1e048fa87790a261b74374866b0cc61cf4543808324be036ca118013002e500462d8f8b248a3162041c0d90c0a198c36e87790e7a2a1c33585130bfe47d40bb82150cc619ac2ff86051de60c6c7f48e7d010608e42528a2e842b393c56c847d1f1626520eac1d50522075410a8487146d08560ea89df2a2e0852114c8ff0a7908565178b451afe129459e41d581b21e048fa87790c0a17fc3358663042a18bc31588eb1b3e08a46ba8f6d02e2144c47f856d08a20752114c215056a03643358605255625e210ac66301b217fc3c087791cba1b7410a40d981b2099414886c3048a099406c8291056a196419f813504663da41144769975603fa19fc779048a099406c82b50cb22f5c4909517059e08a2132c245041a03643bc82650c52389c19f807b051e507c9bb892125523aea19fc2650c52091410680d90cb20cfc099813526ee3da40a98e5d13a21da408783611f7627141144769848a083419f813501b24ddc14781531cba27447b48769039a32f4940817b1e261ffc5774769848a0834132833f026a03649bb81531cba27447b486290cb206ac34f81291f761ffc114433f84ca091410692a9067e3aec490433f848a0994106896f28464aa48ee80d91eee507c147833f254a0df43b484871e5d1da61229297027a1de413286291c4e08344b794232552477406c8f77283e0a3c19f92a5072e0c34399818b0ee90cfe29f856b0e621da46c98a3284cb091410680d904ca1dac9bb8f69051e054c9778aa7035201ec1ce83b1191e471c19f874f156f2ebc85b4aa79a6e35c23b5c245041a552455380d90ed528466f48c2a84cb036432c8ab714224ddc3558f69051e4fdc5a58b41172a45248b290b122c6421c2b0826481c32e7463f8c9f14e232dc0708cac95772d4caca8b4e956f091406c8a1103864ddca0c8f69051e34dc7c3909f24aa26448374a11848a083406c954914222a9e06c8aa7090e3eca553c6ab048a4a5c09e820d2a92062c9e883110ee926665658ae1202e406a34fc133026a06ac1b08a0e848b0914317869e868f0d1c59346c783e207f45d7469f8ef209143148e270d3e266406c86c70e6e2a9a363c779048a18a4713869f133203643638aa7954e121c25a82911f6642dc5928469076d1b1e3bc82450c52389c34f877f133203643988725154e121c33284b5052220ec7d990b71ae22c94234938b15761b3c55b83af0966527c54886c6954f2cd434f4a1185222c8a34fc69f01b20a445ca476b852201ea387c01d10ad1b0e361807a8bef01842e485f68d3f09144cc862f14263faa122c0d905221a7c361807b048a0364977424581b21a7c361829116460912361c7790d86471a122c0d90522266432c9517167a2d245a58aa7166638fc517876b017a49bc80590011ebe3f848ce82448d3f1a7c59a80d90522266425a866d216e11a43878a1113cb15dc1db470f9bd23da432680db0c6e004c387469f81b22794243869f0522360a34fc0d91332284c34f49e581b20a444cc938d18ba279259ac0d925892aa67d084ab16a5298e2b888f094232cd45a98b5914622aa42558f18925b082449649c9942231247a249bd95be573c66c49bb9f562bd24ccc0d90ef20a4406b862b1316035c15a80d905224aac7bb8659045126565998b4b168a28bc57a89bb167d262e713807a81b319ac06c48db81fe2ffc1a28bda919b03fc5fc834517b11b1e34286c68af3050c3b242f3815a283a06cc99501b20bcc1158f99133218043bc8a6315663e2c7f49383119a057446d813300ca23bc0bf86630cd218bc3158c75237215e4423844513150196005812900ca03a4016498b9316336c89148db85e60364167899505e63e64300899914c62acc7f494d90ef23edc33186690c5e23842488f3709423fd485190d5017a26f2466c99505e63e6406c86011332298c5598f8b27064aa494b82cf15663fa4a6c86010ef23edc33186690c5e18ac47089c909222b142558cea85e703649bb8999132a180453182f3041a4a5caa493831f162aca179c9950c02266453180d923b2004c9bb94230ef20bcc1d2839b119a2acc7c592872802192446748cd8ef2471c35f88db1a690bce4ca86011332298c06c937712de47cc8ec8017002a004ca1192a90ef20bcc4668ab31f163edc94394010c92498c4eb88cf07210bce3bc92b3238e1afc3a7875f152e0c4c17993669fd339a473e84131a4d) (ReplayFast.packedGroup 6 0x367a298c7570a612826a118c9a92570874504473d925642da2b2c0fb1209036e1d780da884f109c2b2873c8a8b151461942bd857a41c276bc8d1275936266c490f49c7f38fc7c94d899fea0aec861419b93ba066c0cc8fca936b00ec4da42bda1de0af47f74a4591de07321e5c3cb1dad27768209137032e3ffa4a0c0bd1489200630e949f26a1194e329871b900243d2187c311061e046c94142b792820adc38d438593ba2f8c1c28b72817702ec5bb4beb817e288a592d46503bd248e1748fba8d3b35647e98d108a93153434e8c3281431524050854d2a7e233459240a19e023624491829f17d630f461d80a117b5248e07f88db068a248c5e94f01919a3c0275dc3512a913aa6a5091bf028222da2a4cb7116fa2ddc5bd8b7f0a922dba15bc2bd056e3f9a4a0cfdb20d20aec844407f997a46ec03f81cc8d7f1b3c4a041498b461afc0a44e9b86c2398646982f08c7b18f487a4323846e0c6c191469f87661a7a6a0d17b1a812eae6118bf507062f9a448c89117762eac5ff464d8e9e193272ac209149d38fe139912a8dff099c37f458380a6160a70dc117061931fea628c7e9c1707f43b391e28d8f07a436349b38b4626cc70d4991a35a424c85a91ab1f7a16d44c84925924a202a563cac71e3937ce8f1847f0ca21002614cc2922393776135902892e747148f389729ba3382c7084d959d52447a13ece7d0eb509ee13a827d04f60d4424089e11b292cc624084d31661373e8918717223d365623e847f00ea52ea63dcf7f1fca03dc86143cb98f60f2a6c9c3df06bd36265f18bfd17aa02845fd4d2d9f2603dc7fc42e784960b9a54ec24b11ad250e4a18a9c978f377443e47d58faa168c5e3436d86da34b24bcd4cf090913f64bc84fd212216d48474d778a0e14147c04d75923e120a69bcd35206e447427391029a6b440c4be907699ef0ebc1864ceba21240f4897898921b10db61cf83af06d9088ea19822286bf05a41af4cdb9fb23fba644caed28950db6094836d02e10d7e64486f319120d7c25e95409027204c1ac40ebaaa203ac07783fc996f04d402c48cb91964cc462a4c8986be12f49624c7f99b2154467b420594b2297c51182051499146687990f90a3243da63dc19903363f3a632c7210e521d6a62ecf3b011d3166278910298ab0d8417642e785ce235a621d0a3224209ac7c74a9d951e2a742a58a948f4f1e9c2c446d38ee61b4a287c6ef0a1d307e7f690ef089243ca5abc1cd25022d5a60dcc17180e304e2b38abe89c3441488584e1220d2f9696d8d8523cd2f5ea9884e32a752f0622193f720992eae92d8c0096930a341a9944a967f41c488482711f112cd66bc8e610aed1d9611b831b0b464fb43b2493d81da09721afc34106bd158e5f28bf307022afa0d2c93d0ac6069243ed06f21f63e1c8788cfb00c621f24f0c9e105192cce8ba9011089245aa598c47f08fa03b4a894b278a061362592cbf9268e30ca576d2db2b0a232c9fc82ec95d3440c8908f8f1b9e428a570cae12626447a570d5111fde11347fa490f921e2b4e0f881e9038d0bbe17788cb05da1d7c3ac8361022653c2565d077224209c47c74889a0f6074c88346d5a0f644ac1388f928cb702bc6c845ed8bda196c44486d486e349ac352432b86560cb41b881f5025125ce2698255163e01d424244fb92e613eca09491f81d2247a55bc075090511d623a8f549553120c0748d1088c71d442314891853e310c4488bc085c31d3c1704aa7a12e3d52360c3f50d812a9626a92911ba25032531c3ef120928de69c8e9a946715dc6bc8163186d287e0db81ab02511c4e39286870e25278e2e8886a8a1f4a84291850f12a1182626e8608939f4e5c8df868927590dc6094837118f525e627e85bd0b7246622a4c5490141254637792948eeb480c71b454598721514618469d9862150c60c45418a82155c620454d8d3a306c2a08c1c834b24f40d2854c8d631d3c358476b95a62ffa2b1c54d0a92158c574453782fe14da39ecaed0a962ba2385c95118c91b0e5b0829f166d1ac63ab875f15211a762aa85491879116e419845a8c9b1d5c3af87631521128e6ca831086bf304c6058c0718222fcc251835e894f186c2368e5488f71c742d9444b983e129ca3a4253889635da11cc25304710cfe7cf8aee847305043a9929683ab235494b41778366274206cc1bb035e23a2041c5a10b46528467f40698ef2196406c86c923ea1e040ea8069010605dc493862f11da18a42d18457142a0c3c3998fd1284650a49bb8f69051e287c6a58aee82ef01a406c829102ee192462a86651506386458590631f1d05de0348177052203643c087790c56285435482390d963da47348b0b16220f3c586423999124934a11417781060e74034808302ee08e4147941f26ee248211cc22f1ed208e4132cb0b155228aa0bbc06903aa020c1488177045e3da411c8fa1165d08e67b48aef160e2c244918b168107020c317808300d203643c091f50ef208e41c9817d048a099421588e10d521adc37a42658eb25134489424597ae248211cc06901060a441d781d501b21e043bc862b142a144c63e847b0d5215dc38586cb279619247aa869d1c3200946c44177961638446f94083875e01a406c87790106036c1d2820d02fa0a4406c80690a261e041178f69161608e470c81770eb22eba11cc0d900d2)) (q (ReplayFast.packedGroup 6 0x1c541f18047039e2bc4392872d09ba1d6c48286c90a990336187839900fe180c7db80fb0c5a23ac38a862f04be12f422583e1019a1b2448386731cfa21ac3be92c3056a088c07d82b5031609e414282c508ea0bb41778ad288eb218c22e91032146448c7fa90c30b761a5c01e809d1126225c3c287a10192111423a8f8b29324432187c0cd07c218bc22584bd00fe181ca6b85d10ba60c3c1428f8b1cfa301c4358ae0861f033431783e100fe535c30385d10baa112c25e80f1051239f443581610bf903361cc83e101e218bc22584bd019a0b2c65f874b0c0e550c2e885d511ca0c3c31e90d521464394657c31917a51d2e1cc862f08960f8425e82d10c5a01fc12f80fb056a1c5436489070a9b19cc111d07722464954111407f8c5e0e6407d82b50e2a0f7c03f862d05a2183ca5a84bd08961b243be88eb220641dc73e859d0e9605c43e4911f0dd21c1444291230a9a1a6203fd0350c5e0e644b293a9097a112c73e874b041a04d40b0807e97ff2ffc5f1854717fa32bc5fd503587322bc40e7862f0e952bc60f98af09ecf1cac39186cb1ecd40361d8816304ae01a2802ca7d09563322131c06104c64012607d24d18130a0c80646278ef2005c00f82410c4d03f66048bf314a203f4607502b8a122eba716d03b1c592b5e56b83dc9f3f309c474815900d104e661a813917d13c660b18e5c89c313847cf8f18a053247c50744b7829612da03fc0fb00fd40963af87671926118a805c133123d312e01d944120152e960fb8c4a928325045d2501f8ffe16c45584467852e119a195c32b094540763988c7493d31dfc39086290cc627a47b3430580920a14a994185812e01c411b831b04320c14016891f030a272a2e7cf5f0b9d406e3358634a03318e433186691415405e1d9877f02e212cc460824d2ae9286e33b8109143536fea4983390d0216ca56bcad71b7d22aea7988aaa02b0c6411e5013a1be41b487490ed09d625f20c0c61d004650449a9821b11a20602808c4df12b5403e23e848303ee1a72806c279050a01a2805c03b0449401601a945e91df086c45e900485e704d4099821b005a23bc179500585620abc1b088b6a007187410d864915223c949a98fbb003a322c2424f2581d6479a333c6e90ccd34062d98f251a012adea258ab704b934d65cd8d34a003005c00f809881e318bc1af406d80da03c27ffd1e7090a07c40f481f71a0e309a7fbd0d91f0609c48354ff383e2365a360c6c1119d35ee5f28d7b08793fc636088fe8baf25642e542318bae08c25d0c44712a50bfe478953f05fd2e5e5d0903297172e2c5cb4fe98b92091a7f3c86b0ade14140134eeba51617e275fc6e911893abe37989d48e97183c757874b2a523bac475886a9d473a8c3534e939d26308c6c54bad98c23afa5d4cba9175a252c5d34ba997522eb22b1ce112526158a537ca6f0ffd3efe38e8400918b550c35346938d262c722a2c6e50db2239c46285450ca21c843484ec99d923a527b2c48501663efc0fa4c7f8e6231fa6eed03d1bba3d926becd7d241526ae4d582929fcb40ec58842ffa1ee43e487782ff21e53f86abe8b869fb31cac39181f48fa31f448fd4fd3843201f40164c6b961231ac58b4e7f9cfe0c427e8c38516f62e0455892c116e510ee059843a9f9708dc18d9549255216627e0cbad15be2ea45d34ab5a2fe2ad45d84fbf8a6610f27decc8f23ea14527dbc0fb11823b8a7d9c64d0a213eae0758be49947328c5cc4ba1a07a10547b2497792ee2e8273fd4a713392f0e8a58bc29b8316eca4048afa79622ba22cc4591615116e22d88669b2f07dc090891e9b172c246248b1690732e6c41c4d4b84d644ba59ccb1b167133de2d790710b7244225bcd3a720f9173e89085cf22192af640087fe88071e042014aa581ae06ec4e84a499a96398a523caa5154d28fe5fc88b3186525de4bb8abc889b37046cb844d1b15267667b899c90732de45bb8b6d16fe20e45b84a3d949228fc523831f14792ea65d48561176905de06b804d02ed38b673f9071206638b48694e7fa65a39fc83f447b91ce11ea7cfc4eb09be44a252cca4f0a36296224ccc250932295a7ccc9390d4d3e069e886a48807100c3384f7791fe2a427b8c26b21493da67ae826b1fbd39fe9968e7f204d24f649e8484937f13e44df4ce38af615fc2c08ce298ab31544314f3b9e76389a4d3cfeb20da42ec87189a721bd3d7e890907704de4392406cb0900f6203458b4f458c96544a531c7290e4218b467f8e270d02298a72ac3ef04b90606011818105650f6689c9133226a3ffc85585c907b1151e72a8bfe884f151c2134455841211522f0c1710bc223fa696cd2d223d3cee4958cfe9e7304cc1914a0991e22822519ca33039d3cbe128892a9e334494272912c94132824611cc231866311c2b08c1c98473c6460c855718453c662aa855b187128265048c3285cb0b9452a4f1391d638ca780cf391e023efc1378f709e0309cc13690949d272c1c58e83831611367e3988c149a6316e42cf454b8f3231322a2ce931a6115062a28541188e152c61e4c7f8c5a1cb450a4a0998722fa418f8bf887d30fa450446bf84d21afa2a3c54718fd27368f48fc0924718bc4e646c18ca21b02389c6190e251886310892294f7086c53d492984d624a24f5d52913d5319e3a78c6693eb08644fa4c9b8f02) (ReplayFast.packedGroup 6 0x25bc242877901fa3f2c97587811f362caa07ec7810bfe1adc96c8edd1dbd038679684711396208c06cc3df00d1032e289820d0196036409e82e901c231842b68a6501d64c62070c51301b20d6c364830b01c21d4437887810dca120c4b7844b01f90386174820d0196036418580e10ada1c44289813d267608ec98c83e902fa0ebc1ca837b23ea0d540a095490b0a061468943958ef21a042488a1508f2208a1bdc3af05d2083406580d9061603842b68711263205f46138513027a4cec1f484a326060c4423c86e108ae4a5c8008bef29b903860be83970ad632fc0e3956701c10c2e174851302fa0ebc106830b0ada1df43838bae86170364289817d041a0ebc61585a31e5a47d4065813d0e22335425142e9841a144c06580d9027a05f41d781c90396562431393cb072e0ba41858f2d185647d4a3c430b926a0834313851303161de4185923508521684311861f22da5524638841a8617579c31c42e9a7960ba41858d8501c10c2e7d792f70eb248d423e42e9875e284209ec17d075e1364630813d0c4e135c948871119064c8c2d18c2b1d5904f626c83af1bf615b4290837b09020384615800b0b423eec6f940e188fa188423f40d98196144c10680d909b204f40708bac827b13640be81c90c4e24d426b83fd0e22320c756932281c3032c06c80e103ee144c26c8c61150605f41d7835b041a1b246fd837b05b61b84348929701fb0f8c20e40e18a26136463083af041a4f4456740d99506032c1f4817d075e083436480d9087e272c38688230a1604f407081cb038e273497f933b0ada32fc4b885ce81c30ebc0be850b072e03842b68711267647a49e88c8681c30df40be95892796386407e8b7481b32a0c06583e90a2605f41d7820d03ee03641cb82e90392562449a89d107fa01144b78e190dd623c407042e9819603641cb856d0cb64cea06cc1f702fa0ebc10681cb038e273455280d9267601142b6896f0e0e32fc17486e08197144c0be820d072657040e58bad09b2032c4e6933b0ada32fc1ca899e81971de4106839322f6570406788bd116e144c0be81cb175a136497f83e9075e1b2448f830b083e032c2b687111e823354370897102ea112c2e740cb82fa1df42b587072ace032a20fc7590ca211e42b28d6a87d3144c0be820d0ef21bb436e83e9072601fcae0917b03962eb4067856d09b222f47a0933b244a22dc153847924710fa61ef817d041a0ebc2898fa50dd20d6c36483e926322a0c20ed0372246440c2dd84f100823b043bb90d509b244721f4c3df02fa08341d785131f4a1b7437486f303160fa420d89b9083a0ebc3bc844b0c8607fa20ed0372246440c83b8d99135e47dcad7441b80d2112c81b910d21ca3e3c891910321463e2c019806309e2099c62e44198dda1b74319432b9dbe4b620bac7810ef224c44fe40cb8d8e11f2043c4910655021658b8b11010a03fc06584bf0a262c4c2608b1511ee021a065c08501fe2c3451584a10412289c2c5886910aa032c0ba8513162505d627c84ff09b24b2c58240cb961a2c441e78a2b09420824513858b10d2214427a812309e61a3c04280ff10aa20842898b1309fe2c140a083550d764a5c04083e3083a46242f18e330979021e04280ff161a289c5158b0d162212fc2898b1309822c5458e876d079e128422a841f26763a4a042cb0d16220f3c51584a10412289c2c5886910a2208436480850832032c1f380870d261b4427986ad24a5021e364860f161a1284104858b10ce20cc043408596222c3451584a10412289c2c5886710663c3c0428693010f1284317883715dd02163648b0d16220f3c51584a10412289c2c5886910a2083427984bf07be39a40428b1502fe23dc355918f232e145425a814323ba11b42388d071ad502165868a2b09420824513858b10d2214458883cf09e612fc3b984f702162274410820d031623f447d84c109862c4c042841b07ce1f0458484611609021609185eb0bca1b2425082090b16219442c8869113a02040428087293a049c1a087ad0da621cc3c18741084a05d428f40cb8d922c3458883cf1456128458b8209144e162c432885910d221444108be708320f9c65a8515121a1f04356807b019532d658884bf09e61a4c2b58b1529b614746308b0697cf2c345138b11079e0f7c8ca4a278aaa2c42196c74f065a267234ac6750d290e065fa8ac107022f9a457c73129664f446f4861707a61ac650686908d070ecc31487790cca405c35880eb0cda4b6c41d8fab1e4a3b141268189144e0e5c67687370d0622ba07ec0fd180d29c65388c9f094a32d206cc93501b2035a638cf2d26322ada554caa91ea92f3e1f28c08941b18645064b9d98e22e745388bcf18f70a5c63d499b8cd21de40ff84dd11d61832483c15d02a63ed2482c27912c92396136813090c7183c95a80688d8b16f401a826d044d0ce63628338881b1034a3840b5a3d202d441d94108e970b2c576469780e2334a2fec5b904e233ec207899a8a9b1aec78344758de618321c7cf2d24163222187c2832add0bbe05989ca85db2a841c78b0884fb1ba47b386a283a305c43488c3f03a1088e3408ea8819b174c486407f80fe18bc1cc80fb0c5a03343948721097a112c13e86a1120d0336111807f019a08ac06783df196d088e03f80cd0456033c3178399089612f412f80fb056a))) (q (q (ReplayFast.packedGroup 6 0xf7c30086630cd2097c53d84358dde34da124ca391d4e47a41248c7087ff2684724899281270bec0108bcf07be1804331866b0cd2097c3bc83ff056a283450588af012616cc53d861b18a636ac90388111032206c3e689af20ea419c938845f1fc641ca049c2b50b521bbc24893d105ba491439b80930ffe1b1c7d343ff85f62f3c1ef86010cc619a412f839b0dde1b2c24883ff248a29f21ffc0f724aa491456b8d170126204483c906b1ed626fca1b439b80421804331866b0cd21de445685b31416290c5cc861b289226c428495e685f700845e7880507be1814335941905f50db66d684e71d050bee734801105f6113c73e42fb9b5a0bec6f889571c3d0bee9dc8e9483fb139c4a9409392a641cc813907f129a41aa010c0210046007400a86050c02198c33586690ef20f84049862f0c5622b446b81fd05f62a0c0748d7523c61004a0186bd16560db41d8875d061a1aac346436d81660bbc411806885f7024c335862f0735081610f801083fb55ac79d825c8127008400a83e1179e007430286010cd619a412f87790126447c0fe85b314f633b430d84351526109c1028e7d11ce0bec4d0871b014a06e40df836d1c990bee17d8d34840b186c01241fd8cd6198c3bc860101264f443028e7d03eb233c28a40938ef218045068021002a0f845e78023003a198c3358a8303fa568c6ba93d1191639a4402844d174e290c2558b9880432f3c3bc86010042283404981f514f633b41ff81fd9a1e07f410243ff81ae19ac88f89a11f8107d6049802101ae16a40fa40938042181430086630cd619a43bc8a0d179e14541ef83ff0126233c54882dd040a186c88f93230a810ffe3028515179e1804331866b0cd21de40b18ccb11aa115403e824b00ea1d946878ced0737308c88f436d8a1a055c75d8c6c840b07fc3bc86010b66186c33586691a1e2a0c0f881e92056579a010c669040a2f3c3358779115a18ac331862f0c0a180428a83df11f22cac1b6884711aa00840498f771a2100863bc88ad2bce382c8f18503092207c40108d9686db14543bc836d07fe2354049857886db14541b681631996115403e824b0ec90db60498458840b19ac3348779115a18ac331862f0c0a14540a18205108e364454189b3084e447a102c39b179e19ac331862f0ef218042d986050cd214541ef88f91656115c1b68161073e13ec76a820486db23e423081eb03fa0db2230c5b308b31bbc3658a0888af02dc99a80110d561bbc504439b8c021814331839b25fe302406b92ff0ef2145446a8093119e18da1cdc77903ea0e6c46a81ce873707d43bc86010c0a198c3348515041a235447c81c9165607cc467839c83eb07d43bc86010c0a198c334851511f22cac1cd41f58ef218042d986050cc619a422b88ff0a2a23e426781f50a71115e3bc86010c0a198c334851511f22cac1588bcf08ae233c0d28e8888af19ac3ff8ab1156a28f46968161203d1156905892b191d0cee0fb833b17a10fa610f83e9009a0352212d2ff216d107e6218ae882b7087c0ad43e9814a32721e2c74f0eae1d7c0e8438d83823b947ac42cd9d2a1394741421f859a015473483e9043e3a542728e83038201348ea421f859a070410f8deb05a2035a10fc3e91d2a02dc02a82871cb20b340e080551cd2010c10f826128a21f24442944312b90b3605b8055050e39a41f4841f059a37ac0218e951cb23a24275945112a61f2422388851cea257498887171cc50b3605b8055050e10741f48d4f059a1d543ae8739075e0ecc74a8e591d123904731871706ba31dc5338c79078a2f2a166c0b700aa0a1c166838c883f097c926826190be057c130441d863608dc0b080550837058c03443e987d20ff6168937687d33c640b0839507d20d0435983fc88330c6c1d783b11cb2398c18c8aa316410ff602a8d5d16150fa61ca875d0eaa0ecc0b080550dd24034307439582c60c6c11b9406871b503c0f981bf0f190bee4a58de7176905ce37e82fb02e50e1e07f8be1068a30121bfc3af03ca07c40be858286f7094471343739a1a0cae06593a4861700f46d442e9808204bc7e283dc858727a46324185aa7210643034181a91e19fc32241758ece1d443af86630c6504f609e8c05170e0dfc5f8413d8e2a39441c3838d17c503f607e8b6b0a9e2d4a07ec543129103860428b0a81b705f44e78372819705f41d787790a26032c0b18133026a283c1b0891f01c2070c5d689cd09b24cec2b6877d197e036c179807523ea39fa070c779019604cc0be83af141e04d448f8a83096a0d8402a816302a60584289820d01c205dc65e837d072e03f48fa92cb060e256426c88d5015e079c57186a909c103f631c878100d20cac2cc40e18ef2032c099817d075e283c09a891f150612d41b0805502c6054c0b08513041a0e4c940832311d247d4034807701fa03843ac94a7237e0dda070c39302fa267468480e081fb144c3d2874d0dca1bb41bc8e19058615244c840e187260ebc4ce8171131e2bcc7bd828908b1032e0be83af019612f425a80e10032208a070c20d075e05f428980cb097a12d43c0864901c2272c07780e908da03f497a8c37039227f435b83af072e27f43ab8d6b18b613640be87790302331a07ec0cb096a12f4324817d041a0e4c0ba81ca81c3032c25e80d9019612d425e8649041a0ebc0be851301c2) (ReplayFast.packedGroup 6 0x39a46f588051a2e3d4c07c41f99d9239a20c8ce69075e50b477c8e83059a3a5408585bb240e205444282e927ea418207cc36d1bfe3a22061c2830df901ae7348dad00820ef418d81f90ece1d540f583b308fe39041128191013a08043358e7d01f2030c3ce87a31032481c74a8ef90dd23964084821300d613d473742259ada499c00842019b5a02dc0c8820111522012100c3b303d607e423f8e411cd201041de831b06421e743d187a110321f2c9038e951df23964084821300d601847378d2727520c1412f81d390ea37aa062ce6903f207ac1d9821f1ada00f490b8deb100a09842df82250f961e8423f841d1c8208fc06283210402074a11fce6908a611247448e750e6e50aa0e9d21704c2087c4028deb1cd2074c11f841302c2349a11fc3b303d607e423f8e41043e35b473492171bd616fc130803d100a08943e587a10642062c20e8db91cb20df41d7839f047e1bc41af8733202508fe1d79152801b0c6c2e48e69050e08fc6f58011008621bc10f87c31b3a35cc8ed831900191d0627883c28e6b018401b85b70b921054775423f840a08fa37ec3b11c291bc618d83190dc30ec41d98bb717aa22ac5ee46d38cfe5012237c3df08de145479686eb097a01a4a1b85a328291b461be8af1070111be74e8503096a11bc28486d1140a11c44f9875d0e6235aa368cfd91af11b1e3af84b508de2432360c7230e560fba359c5d51e851a4e10c86450c96052470446578c8a1a42328c5031c45190e36782731135189e93280f1045d188e2818e8d0046345230fc2751fbd180620a826b276d17ae08587d08bcb19dc97c45db832a00e4084867706ba3adc09745d7875e0e0473145a79b820f1a249d2c527523e2a244c1951cc5091e2448492801b08f400682468a9307142a44583831604aa2a5c03f135e502c2a587ca8af309b4a0545658ad6536a2a7c72b0aed152639a857683cb07cc0f245438b6e535229cc7630bad05de10f8176865b1d7c19642e58ebe2e9212ac07505c906ce12d85a30432398412a40d1809a03440d9821f1201102e2058bc68a3f23744d8450d9b02221a285c76318cd13fe4648c5a89ef2d24149442d875e374a0f2c1e5085913d626192d289e71de474d40838b4e020a267c5d315b1130e0108670855f19f415744c181f6083452244a38c922a0a24fc7b915624efc5144491a0ee254c881448d9d4a380a176c2ed1639094665385b304a20c420cdc19b13ba40240ca904688ff18741648ce514d511e630e821b0c5e0084331942913d6266c2ea8707150e363223ac4bd089643d2230c5d308bf008423a444d8c2e195a201d0dd21f609bc83743f99b964082025c65108fa0fe42e985df089a100caab804a88071134201835f1a76194423e85db0ba6382c2d385451e0d100e226865108fa0fd41fc85d30805116602283570131115e25593c309191136328847d07ea145221ad08d051a2bd20b6c26b02d910ce460818c885723cc04c43ff808a4e62131c5b9082a098a1d1c46918190e6e30d85211e5253ac01188c70e5a19b4a1543958f763584242875714310cce609849f19810bee6c78b79080e26a216ecde927a218dc53d861b19124b6c49e42bd9fe22a42124d4d70c0e278c69d4079846e0c6ca22807500f227fa0fac28b07de53720d8c7790d8104861f78ab6812719c4324897a80df44bc7fe911120fe3e5c6d585fc80cb073c80f40218242024c05b802107be2f3c1c680112562181430086630cd619a43bc81b1037606bc0378065003a45ec0528eb92b46283438689cb1f3d048604980b700420f7c5e7838d0022198c33586690ef21bbc4568a0b0482141462d406f8ef207d2032c021012606c41ef8bcf0c0a1804331866b0cd21de403288ad0b66283430d8d6a80cb06bc0dd80b7071a004480e92b10ef212449e8842b019e22f40908065005a01bc7c58bc1181506c6049802101ae18bc2bb4093979e024c1ca802101262f3c331866b0cd21de40d88491022622b4505899d0666332a0d8c6630cd2008404983df0c0219ac3bc81b1115a16cc53d8ced1416283430d82bd05ba09242828d6a84932b640b0813d04910b760e183a2857b47946419210836318140d88514849327bc110ced514a106c63bc86010c0a008404986630cd21bbc35e88cf203a06c42b8890d028604cc09a815d035601920d8c6bd15cd024e04982fb00420f7c30286010cc619ac3348779088a186c2d982210e6e145424886cb0dde1af416e8ae72a5e4b8421980e9270606c42bb42218cd20bec33187790c02024c01083df0cd6111430d85b3179e124469c822113b60af46c28cf104910af616a8b7514762dc4250863c84430ad450684450c3616cc31b8a9109221cdc12487fe812700845e783df012608846c78e490579088604982fb179e0f7c3318669073641c412f82210f961b2c377924509221bbc81987b3226252b2049c2fb00422f3c12f8779012610d41ff439b85f600845e7866b0cd21de4456839b08b110d615a88af1f923f547fe84f112a50ffe1ff809305f62f3c1ef86630cd2097c1cd86ef0d9612444cc897d1f8e3f5c4b48fdc87ff024c0108bcf0c0a19ac1ff844d1fb63f3c22b93b924ba408a049c2fb00422f3c1ef86630cd619a412f877901260ffc22c8435115911661ff8b7688af0b545bb444d8cd600845e783ff05f6)) (q (ReplayFast.packedGroup 6 0x19144b7850d108218941784313801a16a4685427f801a09fc80083130ec236dc0f643b1a3ea0e449658355062e1b2428985e709b23cb420183b082eb4b2c18391f50ef205d42ec86170b6505d61aa92cb060e05d41d985850f0218e21d9c6a9140105d600691f50ef217540ba88d110810e461c8800d0d761df43998a611dda0ecc3318634877b09e411743b386aa15341c8c3a501960e721c5c39107150ec686e90fd21f643c487b834d0b6a1fdc3fd887f1132190c34a8f8702c240c21d7c4bb1ebd0e2e5588b9117150db62218b5c865b00340998135035640a2190cf6116962cf42ad8b448637003442041fb8eae07ea185c01500460aba150c62b0c961de4150932f246207c412685b316561a1466342e980420a4a172c68309690b36006820d138d0abe54e890884d34ce44664261801a08645fb824702e101e604e825f04d244641ef91092716111c8958079256243ec13082cb19a6041c1af80f10c5624cc21282cd207a07047084261a256097c06b81af055e098408341b38e1a06ca157c00d22564ac487d809d00f2097c1a085cb097a251c3328f9510d654f40448a5884d309a41ef910884d3027412f82af001a01c410c894520023644214846d1ff6114c134912a855f186c1e6809d020e0abc166816320790b361e681070b5e027409182cd19d63dcc4aa9126859b041c83e809d0dd60b3486c893709da506489542cd84321a0430985b30e421ca41f742afa57642da130c045055d027604e826111610abe00681650b0d0a9ea318978850f00344e8426b862e488a134cf331395098e10688f484c3097c985809c848f23ac1ac409da11a098404e941f1ff50276130826304be4234143951724ca49b412380b704d2359c926822f0c4e0b141198ddd056a431c00a8195013a113c9c58c432b8a344485b8f410885027604e803728360c2c3ce85950fae49dc1ad8baa84d3097c923908c84c3097c8468261249a3772130c263211a09ac130941f1fbd0986131825f211a4994936824704c2491c6b34261882a16dc0ca895e848f098c143951704c2377427884e7048e0a54134426184c60984143c27304ce429a134cf71224d098e846825f1eea3e54134951724ca3e241318f97249a377414384e71f220a5633f8f48850f00347ca908d04be3dd4134951704c63e5c119804f1ed208bc15a8015249a37749328f890b6e189c923835f058a359c7bf8195013a0c2c227844908a63e3c7c68f930cda199497086db18e9098e0068f95211a098c6ee8287009e3da400b801504be3dd4134951724ca3e2427885b7045e491c15a835f058a359c7bf81950bb602747c1830b065a113c22484531f1e3e347c9866d0cca3b3a143c25f0791098e7ba8f9504d209860b19516848f3e5c6a590a8847f003437186d70c06239c48586328323237c1278190846b044c7ac42258c924c647be421fa7060ea2109c00d008a2a941ff82e5096908165ba8bf307162afa100c00d055d05ae04a816a83f30a8446541f3817a157422d858a83d7192426795e683a705a49624191854e0a9473c40c181822504558416d812a025c4c040f9848e2442064d12121ca391c89140c3a242171c88640b9a8ce12f2035c0b90f0500460cb812a801b0f7c18d83af076200440648e5d04d201ac1438d6d001a39640c883191c82499c731835d17a501ae008831b0192397413485e3046e07ac0f980b701f201ac6ae829101863a544548ef9249a071c20c406b82c20c6c0648e5d00d6030c74a8ef91cb20c6405b80111cd216dc0f581f31b5a04244b08e8902da0db433f9457038e3c54731416d80d6030c74a8ef91cb2032472e831b06323c2a061ce69007a032472e80110b6e0c6c18086bf1cb22204a168db9102e0db41ed406b8102032472e831b0762030c77c8e59063201ac5ea8a4b07762f6a061c0c91cba00442f180c31d2903e673480b700220c6c0648e5d04d2178c11b83b11bd60a2c40280f902c236b40988e83285a396418c8b0481f339a4008831b04c6349a064c16901f20c6c00885e31aba349c064806102da074c6f58929100a02fc10241d383d607cc11a8d6d017e02f49bb88a9038e2ac20b6cd270192004418d826b1cd200dc2f18d5d01f216dc11b83b10c2a1cd432c86c906b20a3411a8d6d089e12f473e40f9856a0c6c00885e3075e03c40b48d5d1a4e110c0308e63125222a46f540c98636004473485b70bc63574693806102d9030e5af8e4680d70c6c1d883b301f10046747806b06360ebc1d880c9016e087c0c882870022030c72040c9819239a46b6844f1a8e39f2035c06b1cc5064605b821f208903260c8806b075e0ecc720935107660ebca318e751cd20ad40fc821f1ada00f404f85d7031603243d087cb1b8e39a413081d283f3398c1d7838115e202dc822419180d60ebc0fc81911d1e398c67982d10da106460fc829500d607ac0f98011149202dc0e382d503222ac20fcc29500d639a410f81f904c229246f58d6d10ea02743e587a126da062c2eb41f980d636e418d83af07623a3c73180c39cb2030c1ae8caf1cb906462448dac81f30c645db40c5812a025c016406b818a3a3c03582251cd2113c73e866b047d01ae0628dad1d1e0df418d82370762089403581911cb203e40618e5d1bfa0c6469380690dc203dc52540f9844a02dc6d6819103f2) (q (ReplayFast.packedGroup 6 0xf54224809f007615fc2bd818d1052375c4ec8ccf030a140c6f084071b9106364078e970b7600c402884ff09ca0f54224803b0af606344ec8185097a19947488e850a1e101c738405180a235ba0c6c66d0e5a18e2018c0311ced061633589f92b7a5234219409f806239dc74b83df00a200ec0188d6f013e16d41378e6a813f0eb404f818d1b35027e0c2809f1e560636335901b2b7a523430c818c830b13c42778efb1dea19ac12481850dba56f4a4686be813f027c2dd84fe813f027c77d866b0b0215f44fc901b0e2a184467e842f0d9220ac4428698875b122c1d687df0b7609be27884fe8063203c01d80511d2e186c80d86350c6e35bc748859d1a5256e4018861b20363a442be857f0af610547908e85197632e4268826e8b3b1de433686650c3615fc2bd83e3015e39ac6888ee90e0a39c43198407197113fe224959f104a460a1f6c0210f050e6e31982bd0a4e23fc29185df0ec109be332866d09fd00f623686048077014474b877900760b146b7880f1c860f94735803d09d613c42728e8b1b5e3a1425a8053022a0e6c25e80b9123e19b42878484807b00f42dd880f04de39dc74e84bd1ce219ac7488407078e0d7e90983ea84df20fc8c1403b80a23a5c6b78ded007609bc74584532b7109be40782b507be39ac6b7803b089239dc2ce83ed0cd63a4432c87c50f0e16f41af8e5f0d9e09bc2fd85f5079e17a21afc61b0ef215fc2bd835f0cca19b43f4863318751fa62be857b0a4e30f22cec3df0b3a39aa01dc5bd00760ad43f48e8b07be39ac2ce880f0f861f2c40d88172b3e0f7473b84e507363a123f4d5b909d6345a1ffc3ff1a3e09cc70e43ff84de09b46ad405187da014474b880f0cd6390c74883ff05a24bfc1698ded1cd63994021888d0f861e1440d95bf1cee0e8c73887db880e0faa1ffc80f0cd63a4497f8e6b0fb639dca23939907fe01340278d291dfe253c6f647db901e014474b92ff1cd619ac7488e43016e000c2be81e10e7e15ecadf882b110a1fa46688cbb152a2ec464b83cf0fb62c6c36786988fd3203c02880d71d2e1fa4732866d25863d0409e47e981ae06fc6d792b11d1619ac74892ff1cd61fa4a0f8dec8fd313bc4a78d29128e0ffc12f8ba11ced014674b83ed101e0b2c0548051151a19ac3f489711cd634a46f68e91009a36bc278894e87db12f440742ef8b0215fc031840907d902be05782ee8ec31f043b046e18dc21aaa20ec40108ee1072423c1350266318465f8ea9015a23ba420c15708ea4bd241bcbf917d20e0c61c48338d9e51fc44a48058d3a079a3edc2070fb50a8e3bc8361054620120d7c045035e10a2411c779012e025416648218ef211c403982cc900b22f4094443782e21c1421b47fb8b0a1652370cea30efe1b82161c73301f60b0a3f3ce5505191f4652b8c3517f2419461247b99f1e448c81b9077223a16f422047ad809650dcaf347a588ee180a006c00d140d195e0068656878b00341e2439b801a0e6a15ec00d0579061600681848867003421942c3801a0b0a0d8c00d0361092600682488f47003448342ef801a0bba33ec00d0cf9074600681d08f430034457479d801a406213ec00d04f91e3600689e88f0700344cd46b1801a1ac23bec00d20051dc600689ec8ecf00346804765801a403a333c00d0ccd1d8e0068fbe810f00340434761801a3ffa179c00d05e51d760068fe68a8b00342a2475b801a26aa3aac00d1c3511ee006847a8e6b00345524259801a096238ec00d1805178600685e08d3b003434e4703801a35da304c00d0c111bf600689508a1f003428746f1801a287a253c00d094d13fe00684fe8ddf003451b46e7801a29fa371c00d0dcd1b860068df48db700347d446d7801a36f2368c00d18b51b2e0068f08822f003408b46bf801a3bca21bc00d086d1a460068efc8cbf00346854645801a2982321c00d18f918ce0068a908c4f00346154625801a31d230ac00d18ad18160068a0e8c0700344e545db801a32422ebc00d0ee1172e0068c8a8b5f003454c4599801a309a2cac00d17450da600683688b1700344f94587801a27d22c2c00d12b115760068a0a80170034005454d801a1c72286c00d0cbd13d6006869089bb0034473410f801a043a267c00d10450aae00682aa896300343f34489801a1d8223fc00d0eb511d6006870288cb0034377445b801a1b2a226c00d0b3110a6006858688430034666441d801a477220cc00d09b9104e00684b08807003421043c9801a47fa0ffc00d03fd0636006818c82e300340b84129801a04a21dec00d15b50e46257932a865b00343bf870509b90c4e41e86a282732efc09c8a568567003433e82b284ff00347984175801a1aec1aa817504fe3c1c649800d02ea0d5435d827f1e0e1de421089271e6909fe006877902ea47d435d85d504fe181421089ea84ff47d42ea877902ea0d543be839102824b2c1de827f06261ba41c29297047224ac226832d1f6d0ef63be92cb0ef20c1c38388d90b090c4e1c8847482eb05d44b592ca82eb0e440ba813d0a2647d41aa86c906260ec486e90fb21fa3e1c79685b504e643c4207806311724f4c01791d920dd0c4e96591f502ea1bb413f83bd072204f41aa83170d920c4c12f90dd21fa41bc7c3834d08ca1b12189d1f512ca003496591f502ea1bb413f83550d761de418994a111c6) (ReplayFast.packedGroup 6 0x9a111c18d03b200040138f170f22356c70e83ad00e601142df95331e9e05843bc818504be378401684ed194106360ec800104460f8c7708e01031a05840b4882f1b863af43e688351df5088e01392ff1a7907866e481bb07aa3c3205cc18501710766a0f80268377139cace88a681731de402280b8831b1f7c0138779008a014405cc8bd29ca208425a408d806215f42bf88a71022476c42184c70866040c6da94d3062e0ca405c4005822a0134002802d00d212da002c04d022a4cd419180d48003203c01e83df1cd600042038e908003000474295b90062203c013808d008a061497a80d3000a01fc3334185814a029c3014005800a3a42046c005006219fc35386eb0dd23b4c1378d5b103e00dc3cd9219004e097c95583fe800b00c433f85e30b6e171c3ed878510f60014353808d0d921bac2fc83ff1bee52ac69940058fb61e1443d85e3101e009c00285430cb212f2046c02700621a9c95586c904be17e2002c25f0d2e0272000c02725fe001400081851b85000604680052b36213442287b5103a16042bf818d1df6171c00083f2831b00f43ef408d800a023474f80310d0215fc2bd86a70a2630ea046c0050062009c0c2808d09c63bd42a48ed9021619e4219884d0fd60c0c1ad835d26d6392a0c2c005097e0f9c013838d030a10cc42688450f9a207401385810afe05840b183fd1a7a3af4700806304da00d41f98593044d0616018857d0afe15ec74f91bd29461f049e58cee81732e246d3408d804e4bfc6e14005800a137c27384bf011a10cc422881d030902361f380270e9207640f0873f017200dc20482ef00c6207c3c2879b0f9a204443d818d1a9a088c6da8ddb043a06ec0278da304e233ec2a187dd011906ee414840907ce009c1bf8229046a06ec25a42358afa15ec65d422980621cc42bb41bb847606ec1ca86ef015622ea111c027006216042be857f009a0e34758821d237a044ca5182230f824f2c48f8ce083bb009c2d682350f150636013818d071a00c47a7896d1d610636018857d0af620a46f08db51bb6199c374821d096a1c8c39586c706fe32ec11d8632817306341f3857b030a1e1443d80b90b6e101c2e38161105212f40b4837f0cb236ec3e089ad0be506360138d1b071a355205cc031017208dc0ee8d1b122e34ba05cc031031a56b471e8da7122e3892002c00510221e14421959b03090016018857d0afe02e4acd84c7098a00142cb867307b6101c20481dd0536356a0eec161105200f46f040b9908a207405c81858fb6061401881dd2b5a38f40b08da683bb0bbc0ee8d5b080e09ba0eec03d0f5502e6422881d05de0d7c05c818d8f5600f46ad40b986be211440e8185006202e438c8e3d0f2102e61af8845103a061442687cd004e00f471d85e700e2387466985bf04be463201ec0310dd219ac462403b89ce566a013d5b90afa15ec0138cbb085e15f42bd8ce9004f00ec407803108de063401d803d101e00c401385230a9e02e42bd857f033e333a013c1dd0b0215ec0c68cc50afe333c01e87bb090a07c401341dd8af606342c08cc50076203c01885210a4e11ac23484f50af6335c2bf8ccf0f82317c018868f0e8e07646468345114106360c695b91ade15ec05e8a73079e2a3a0c6c57b007a2b74adc803d0af606320cfc50502e100ee01e95b90af600ec56e818d95aa0f3c572403b807635bc74581971b5d00f6407803b007a00c40e787330c8612f201ec0310e6215b401894e3101e56e41bf8d9f0cda143432484650ef20fac1cd403b901e12d401e803b071200c4adc87311af215dc224880f06fe070c07d83d504520fd41ca403b831a112401e880f0076067c98680b903e216042bd8cc5006219fca028484833f15ec224803d007619846398cc9024600c4347874503ba076439f8cd9033e00c40c6867f0af627642c08cc5022a4a54224817f08a500ee018818d0cfe4a5408a85810af633144ec84490a4a00ec2bb84538b1604d448f403b831a1124292857b0b023314018880f0e5600ec2398604831b112401e8123101e00c42c0857b031a33146648453099a1c8c29e81f108de1eec24244cd824600f4224857b1992114c2c08cc5031a203c018857708de0e52229d33b0af631cc018868f0e8a07740ec873f1bc614dc66c819f833e2b72224c57d0af633a4adc8cbb085f0f3c6684389ab7235bc22484531e4d00f6018880f0c360e2401e867f252a4fac266852d0a5e03ec319846b085d00f6018880f0c3600f41c4c7290cda18c201ed5b9101e00c401e84d108d60dfc30d83890e661c8407d863286ff15fc2bd837f19710e2640780310c360e22268c61b154e0e263218630807b203c294803d29c5067e1c4819e86ff15fc2bd8ccf079e339a0c8d4a30d0246f410e924d26ee014c354837f274a0d4c0c893c88447088c68644cd8cfe51da245c61b1e52008c91f44658e6219a433186e90c490fae30c873109ea1a92137c3eb04de356a219c679021a1332217c65b0c090b0e37482c287ab19fc3988c1507a637ec33284f486bf101c1af87ec875b11bc018426f8b0215fcacc40a9813e3732028c0ab015201420c6c57f0af6333a0c2c5810afe4f6204fc50308d2338a028ce4b2b7e3b9a01dc4650dfa4a84282852302e100c61ef8e6b00623a5c2dd805109fe13ac7458e970b7600c402884ff09ca))))) (q (q (q (ReplayFast.packedGroup 6 0x52dc00e82b5059e02bc3318649151619645419077224244342fe8f8e823b192c0a48b1f00d103564e28b790d9e36aca7c40a78c361de43178737014e192432586470cc652dc8f4843b24722a9c49d8cc7002a0f84570897b173229b45e68c6f015e31ea053c62f0c361de432288eb0986175c33840a587c201a2051c77911b24764149408d8b4a272448e8c8514d238e4496886703b61eda018ccc114e62b546408b9f0ede123c0ed8210805f1de401780310d4201463908656806300c401787810db2012e26e863680630144018802f0f021de415a92ff05a20b2c16986e925f651ec3ec85ab0c8e1a04606804b25965372025c693013a01a4ad38cd300960214a2240518dd600ba025c6470ef2012c0518db7081500f6221898f1c2100c63358665005e143427a86eb0e420eca017c0a70062014405280d5009a00bc332866b126a4bfca0f809f011a0d0406b818b0482121c01e809d0faa02ae59f809d0cde3fdc78d8677216e2e5c8e284f1062e4be2053c03100a2027c97f941f0cd6199449a83570119029602886650cd600c449a92ff283e027c04680a5014e133a046ca010119027e0c292f4811b1e04149869100d1014697f805100621e042c8947b1226192ca0f808d06a602a404f828c815324d472a409f926a1162046c0510f0200c4a3d80930c965244489941f0b2216ac0b4808d013e0ca412b409f981a027421a809f004a4f04958871a813f027459e408d80a251ec48981690f0200c4049864b2922507c2c885ab181a1b24046809d086a2c0404f8297165a0dd4958802513e2107a04fc09d0cb2430c86390bf21323dfc833879f27821802046c051006251ec32589352a250146331831b0ef217fc50680318f021de497f862f0c5623ac01886f50d5e17fc0ff86630cbe238c64d88ff0d0e014403481610ada2822028c33b14ba1aca018c03105a618bc16582d125fe0ad43c083410de60ee42d592fb0c8e024c02892f32b0a13dc04e84a31afd014660686f30ef205a4205804b88863b5c7084031896a18ac3c087790cd6285424382cb05a24b6c01880b909ee134c04e803d86823c72018c62b0f021de43358a150682121c01880ed08b2109478d40318cca117431587810ef219ac50a88eb05a618bc16882b5090a1b8c9128169084a110c43e40038042181a000c003000200c4013c5d3000b1ba4303802119bd00060018001007a0d8a001c001004e000c00292ff1dc100160008003000a012c0b18dc88097076400080031c0e3c5c02581bb1e1a014478884ed129d0146018867f000a00ee37583d2800b00040018f1706c6012c0138031000a3c441c681e0800b00040018ec31e2e012c20a81d91c0e00146e484ed10ed00160008003006200ec78b804b082a0f340ec8e0704e20d8c040802729061de468e84471e0602ac002403b8002000c78b804b03b202a470340038096076401d8051092e1e4424d83df0fbe000c04683ab09be253a046c3df0fbe00c436986511052040c27691c8800701443c8804b07be1f7c0ec84970b7200ec04080031e02009c018808d07561b4c328882902063bbc72b408d837620a40ee89a5109610ca028c08d00a200ec025808103b216041d6809f023a3d3c7698f4707fe137c0a28f2b08d24aec1478b5a828b009c0258ed311ca37840268031053a3ad41b994a2823b027c1d6808d00a2012c74580a984e2105401b857d0afe3a1426f88a710222064421879b189a131a04fc3ad011a014402581d9004e16042be857f1c3a384c70b84150376137c6d1804d195a270c6588cb307ee11a46ec408d80a200ec025808103b215fc0468e1d1bee140c36f841504e6027a046c1d90096020401d811d011a01442bf83ad0a061b7c0548f4e823b1b7c16c408d80a200ec025808103b215fc0468ed30a061b7c054c415013f0a3c5a1408d80621944028804b022a047c4d2809f0f9210543fb8eb50dbe02344c68e3a813f4cb468e84ed088e02a2028c03b009602040ec80310afe0f7c1d68efb1c023af477a827100a23bc428186510dbe13641478e2b028a3a7c18c8b2880a30f7c77d804b03b2380413885b9013e370c02881131d3e10cc42585c480a30f7c6e18027009a3bec02581d91c0209c401d80810af617143e1881b00a23f4c1478b16813f042c271940a807700ecadc408d875a00c433f85030ca2027c26a801f023a4c3497684008077012c0ec80310076125c3c886eb04e210540b1882903760eac33f932d09da0f4c3c5403b806216042bf83ad02c602347a78de109da00ec7a385030ca2337408e8471099d00ee0ec8e1d004e00ec42488152022111c1d18f2a811b00c40b183ad0dd6012c0c68e850376376c26f808c831b140c28a404b83b20004018857d0af6063402581691a861eac68f8223075a058c6aa8d1b09da256c40a88610ad21c5479e404b8002009c0258d33093602e4761404b831a076400080310096350c3d58d1f07fe0eb46aa89a50f96205c111895b202213b46a886d31a35088e3d580011a860eb46aa8027088e0e8c6a4404b844606340ec80010062089c1b1849702c220a441a87c3108600ec1d594390a0619447a6811d0f4a012a113c001044e569411181d9000206341138e07004e061401888350f861f2c42187b300763c3411484ed07aa3c42114c027008a160c06942278172) (ReplayFast.packedGroup 6 0x1c05080d50efe192c26140d58142040424080d50e6e15ac38a818b14ea06e4a0f95bd12724ddc48741b9a22606e44c993370482076449c84da837352945bb41018ad6355c96d843881ab1a7c003809300fe53b410687370ef209148bd81571046025401680ef18fe1c94396862d0a2a18cc71488d28143078400382e50979024e05082150732024c0ee80d502c6001c0c581b90d5a071407f8101090e0d0478d85ed112230041038a5a820306e43af81630126085439b8e31073208340e481011d41071639b825f0ef21c5491985db0896071454280ac8373028410a80a78c8a0e64a4640a1842a0e5c1cc809303ba03540b1800704be062c39b86290042028432286490cca192c05381b881431de49c68a970c9a121c98380a0842b364c0498163039e1cb43928ecb03ba0354003862f0c52008410a8671274219240e7853f15a606f410688b7045220e210ac7790cca08520a2c1452075024e0498d928423435489190371c8a440a049c0d502c6001c3bc877f0c5e18a401092ff0422084c1cb8727042a199432580a701264d540128ca2842b18cc28a4213a5fe18bc120877f05c2118c9619447125e12cc17f4211800e4bfc3178935004218a43bf81dd02c61de42b587370e4a48d410884c30aba18cc5fb8213096a3c943f342118c921994325949101262a0c32941dd83ba364c00380d504ea0a0c33284b5036306c428a41dd9b261dfc1ef800705060a040b186712742507c0788649258a47645418015224640dc881935309e232fc5ce41c59b2a0764890912320ee40dc91185b5007e286c86a41b9a6a22a0c056413b8042275206ac357000d02de09a82cc815b3aac4d0912320ee3fd488985bd1895001e0ee8007016e07dc0bb80ac816f001c05681a70c0902b60038163015a077411a81dd015a001c0b08b7314762e04937829e815b001c09d81a90c0a04ec1cb8007037e02dc0ee925f015a271409980d4815b02b442b40d582760e5c06a80070e5e1b9c39381a9038606d405b813506c21b6c95986cd00f6144c368805509c104ee0ee800724be05cc09d81f702ee497c3bc87ff0c3a02b410a8fba82e7069c0be8a6e8277181400340d583ba001c92f80d508c64cdc0d587ff0c42181206ac0070352181400381a9036a06fc3ac87510ebe02dc0ee925f0ef207dc31080d5138a0cf403d8133026a3c1c48f8c5481ab108c36d40b782c6001e00382110e5e1c9c20c860b000e084439386290f05001e108872f03ba08bc003813b04220e5c0ee820d0282089a003c0b7000e04ec111821106fa07746d88b7901aa0ec47238da081ab0844111873718a636c418b8f5704220e5c1be871503162c2458b8b071952200c3fe825702e617942778c6a816f001c09d8317044608441cb837d03ba062c04e80b7242a36c45bc8c530e6e03547ab86d509de179408383291fed03561d88db70bdd02de111813b013a001c10881dd016e1aec198833501fe083406a8101872e089a05bc6450421001e09d822304220e5c0ee81b9035a040400385852a260bac3864007800e07741088397044604ec0dc8101035a08b43bc872726d61c7432286db0a724b6c53a83ae800f088c09d81dd045a08441cb81c5016e0c5c1be871503162c2458b8b0704161dec65488030ffa095c0b9800725fe40ea003c26d207e409c81e895d112622643f287cd000e21ba136c10904da44bc698907e84db179401f82be82e7436c816906b21ae16f427789af0b3e1f240b9878884af0e5c583837d05ee489c91588f71629040604e80b706fa1de45848b1714562c1c080820b150e1c7457f8b4726862c6209dc21106fa095c3ac813b016e06e40d687fb013a040631d8b09162e28ac654880b10121ea444581010cba2c3c3248b188277077411782110e6e095c3ac8223072e1c540c5826d051e0f5c2ca92151eae007c6d88b7918a60c342da84ef143604ea147c22304220e5c0ee809d041a07240bf9375051d09b6718907b1ff20ae4862820d05b5095e1118211072e07743bc826d04ad0a3e5848b17160e2c541b38afe84df161412d42578e4e191412b809d150e2c5c5158b19160e119c57f425784ae177412d870f17bd09b63388487045e1c9c322862911d601ec1ac8f1d1766041a11dc3df2489088e108837d03ba2dcc51d8b811952202c4368b8116e62ddc252934e842307741088223046b2dcc577833f068605d45b74223842207745b98a3b1702082c3bd922d101621b41118b83095e4fea111cb810efe4b0c5bb8b7f094a163a108c22306820774117820d04520844120856b25fe08d403d86cd0a263c1211ad5490282011439a422383ba08bc1068223045306f43ff92e9044f187433e82b08447077412082110a7e15ac97f8223089624e451f84db2489088e10892ff0ad6511c39687250a7e077449a822f0c5200bc11190ed205e437c6a284f10efa126451f42238ef20d64070878317ee3d1404e421183ba090449a820d045e1de4501846305c24a8c0e582cd116e11d4022936b03aa08443bf8403005e1ce440987011ad214c428a4211889612f438d41e18c5e12f20eec07f0c5e0f7c3bc80f103b718b422584bd172603220ecd077206e30a489141bb97ae265ca9841859b12111431e8b8c828b159492240a78cca1d440538144829329c4802849d1ac5051630d86370c92)) (q (ReplayFast.packedGroup 6 0x168c0288b92814713646479222803b007430e935301623eec302401d837206dc003861d055a1c1c9a980b1003a00547dd81df03761cdc1bb856f140a230c26c868b0eba323c30180a32a2506ee9a9801d002a086c30e82ad0e0e077c29d91d9036e001c05880231f76267c1f086030526041c7f28733297a16c40dd8aaa8373187480d41b78c3a4d4c0588fbb099d06d62da82710a95065e89082731f1d06163608ede826f014c3548007026d05ce379806882bf00841464155a1ca3e3c81b910311ca4472068cf3901a105462ad8b66829f110c7b78320829b1dcc22b40cf8c5e033a0a2c0452a6505060b888ff0d95033e00380d680b3033c02c413b9566536425588da827341dc0fe903681a3054c0ae84750ef20be4068807511a9040601080e78dd220f416186a481ab28ec5c08b6d04123e74a2c40c3981e3afa05fc5bb25a902a646e806c808f065c81b401385ae0bd446940078026001c3988733041a02fc02380a9009a054414340a9a5fe08349518a03039622dc0bf8179297a511c0dd953f0a3230c2023c007008e0cac6304047817e4bfc10680070e661cc4054804700261de406192a3254a072c23a804502fe05e41e29399297a51a445f81bb0d9a36ca061c0bf00260fa205fc20d000e1ccc39880a9008e004c0e781cd250205ec0b994a310ae08d40b1884f16e102b639087290f1a1822054c047002608ba023c013000e1cc4399804726ee507c0e74047808e1de400387290e4202a43af81d08153001c3998731039e1c84394877901521a8406a80928153001c390872902e2137439987310ef216cc46c85d90159011e05f80070e661c84394873100261de402386a1005e05d41ab823f015207d4099813509e5011e00387330e62004c0238351028205dc0544047800e1ccc3988013008e02a47cc8021012502a695292a31406208a023c0bf000e1ccc39087290e62004c3bc80c30152011c06ac78d08fd02a639087290151030e65f80070e661cc400987790186092c06a8a0325d6409417840d582a21d4a061c7cf269207dc3a98a02817f001c39987290e62004c3bc899f26d61874630868114f61d9c12680ad808e0a2a000c00126bd029e00087bc814300040f1409ba06e030c7c7910d07e23b1c2e1403f807e3484838403f808600fc819409382c6035203fc20d0cfa23ba023c28d02aa057c50188230519004e03f83df000e1de439887290e4218bc31684bd00261a84485854d0a8a144c8878a47004a301a009c62f089601fc25e83df01e24394003877914c61cc41cc807b29da2acc88792c500e6055c0b08a030599001e3bc8093000e01fc31781da800f004c02a809b0a7e02840038bbf18322dec52b8c3317f2037c05f84a50ef61e9a003c01326ee026c00981c1038615ac0508047015a04042d48007014e0ab43ff40078b52004c04d81ab036e028404980e7000d0406a508cbf0c3a211a056cc61157a029e5c08b7f14762ddc5b88b7d094a57aa023c09b002606ac0db81c1038615ac29f80a10126001c3bc80a7015a3184905875b008e12c40fb82ab0ffe402c41c40ada94246fc65f836f191e01d417940a7814e026c00981ab036e15ac0508093000e16a438086bd0d1a02b4073ccbf060e08040a7875a815b07040e19397055a05346be87ff0de238d45bb8fcd08e21112053c09b002606ac0db81c1038615ac29f80a10126001c3bc92a1022a159426b85a918c2482c15693770ffe1d6c41c8047123e12c2009c09b0ad614fc05080130e6e24e422580a70476159426d8c611002005c011824107c2344425e8184814f30d45df8c1916f6295c61980bf1a7d004e04d8007014e2f3c1f280930efe15ac05087790e6e1c94314941f23b22fbc0de8013002a0a4472a8d1117ee0cdc3328145088a3062053c093000e248c3bf809b01421de4392862900420a2c14980711caa2fdc33286491506032204dc0a10126001c3bc809b014e02b43bf892300420a2c149807101ce274c38e86650c9203241f1903b0931039e10981ce815b029c04d80a101ce4d44003825f0316040491992ff089612f4056410181360284073903b0202489c47b8b7b186254fc09c41018136029c92a800704be1c540c58e2d095a12f410840e7997e0e5c4cf81ce814f026c0498007283e040204dc0a10372024c003809b01ce1cbc0d481b50e4e485c09d828b0b32029c2c28779066a04a407488d48277039c393872f013606e43bc84190bb6523432287710d721ad430d84bd0a3d039e231809b0126001c0e281d501ce174c7db813a83ab120c23e8cbd009a4e620e2c1b90979026e05081b9000e097c0c581c5197e0e5c791899f26a6077c04d84bb14ea3aac83b8993136a3fd20e2c1b90972028453a911f26a2430c8918055220613ac9bb953f20ee1f4415c8b7a8373001c01080070126039e9bb80d582c20a4a050c093000e028407380d5038a040409981351f62092c0dc84c0838b039c06a80070c96024ca0f8eb900424bd414940e7841a02840498007073201fca768463055e05e47b140d581aa039a0dcc1a9026604d41b0860481ab0834050877902fa32fc1cb82a901aa072c8b788d481cf3084073864f0c69040610681c91c6207c441192a881cf08340508093000e1de454382f1049607c40fb80e70ea607540e48097050d03563838e2e8143) (ReplayFast.packedGroup 6 0x171488183e520ed009e01183df004e017e02f8f8e804b009c7c5402382d20f8c8728161206e008c012910300ba012411985e70151008e0b09037004a440c02e8023261501761e6805d02c23d7c1e692c505262c2a02ecf5f00ba40da0c9d0772206064c99686df032a4b1402e8c44832b3b3403482892751064e7af8ecd1ef1063e881816f9f1e174c002912320ee16fc9d480030d921bcc87282890d8a1b7c3e4911d110a13946e241319bfa3e2c09891030ba60c14002800324463e3c89186c90dda447402080370b76139433a903700a64ddc0899397133a0d6c0fc82310d36444c15a91031126225c3eb881724d20f7486182cb0889018603091211232439401b816f224646f486a8319031e51743e9418fa73a1704702416f80c200dc4c34139a146440c7c78037062e04c41e3881123b617349ce910d0b82087a098cf8b08620ea2095c163206d049e0b190e481c7440c7c7841518150326281811509ae149459390d52246439418090a313f6247c302400180020c6485140a980ce428a053c295223a1bac35580071586026627383e52205011e7fa8123008e065488f829921e90106891911d004a3e3c88185bb0082440c88e84e70216258c7c5808f8ba6000a020c6c9088100968818041011e447404c91230b7600943648776804b023c88e80992246440c273810b008200e4053894502ca17ac4ab8517087a009422281af1ce5029e881911d04be0a1409890768133040475f408f858e37f4881912309e216ec0b490e50082026412f93f31b32400486a85d5011d026683b910302d24394766910d134a02643e185d523b6428c05385cd04d6435204cd077220626943e587b3000a448c2788131223a52b4081810921aa023e34581c10005017683b9103134a1f2c048805d011d024689090e50f3241dc0918f8f052605549628f4b127e25d4aa3910d2146140c3118c68811f41dc88189a50f92221404791230246024436480992a8e139c88e867f07a50266881932d221e50e4098911c812341dc88189a50f922214890808f22461f143c387c3108616fc09185cf287250dc88e84f90216139c09c84c70992167c2cd85510bea447c32c8d9e811f4484872910320ee16fc367869509e2173c88e94391e95017689090e520ee440c4d287c9110a16fc02085c100ba448c367883309e21a6432c87151a75017683b910300ba01cc2ef828b0132005c0988651223901762e786c912fd003e03390a321aa0d04084825f00ba0a4c83b80210baa003c88185bf281613c4702912280bf3e2c90c910c801f019c851834100ba0a4c2ea802120ee3e3c0919151000a1b2489187b925fe16f436f8ff5001e443202ec25f00ce428c13c83e522423e3c01990d50212048c96291030b6e0c544c484e72a8e448c88e867f00020c5c02f910d00ba22e202fc9fb0a06512c18e8480800343540849103062a048caa389892246139c88e867f28ae43d427680331cf6000409387af0fea0d3402ec6c907a5000601981090326063c0ca80010f261e5c3f287f705fa0d34481834a8003023c048805d00be0002033d0d50682042412f82370632019c1488f8f051200840198061039a1e4c3f9808f069a1b241f2954080cf435411b834104be019c145907707c6029e18c9103134a1f0c8ed87e50b9a35948868ecd2239019e14291210bc60d0411b829121aa019c891874107c6440a033c5e3068208dc148828b00ce435418c825f07c6440c3c7910d06722f62033c0a904ee428c14090e5050a097c1f1910309ce447433f945728e643d48818041224216dc86a8e7b063204242e4834d0fe61fe43fb91db0fca1ecc43f8fe904860bf409385f500ce038c31f816f06ba064c05387e105bd02a609180a907c6551a054c28121ca0a1489082772146435405482172146439486a8319019225fc4668c3f078a36fa064c9a317b102a609191231b2a0f0a011c2850502048c13b80490046447c0cc80c92246244c5008d95025653f461a8a5717f230cc61c839106fa3b8a011c285050206f40ef868104ee47d4188802302361aa43018723015213d20efc6c904ee0a148908281224616d4051911d021613a434a88970f660f8c881804102590666340911f0d52001c39990f50146066488e84e3158506f69d280c882571c5c3e390f4824b40ec95084e0820b1c840de40f59fea448c881911310b64472079cac117d62ac205ec74f0eae1d7c9d6848881531de446980a8809f013c9cc40a1a0da439c9fe90ec81171754002406b8baa086436b86e0808f011c7fa40398b42000a008c31b0832000a007c20f00c602041df825f00721b248c69471081a022c1a787c30f9610243d9800f002201ac72b810907be434a035c039024a01aa008c011025602f40ca8c491991003e364825f231a1f243fb834d062e1f2c3d98039069e0e9c04580f301ea0a2411b82f703be15e4007812b020a02840ca87ef10160c9c39d91c283bf0f7c911924483bb29dc53c8a7314d226dc5124151abce192455440fd81fa2d440a88b6883b72aecad48b6b0ac22d820cecfa11ea105de0ce817683b327dc9244003800618320eac38121f107464b3847c839b476c3f28d19273907164f082928383144c94841bd8e5205c20ddc7790b420dea0dcc1f11ec906de6bd897282ef066c56040b182ee1ffa028c8ed0c52))) (q (q (ReplayFast.packedGroup 6 0xa600b808b001d007e00b8027001e0014014808a802f003c013800502c6005c1f2801f0052018405440298a064984292940300ee181200fc3e52206009c007816321ca00040118f8f221a007c13c90a30dfe028c86a401fa21a009c007801722460f9488185bb00463e3c01b816321ca000412f8eb32241003e01483e50052009c81b80010046007c872800f09b2140c88684f91f1e00cc12f805f1f161e4c04d878504f24874851402980463e3c01390370002007c872800f09b2140c886806320ee0f7c8818f8b1229007e1ef80050002007c01086f30491007e81b801f004600a48918f4b007600d2014d10309e23d2a00fc001004e008c14182952242448c1f2910309e2038a002c01f07ca007c00290370002097c0118f8f2206551c0719121004209e414190a321ca0174033402585a2013a00fc0010046007c8918025052600843749150804b007c89186eb2916009a00fc3df000a40dc83b911f09de000412f802322063d2c996802102de3e2a002d11f000a007a00bc115002d007e013811501160f9488180a909d6007a002c00100460084002802522461ba40b19150804b001402a9103223e13ac0b1806a800b008c000802100aa440c88f825f1232241406190e52146448c2758005027204c486a831917b1007e89180178cfe04da002d0a31232015488180010042178c12f80231f1e13ac020400187be024428980252206009c0008017000a448c275911f09e240dc41e860f00724a842918782800b1ba40028313297a0cb43074017804e024428380250002011c00b81030052007c08a811f028e40dc04c803907c2440caa384f12246060413e4091804e13640488103003e046408a85150133008c7c790370066435400086e90de633d489180bf21ca55c483b8f79202a428a048c02709b2000401192910d0e20f40f6831b0de60f7c08e40478ba6140ca0183fb003e4a44343883d12ce0c6a000c025013240dc05380010076448c27880468077008c7c7912120ee40dc01385c50f9619fc328801707c2024401d95468003009c053850309b2435404c90372242008c7c780bf07ca0a5496290e50dbe065c00040a78132448401380231f1e00d405f8295014e09cc87240bfa06e009489183e518b1029e04c803500463e3c890910d081e009c04d84f927e2388a04cd24d0117058c091403580463e3c89090770b8a1f2c3cc803515963b6c8864061a246014c10b9121004e008c1f29103258a13ac064911e804b009481b805500c24934035c027004601ac0c98f8a80d7440c01190771ef24cb2030c12b004b009c0118f8f006600943d88061025a042486a8b11244648ec1948f7880c3009c030802700460f9407191210132008c7c7803322460f9405388110f0a038c8909103004e3e2c886898921aa136427c8513243a4ad48514025811620543e4802700463e3c83b806b224619fc01285c522421ba41f0860f0d46005c002832d297900960118f8f2206229c6918025224101ae83b87c9004626bc565923b00d63de2045c81500463e3c019808b22460f94053c0270046440c07183c722423e2c04cc6df061e01a49d4408b804e018614a802307ca02a4374886280bb04c49e6941f15c1010609c8060804f44740118f8f004e448c33a804120ee00d42de805d206e042c274808b0f861f2c3e488430f662214265812f20c2145c0c585530e2a15d488f408b80ba40dc0209077004e448c0118f8f0d8a26bc872825f159648ec035c6f3256901760b1804100d60174023406b80463e3c0209077006a009c891911d00d64354086808b214648ec11e8319024d022e011911d004e448c020805500d643540b1910309ca41dc7c790e51ef24cb43628f8b0f8626fc796406ba23a009c891805522061394020802300d6175404c808b0922058c7bc408b843a015457084450c3616cc342868903fe50ac38a8737011502660898055220641dc011804d02c63de49968f8b031e01f4ac28fd300424c9c32a95a280d7448c02a910309ca41dc011923b02c601a4144849326590106a0f80272246010481b802307ca447488184e501c6448448c921721ea3e3c01b867500d6022c38a80991f16302a04cc5d300061b7437684dd0f3a18c4162802102e6197c9c4408ba23a448c33a80231f1e440c01b84e521ea01ac2d380f51f16186c2e98d3929821812035d123220616ec88f8ae11b9e520405f4041804e01ac1f2804080d7009c891911d09d2008c89083e501c5009e88e802700d6022c0538099206d029e02a8023249a029c1488217078a06449bb805322064b1426f911f030a055403e958527060f2457682e701de0b0408886f10ac643d20aad121220616dc0118f8f006e4b140c88217078a4394886815501fe4ce45404155a49a097c72940a7a49a1ba401088c4811701ac872911d004641dc7bc80a7206e048c02a86e922064e9486a89a50f861f946b283190116428a091c05d00aa440a053c02320ee01ac09183df02a901ae013911d02c640dc273804787be440a013c023004e097c03580472476022c565404782c640dc9558047014d01ae01380231f1e43940cb82670dd2428c9d2825f171e1a4c0354027804e40dc02a80a90dd2058c872829b0cf61a0413440a98046038c8904027a23a042c0118f8f006604b43d787b10f2a1f240139121062a) (ReplayFast.packedGroup 6 0x1f8c07240bd82664acc05e91c68177058405080ba817f05840508290816f058405080b701770a4405acf2d028602d205bc16101420a4c1f290b6816b04cc09a877900fa561448f80b681531de443c8752814302843bc8133026a247c0108a7501520012050c0a10c0902ce3bc891f00b902b622580048153008425e40a1800e028401081f103de208c0d381a902fe06ac87c8943097a3b52050c13502fe05f40d5802107c23afc2f188370ed620c422585410b12219442c80a101522ffc289957d225902a61c18bed111e2932050cc4117e2147425f84e081230ff40b080d10511022e3358eae808714e402140858042089203cc74d03f501c609f816a80db09ec598406783e20792032c3510375013610c825080870cbc36d40418eae142a016c7030779008e10c8238802701343d140018002007c016816102d2010495f801307c614540118503008601ec74c4043868e31446054023807e13f49228347205e43b486f90eb21ce02843bb85f11ee5000600f802d20021de40b0816900824afc00980810a26244c50083e3000201443c086d107ae49146278fb9107601c2000c44b097a000200fc02d02d2004c0b087792a520f8c02185130dba1bb418d803509ba008c366801e808754a40b08041257e183c01c860d0cd2174404f86370bae157423c8064805b05a402081751f5a01044a2815702ca00b40038de900ce02749948043096a2a0c0004043a5b603bc6fc402d87c601040ba801301fe027c0b08169005a127c50985f1221244bc81e84f1018101063bc81690026010402184bd008b18ac0114043a61605840b4804300820f8c00980ff097a0ad4335862f21d632542f8806680872e549858e5b008203fc25e866b0c5e019c2f8807880830f8c022862f00ce004c0b48779008a18ac011806d0082055c021402380463c4a021c62b0ef23e8c03d8f5b0086443a036c045008201b404280eb0002144c1a493d4810b01040ab816909a637bc04e802300f501b6022862f00cf2c245158b0b010a2c7458682070ede0bb455084a12386159c492404588960002021c02325690106985816102d20ad400983e3008205142028c9480830f8c0b08169205e251415a8013008601040228aaf0291011629f8d86808711446828e2113ce186c79488a322ae450c2279006808345748a093b92105007e22580408027039c0068043002602745a38000801b004c0068945200205a43bc81010086004c00f86e50a26019c97d8e23261601143d6806d1e9a180c01d8d790a69007e04581010026027400f408b82d21de4080804300260f8c95f87a1013e18dc6f48045013a186430b861d0d62079c132942f01220fe457b407196062cdc5b08a3507762d02021c0430a1a004c00686a88087004c0068c14802701c40b48013011638f402186d909ea04141d940138432168c009825a80871aac39080710e52165439980fb07c6010c0788a62808701c40b086970bce1c84394859507de1ccc07d873102d2004c53d8064802716a43408cfe801b05a40098731001a001c4a294e502d21ccc0b080fb015a298c03d809d03362a82009d2bf0e6603ec00680ad0e620f8c04f8161002602941db806a80273084032400d8e6603ec39080070e521cc41f186eb0d421ba436c84f52616014413f800d08f623740099519013a0ad42e086c901f212d4556918b212646ac8cd8043080e3c7a033c0e7182a05a403382371b6e02a431586ab0f02029c42e83b281531de46f486370d625212033cc1502d2039c04e80a900ce3e02057c3cb100a2b02054c09d00ce007e132862f285e18ac0ab87790a2a1a8c7d9850d003d019e132815702ca058480083e301021de40288513005e15b426b80a90d1e019c321880481531de402881db1e2623c43158af916c22d3c5b28a350eda1efa022c945014a00546c8402da9f23faa00ac0d90c36005421e8779005a0fb43ab87090a5a23fc47180cc805b186c00a843d0c921de401684690cda178415e88eb0a2900b600a861b0c6e10f41f187791c4e05840b28157005a192432c95370092011404e80a9016a3b44a3d8d4105da01ec1ec40a98c9251ec32480150c3618dc21e83e30ef2389c0b0816502ae00b4a9b8049013a011416a80a903125704301807b08ee2f0a054c37d013a05843bc8e2701524c1c29f880c81530274597819d000900b632487790cb2097c1458097012a0b4416782c5005a129c7a08263084251ec27d847707b2287455940a58ef2014400a8d910c9206c200ac015015e0292053c77909ea3c4a014c0a7029215642aa8028814f029c25584a51956155c64f40a7814e156c24e8a78814f2a242ab8a7c813702ec529409999f2180a048cb5316b203f42af8e371581022e009951280ef26f4385406b800e1ccc2d88ac080cf28c45a98b5901fa2d4410486f91bc9018e3838bf70859018610182071445017625d805c80bf2a0c002405d94ea0012027cc631345011e719862f0c850106619829f17f1008e3358023004217fc28986dd128a1e043bc8487150619240a081ea80771adc2ff8ad0806f247c01691e3016604a201ad03b10e24912019c4870896579c5414029800e2b0200bcfe116f5003e06a80fe800b000400280290042003c6cf9122801f003c02a801f00463e2c00b803321ca3e3c886806327a641da019c163001d)) (q (ReplayFast.packedGroup 6 0x1c04380350c4a0f7c070803f015500d600384b5090e05d40658973073a04f4063814e805b009c0b187790c5e18ac0168055090e104c3368665096a11a4033835511d625cc0b8809d06820f7c3758513006a1b0a033c4b508e208343bc88131266133c165836b14650156106800504ca2a0c25183b9011e027448d807d0bbe46e420e402d805a015400284a30772145202ac62f0826121c1a080c11e3500b6315862f041a009c0b183410ef2050c28983df1f661934a178055090e104c33686650e7a4fdc051802d00ce35fc3378b4d00fd01560028a83094600cc0a48eff0ec9009e0b1835700420154106806b004e01bc041938d000a2a0c25180b502be01b404884830eca07dc05e85210a22145205ed30705a601fa048c0911e5902d6a0f82cf186d020e037802700d6015410681630ef2001c0028de91506020c313809187be140c92281488107022c31b406f804e015410681ef03e205fc34e882700bd009e0358055041a062c010835706a2058c2438665096a001c037808303de07c40bd817902fa05fc34e8027090a0f7c048813d018e0db2048c007031600841a080b5283e09d411582c5039e23d429f814b06da35c407f876b175654ac9c5854717aa2fec5f18ddf06ba024205ac15f00b23f4a041c06f00aa001c25a8487041a00841a881630682071c03f941f25fe14fc0af808309520b2c644873c80df015400384b5041a0d4403782d3283e06b4041815e80df015400384b5041a0d5c1a8816300de57040be93d10106057c8ec8dd51a563832041cde9089a03bc267406f800e12d4332866d041a00841ce862b05920b3c96d815f038a01bc0e4844d0b321774389890c80df07c49b7406b80aa0d5c00386aa80ab0d5c0b1806f0c5e035c1ef80550e621a9c2868ae100d5015603783df0c5e035c01080550106336a02ac06f07be18bc06b802102c61964509825f16aa3f247f78ffb1eba3ff402a81b50b6e3f542fb861e80df00841ab83510cb202fc33680051ba2030c0648a51017a0e94ae382d3016a0b3c644806e819302fc33680210191030e1ab86aa817f0d5c3558021017e199406180c987be4b12061c0bf0c9600841ab86591c2202f41d295c7059e0b4c0e2806fa7ee01ba05fc4c300420d0405f80c3018e25dc27d82a11e6e0f7c39e8e9d038a507c4f240c787be35c2061c021074a0e7c16782a1038a03061ef873c817f0d5c1a08060817b4fdc87e40619c22121c07f8bf314a22afc6038c1b00c224941da40bb9fda357c4dd40b78e3a0e9205ac15f059e3b52059d0c51ff20aec87c40b181d20312056c62911d61912045c5a90c362baa01cc08b000a1bcc0ac8167007218a41f6808f0e0a1a7401940398de600e2054cb3303a9028e6fd819e8143073c0bb409b86f23a1c4eb40938ba2000a048c3250fe21632041c0f32b0e026a03bcadf16c601da03fc017041a072a03ac34100bb005c12240559f923ff42788fee808f05a41a0873d01163e2a01cc0390c6d00f65108afb095628a2013c43f0ea9005e10681350266009c02e816300aa011c00b80b5012218ac01e807505463a04325842b02fe35640db8033096a3de4070403d802e083409a8133004e00f402e816300fe07c41b088b501060da2048c133026a02cc048861d000e18c2048c05d002e01fe79c804705aa009c10681a90b0a06ca03ac2c900e901760138135041a01740d4842900fe0f8420d407f841a04d402e81330166043a02ec05d00f712f4056405d80ba011c00b82d502b6058c97f806880bb04cc09a807b1f6220ec02e407b802e0b2402a8017041a01d6165861d16ad015601e8017026604d410681ab00aa187415181530565015600b81c302663d6416a8047804e493201ec163019605f400b8027026a08343bc80070d5649341f0842910c6041c3b48047054a23542c2803c808f005c1c9813305aa036c19180bc807b43b47de807a802f058c01e8017004e04cc09a8153041a06a40948361000e011c6f48258808f00f400b80270266001c1ce80cb008e06fc0e1925f0ef201540518775131643a44e28ba880ab320c959854100f643a2023c027007a005c0e181a90ef2001c0b185a10c3626148b685a9037e497c1ce835b0196015409283b71cb6269a01ec153026604d430e807e802f058c01e8027046a001c86e813d01960dc400b90ec807b009c0a9925f0161009e0b180a100ea024c01e8161052202d40488055056a001c065818b0ef2009c25e8e1908863b540028fed21f6031c87740278f0224c402388ad0d5e51ec33f86491506009a049d217012501d60509377012500f600380b7017602fc0a980a901fe00f4608823700ea2fe45278547177655f42ab850101be1c7c0d0886506fa1bdc3a186f90df649045fe8be305c605fc5c2407580ea308c28d40758416326411b8133026a1de41a280c303e2247c03a8a550182295cabe855703ae1c7c0d08a4d06fa30b2060c0c9177e030461240c9841655f42ab81d70a021c7c0d0886506fa1bdc3a19241275a22945dc40c382a604d410687790c0a0b3421f817f049e2f4c2a0831e807b001c07f8c990176054c05480bf046e04cc09a8779188e030c48f803d059a093c1c3403d8176054c05480bf016e001c0998135041a1de448f810f059a10fcac982a70d564fdc01e913a818730bc52f8bc50183) (q (ReplayFast.packedGroup 6 0xfe15a80050cd6002c32c8003007e3e1487590e10bfa4934836403f80520014236861b0cda19243bc815d02a61814591869d0a662fda01dc00b26321de404586490e0a2fdc090403796ea305c5288b1b17e500d677b919f082a4602018c3df00160f04002402f80161de4001803b008e0112008c011156500a625a80048023000c0328f3a801700bc01880110002008401a80290b221924a3d83e30bbe4e0c36f807302c201043bc809f1f0200fc04b81650016270440240318022000401a80210bce0f8c2ef93831e5a01cc0208779000618ac470803700aa556c9058309009a0e7c0588030806f00d42ef877911c218ac0088001004200a42c8864928f60f8c79686df00e605840208003006e556c9058309009a184c504800b9af235ac0b2800a806f00d40088001004200a4324947b07c61b7c03981610082512c3a5936506161aac59a8a08805300dc00880351e5a142433684dd07c61b7c0b080290b0e00fe9228c18805300dc32480110cda00a401a85e707c6177c9c18001004205840208779056a010c470807900aa116c5d5848c806f004405c84711d3a00d400083e30bbe4e0c02083b7104615da01ac011000201cc32480410ef200d43368e9d08e202e41f18029012e055c30182cd0a5605b40c18427073e13ec0544035802200040108003006a0a2a014c1710a1200a201ac64900220004010947b031a00d4008804900061de40b080411fe600544134035802201240008021000601cc0ab86490ef2059401b86410b2251ec1f181610082047c08d811708ee3354707941f016a0b3ca1380af02760282008c003002200841488035007e4ddc0088003006a00fc02985df270601f43248779058a2384644838f00860c24336815d006d00fe00880350bbe4e0c03e80210c9201043bc8003007e0b3c16288e105a20f7c6448365071e010c653866d009e13ec221807513bd00fe7968509008200fc336804a807f00d402b8011000600fca0f85df27060084020804f252e25da027d509044100fe2ef93830c9201043bc800305ba4a5c05b40358022008401f40118c9200d400186690022023c30c865f009e471406c4035800600d426980d8806b1924020800301d620ec1fa91c5006a19b422a4035801a00d2020c77900060f7c020864900b201a403e8d690b95016602086490ef2000c03980010042172c0288d69036101061ef862f0efe1de4001958500d24cfc039809f00a2058430a80410b5e2a2c71a8f4d0e4a1c8421b8503014223c4466405580060a2c1648c88808f116c4704043800618ac19b8f2f1eb500fe0018292807b005c94b403981020eea01ad58d25b500c600b82cd104608ac02c402f896a017a001c0031b2500b630e8200805301cc3b14027890e0032011c0291949006e00090b68033005c10680711242025c47a400382d2000a006c00d000605a4006c00107be0064034877911c2177c887800d0c5e2e5435293f721d90066034800d0c5618bc3bc85a3261e006488784d3238a24cc0118d03060e0b2427d950880332c2c3bc810705a20b3c02e81dd1f463db2006d38d0ef2006ca3d8e330d020f7c006811c8007000c25a8031000619ac02f400382ce00b431580270c92000c33586f301260fb423081d10eca14b448640038c9200b4315862f0006009c01780310cda00d404e82610eae00e41aa8019238a06e42674039868200d404e83590652018406384fb15722b1407f88070112016c2f885731f8500d617680c7161500c6017802d0c5e000c013800504ca37446af90fb1f0e507c416841701ee2942017c02d0c5e000c01382c9005e1d4433680051506099496d809d09a62cc42418aa903e207a41b483291ccd00be0139247005a0df4315862f00061de401886490ce2121c1cf802f0e2215cc21386d51b1500c61e8866500bd00be5fb824702e100b601c802f005a1dfc00284a30ce100be001802d01ae009c11787790cca19ac0188035005e12d201ac205017500c605680b706b100be33586650c521dfc06383850e0e018c1308b250ef900b60018341005a121c3358031074a25dc063402d805e07c40018e4f104e00d40168570806b00bc0f88827006a00b601c802f030e062442b800307160e84013822f007a265454f8495005900f6001838b0742009c1178d5e806b00e4013822f00060e944bb8427159231aa017cde900aa009c117834102ce133c01a802f02ea006413784b5158d00d66f480550006009c1a08167099e03740178031006a36940ec849f01fe28b401e8b3b029a2ce201ac3410006009c02a8de902ce133c01780311bd2027401a825901de12d2017c265005e214c04e40318346306c0189515011a22cc5664035845e2b2c04e859103a6214c02192ff1c9e1e04af38a9b173609542f88b78805b0adc97f9508800700b40038de908be009c01680350006001c6f4822f041a0d04017803f0cda199425a80472a7a0c846af809d073a14e412c922517c9011e1ef8046807f009c106802d006a000c0038de9000a00be243826515064c6412c809c8007001c0bf816302fa009c016822f073a04f4001802f0ada073a001cde90006357c0704035805a009c01a8007007e01566f4845e8017002c20e403f80aa001430d82651236027201ac027005a08bc106818b02c60d04243866d0cca19ac25a846908e2) (ReplayFast.packedGroup 5 0x7b0002121c005800307be0014010801f00d202145414005800e00040028a830c92121c006800904be002c24180e907be443c31782b5000653b4069800f002215dc57080231111001e000800515061924243947b271a002c019848303e2001c00b8e6d017900360058001000a2a0c3248487090607c4001862f00660f7c887862b06fa4e34006947b1c22006403f943b12190046005800507be0004243910f02c22d5432c82cf0bce20b487790fb213e113c9db400f84be0004243800b0cb2000c17482cf21de43c487d8ed513063e1a004c005004e0002003c001090e002c0a840058ef2002c00084871506022c31b8001090e002c541864900662aa43bc808b00061dfc382803b07da0292000c779000600a432480050cd619b400486290c5e0144067800700021a0c28a801d0c661c1469587070e4a06940598fd0800300140048007019e18bc3358003000200c46c18a131eba3fec1398fea8013005401483df0c92002c008848503ee000c004803d12de004c4f24009801e005401486490016004424280dd0002006c01b80050cd6000c145802907be19b4324800b002212140fb91e708ba1de432c82b500860024a6e81f51566168c1d9401b8002025c0078015005200141ef866d000619240058011090a03a42f38bef283e285c0178ab30821003e00a8029000a0f7c324800b002212140f8866b216e0584007801b059e0b1416885e7016a026c27d8c1e803700a43248779000a19b4335800b07be006c008848503ee003c02180e9216e031408181611a4a097c0018c51002a479ca6e81f51aa633dc2d183b31942395ca6c88db079e16940f9400f800a19ac01483df001642dc040801b00061924008848501da07dc0f491e71bd200b4707884117de097417d8175001d005600580050cd600a400891e707be301c5fa8bbd14a6307401c90b68023393c00a800500561de4001802505d20b3c03a861b00520f7c336866b0c92002c2bb80770c8600d450a80108057000c002866b00521de430d846d004a00fc72740158c3618dc014800507be0094236861b0cd6117400587790cb2000c15a8015001200ac01fd4ed012a0262004c25f21be43ac870854310f6220c3c287cd179200246618f8504ee41b2012c001000a19ac00583df00360f7c30d8029000a19ac32487790006393c15a803f014e280437b868f0082041c167924d004a01d41298577066638fa020ca2f16962cf45a282090ab6068201fc3df056a00fc5ca802580520014335845d001619640018f8521be43ac8708f3f0bfa16dc5e4906d0f0a0094408889f07b6290474c848b15f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32711 : (runProg 6 (evenMask 217) (s32711,get4 s32711 0) p32711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h88 h90 h96 h100 h102 h106 h108 h112 h114 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z6972,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4668 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5539 u26 26) u90 90) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6195,Z2680,Z2680⟩⟩,⟨⟨Z141,Z3799,Z7228,Z141⟩,⟨Z1010,(R (R Z4871 u72 72) u102 102),Z1010,Z1010⟩,⟨Z2027,(R (R (R Z5713 u96 96) u100 100) u112 112),Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4206,(R (R Z7523 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1259 u26 26),(R Z5212 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),Z5890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6570,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,Z7737,(R u79 Z656 79)⟩,⟨Z1503,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z6783,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,Z7018,(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R Z4751 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1873,(R (R (R Z5557 u26 26) u90 90) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6232,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,(R (R Z7310 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1051,(R (R Z5059 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2043,(R (R Z5755 u100 100) u102 102),Z2043,Z2043⟩,⟨Z2992,Z6412,Z2992,Z2992⟩⟩,⟨⟨Z455,Z4268,(R (R Z7549 u24 24) u88 88),Z455⟩,⟨Z1356,(R Z5236 u96 96),Z1356,Z1356⟩,⟨Z2326,Z5964,Z2326,Z2326⟩,⟨(R u118 Z3208 118),Z6607,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z695,(R (R Z4514 u96 96) u100 100),Z7793,Z695⟩,⟨(R Z1550 u96 96),(R Z5381 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2530 113),Z6102,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7107,(R u1 Z44 1)⟩,⟨Z935,(R (R Z4789 u72 72) u100 100),Z935,Z935⟩,⟨Z1925,(R (R Z5580 u26 26) u90 90),Z1925,Z1925⟩,⟨(R u63 Z2820 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z267,(R Z3986 u72 72),(R (R Z7402 u24 24) u88 88),Z267⟩,⟨Z1107,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1107,Z1107⟩,⟨Z2084,(R (R Z5785 u100 100) u112 112),Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z6458,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4336 u102 102),Z7645,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R (R Z5270 u100 100) u106 106),Z1394,Z1394⟩,⟨Z2349,Z5994,Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z6658,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4560 u100 100),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6130,Z2594,Z2594⟩,⟨Z3465,Z6870,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,Z7177,(R u1 Z91 1)⟩,⟨Z972,(R (R Z4828 u72 72) u100 100),Z972,Z972⟩,⟨Z1989,(R Z5623 u102 102),Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z6356 u24 24) u88 88),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4038 u72 72),(R (R Z7503 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z5166,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u108 Z3107 108),Z6535,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4392 u26 26) u90 90),Z7677,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1464,(R (R Z5294 u106 106) u112 112),Z1464,Z1464⟩,⟨Z2365,Z6030,Z2365,Z2365⟩,⟨(R u127 Z3258 127),Z6728,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4616 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5520 u26 26) u90 90),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2645,Z6159,Z2645,Z2645⟩,⟨Z3540,Z6920,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z6978,(R u1 Z7 1)⟩,⟨(R u15 Z767 15),Z4684,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1822,Z1822⟩,⟨(R Z2695 u114 114),Z6200,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z160,Z3828,Z7241,Z160⟩,⟨(R Z1017 u88 88),(R (R Z4875 u72 72) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2031,(R (R Z5719 u96 96) u102 102),Z2031,Z2031⟩,⟨(R u113 Z2956 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4220 u102 102),(R (R Z7528 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1277,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2223 108),Z5911,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z6576,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,Z7748,(R u79 Z660 79)⟩,⟨Z1510,(R Z5345 u106 106),Z1510,Z1510⟩,⟨(R Z2475 u44 44),Z6072,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R (R Z6796 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7054 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R Z889 u26 26),(R Z4768 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1892,(R (R Z5561 u26 26) u90 90),Z1892,Z1892⟩,⟨(R u118 Z2781 118),Z6248,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R (R Z7319 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1063,(R Z5064 u102 102),Z1063,Z1063⟩,⟨Z2047,(R (R Z5759 u100 100) u102 102),Z2047,Z2047⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6424,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4280 u102 102),(R (R Z7556 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨Z2330,(R (R Z5975 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u118 Z3214 118),Z6616,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z703,(R (R Z4528 u96 96) u106 106),Z7814,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5389 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6832,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,Z7117,(R u65 Z64 65)⟩,⟨Z948,(R Z4798 u72 72),Z948,Z948⟩,⟨Z1931,(R (R Z5584 u26 26) u90 90),Z1931,Z1931⟩,⟨(R u127 Z2840 127),Z6310,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z272,(R Z4004 u72 72),(R (R Z7410 u24 24) u88 88),Z272⟩,⟨(R u118 Z1111 118),(R (R Z5114 u26 26) u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2107,(R (R (R Z5798 u102 102) u106 106) u112 112),Z2107,Z2107⟩,⟨Z3071,Z6466,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4352,Z7651,(R u79 Z555 79)⟩,⟨Z1412,(R Z5275 u100 100),Z1412,Z1412⟩,⟨Z2353,Z5999,Z2353,Z2353⟩,⟨(R u63 Z3244 63),Z6670,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R (R Z4576 u100 100) u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R (R Z6887 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,Z7195,(R u1 Z103 1)⟩,⟨Z979,(R (R (R Z4849 u72 72) u96 96) u100 100),Z979,Z979⟩,⟨Z2004,(R Z5643 u112 112),Z2004,Z2004⟩,⟨(R u118 Z2896 118),(R (R Z6362 u24 24) u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4134 u26 26) u90 90),(R (R Z7508 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1171,(R Z5183 u112 112),Z1171,Z1171⟩,⟨Z2146,(R (R Z5843 u106 106) u112 112),Z2146,Z2146⟩,⟨(R u108 Z3111 108),Z6540,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4404 u26 26) u90 90),Z7690,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1480,Z5306,Z1480,Z1480⟩,⟨Z2369,Z6040,Z2369,Z2369⟩,⟨(R u127 Z3263 127),Z6748,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4632,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1770,Z1770⟩,⟨Z2657,Z6174,Z2657,Z2657⟩,⟨Z3560,(R (R Z6946 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z6988,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1830,(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),Z1830,Z1830⟩,⟨Z2700,Z6210,Z2700,Z2700⟩⟩,⟨⟨(R Z166 u12 12),Z3832,Z7256,(R Z166 u12 12)⟩,⟨(R Z1021 u88 88),(R (R Z4888 u72 72) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2035,(R (R Z5724 u96 96) u102 102),Z2035,Z2035⟩,⟨Z2971,(R (R Z6391 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z437 65),(R Z4238 u112 112),(R (R Z7538 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5939,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z6587,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z682,Z4482,Z7755,Z682⟩,⟨Z1520,Z5362,Z1520,Z1520⟩,⟨(R Z2479 u44 44),Z6078,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3335,(R (R Z6800 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7084 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z913 u114 114),(R (R Z4775 u72 72) u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1911,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1911,Z1911⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6264,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7342,(R u65 Z237 65)⟩,⟨Z1074,(R (R Z5074 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2051,(R (R Z5768 u100 100) u106 106),Z2051,Z2051⟩,⟨(R u63 Z3025 63),Z6435,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4296,Z7591,(R (R Z485 u12 12) u26 26)⟩,⟨Z1376,(R Z5251 u106 106),Z1376,Z1376⟩,⟨Z2340,Z5982,Z2340,Z2340⟩,⟨(R u118 Z3220 118),Z6630,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z707,(R (R Z4540 u96 96) u112 112),Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5408 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z6841,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7133,(R u65 Z68 65)⟩,⟨Z952,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z952,Z952⟩,⟨Z1939,(R (R Z5599 u96 96) u102 102),Z1939,Z1939⟩,⟨(R u127 Z2849 127),Z6334,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4014 u72 72) u102 102),(R (R Z7490 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R u118 Z1121 118),(R Z5146 u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2122,(R (R Z5807 u102 102) u112 112),Z2122,Z2122⟩,⟨(R Z3092 u44 44),Z6482,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4372 u26 26) u90 90),Z7659,(R u76 Z594 76)⟩,⟨(R u76 Z1428 76),(R Z5280 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2357,Z6007,Z2357,Z2357⟩,⟨(R u127 Z3250 127),Z6698,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4592 u102 102),Z723,Z723⟩,⟨Z1729,(R (R Z5469 u100 100) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2622 113),Z6143,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R (R Z7205 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z986,(R (R (R Z4861 u72 72) u100 100) u106 106),Z986,Z986⟩,⟨Z2010,(R (R Z5665 u100 100) u106 106),Z2010,Z2010⟩,⟨(R Z2910 u88 88),(R (R Z6367 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4146 u96 96),(R (R Z7513 u24 24) u88 88),(R Z349 u72 72)⟩,⟨(R Z1179 u88 88),Z5196,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R Z5857 u112 112),Z2156,Z2156⟩,⟨(R u108 Z3116 108),Z6547,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4412 u26 26) u90 90),Z7698,(R u15 Z622 15)⟩,⟨Z1492,(R (R Z5328 u26 26) u90 90),Z1492,Z1492⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6048 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z6757,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5531 u26 26) u90 90),Z1789,Z1789⟩,⟨Z2667,Z6182,Z2667,Z2667⟩,⟨Z3579,(R (R Z6950 u24 24) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z6997,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4718 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1839 u44 44),(R (R (R (R Z5552 u26 26) u90 90) u102 102) u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6220,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3849,(R (R Z7293 u24 24) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1031,(R (R Z4898 u72 72) u112 112),Z1031,Z1031⟩,⟨Z2039,(R (R Z5749 u96 96) u112 112),Z2039,Z2039⟩,⟨(R Z2988 u26 26),(R (R Z6400 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4260 u26 26) u90 90),(R (R Z7543 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5232 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R Z3198 u54 54),Z6598,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z690,(R Z4500 u112 112),Z7767,Z690⟩,⟨Z1546,(R (R Z5373 u100 100) u102 102),Z1546,Z1546⟩,⟨(R u49 Z2514 49),Z6087,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z6819,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R (R Z7089 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z922,(R Z4783 u72 72),Z922,Z922⟩,⟨(R Z1919 u102 102),(R (R (R Z5571 u26 26) u90 90) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z6280,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨Z249,Z3885,(R (R Z7398 u24 24) u88 88),Z249⟩,⟨Z1082,(R (R Z5102 u26 26) u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5775 u100 100) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z3050 127),Z6448,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4306,Z7640,Z512⟩,⟨Z1389,(R (R Z5264 u96 96) u112 112),Z1389,Z1389⟩,⟨Z2344,Z5988,Z2344,Z2344⟩,⟨Z3226,Z6639,Z3226,Z3226⟩⟩,⟨⟨Z711,(R Z4550 u96 96),Z711,Z711⟩,⟨(R Z1631 u24 24),(R (R Z5419 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2545 49),Z6122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z6852,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z7162,Z87⟩,⟨Z966,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z966,Z966⟩,⟨(R Z1948 u54 54),(R (R Z5610 u100 100) u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2859,(R (R Z6350 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z298 u102 102),(R Z4028 u72 72),(R (R Z7498 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1141,(R (R Z5158 u102 102) u106 106),Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R (R Z5813 u102 102) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3100 108),Z6495,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4380 u26 26) u90 90) u96 96),Z7669,(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5284 u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z6714,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4606 u102 102) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1735,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z6905,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7209 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z4867 u72 72) u100 100),Z1000,Z1000⟩,⟨Z2019,Z5706,Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z368,Z4188,(R (R Z7518 u24 24) u88 88),Z368⟩,⟨Z1248,(R Z5201 u106 106),Z1248,Z1248⟩,⟨Z2189,Z5879,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6558,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4420 u26 26) u90 90),Z7715,(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5332 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨(R u63 Z3273 63),Z6768,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4658 u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),Z1810,Z1810⟩,⟨Z2671,Z6188,Z2671,Z2671⟩,⟨Z3586,(R (R Z6955 u24 24) u88 88),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6974,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4672 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1817,Z1817⟩,⟨Z2682,Z6196,Z2682,Z2682⟩⟩,⟨⟨Z147,Z3800,Z7231,Z147⟩,⟨Z1011,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1011,Z1011⟩,⟨Z2028,(R (R Z5715 u96 96) u100 100),Z2028,Z2028⟩,⟨(R u113 Z2952 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R Z4210 u96 96),(R (R Z7524 u24 24) u88 88),Z406⟩,⟨(R Z1260 u26 26),(R Z5215 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),Z5895,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z6571,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4452,Z7738,(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5337 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R (R Z6793 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z7021,(R u65 Z28 65)⟩,⟨(R Z886 u26 26),(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1874,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1874,Z1874⟩,⟨(R u113 Z2743 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R Z7313 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1052,Z5060,Z1052,Z1052⟩,⟨Z2044,(R (R Z5756 u100 100) u102 102),Z2044,Z2044⟩,⟨(R (R Z3012 u106 106) u114 114),Z6414,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z459,(R Z4270 u96 96),(R (R Z7551 u24 24) u88 88),Z459⟩,⟨Z1363,(R Z5237 u100 100),Z1363,Z1363⟩,⟨Z2327,Z5968,Z2327,Z2327⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨Z696,(R (R Z4516 u96 96) u100 100),Z7797,Z696⟩,⟨(R Z1551 u90 90),(R Z5382 u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2531 113),Z6103,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z6828,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,Z7108,(R u1 Z45 1)⟩,⟨Z939,(R (R Z4790 u72 72) u102 102),Z939,Z939⟩,⟨Z1926,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1926,Z1926⟩,⟨(R u63 Z2826 63),(R (R Z6295 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z269,(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R Z7404 u24 24) u88 88),Z269⟩,⟨Z1108,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1108,Z1108⟩,⟨Z2089,(R Z5791 u102 102),Z2089,Z2089⟩,⟨(R u127 Z3062 127),Z6459,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4340,Z7646,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R Z5271 u100 100),Z1399,Z1399⟩,⟨Z2350,Z5995,Z2350,Z2350⟩,⟨(R u63 Z3238 63),Z6659,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R (R Z4562 u100 100) u106 106),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5429 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6131,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,Z6878,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7181,(R u1 Z92 1)⟩,⟨Z973,(R (R Z4829 u72 72) u102 102),Z973,Z973⟩,⟨Z1999,(R Z5628 u112 112),Z1999,Z1999⟩,⟨(R u118 Z2886 118),(R (R Z6358 u24 24) u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4044 u72 72),(R (R Z7504 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1155,(R Z5173 u106 106),Z1155,Z1155⟩,⟨Z2143,(R Z5824 u112 112),Z2143,Z2143⟩,⟨Z3108,Z6536,Z3108,Z3108⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7684,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1465,(R Z5296 u106 106),Z1465,Z1465⟩,⟨Z2366,Z6031,Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z6731,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4620 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z5521 u26 26) u90 90) u96 96),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2647,Z6166,Z2647,Z2647⟩,⟨Z3542,Z6929,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z6979,(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4694 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1824,(R (R (R (R Z5544 u26 26) u90 90) u100 100) u106 106),Z1824,Z1824⟩,⟨(R (R Z2696 u100 100) u114 114),Z6204,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R Z162 u12 12),Z3829,Z7244,(R Z162 u12 12)⟩,⟨(R Z1018 u88 88),(R (R Z4879 u72 72) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2032,(R (R Z5720 u96 96) u102 102),Z2032,Z2032⟩,⟨(R u113 Z2958 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4224,(R (R Z7530 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1280,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1280,Z1280⟩,⟨(R u108 Z2224 108),Z5915,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z6578,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4470 u96 96),Z7750,Z671⟩,⟨Z1514,(R Z5352 u96 96),Z1514,Z1514⟩,⟨(R Z2476 u44 44),Z6074,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R (R Z6797 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7068 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z902,(R (R (R Z4770 u26 26) u72 72) u90 90),Z902,Z902⟩,⟨Z1893,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1893,Z1893⟩,⟨(R u118 Z2783 118),Z6255,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,Z7332,(R u65 Z227 65)⟩,⟨Z1070,(R Z5066 u106 106),Z1070,Z1070⟩,⟨Z2048,(R (R Z5760 u100 100) u102 102),Z2048,Z2048⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z6426,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4284,(R (R Z7561 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨Z1370,(R Z5247 u96 96),Z1370,Z1370⟩,⟨Z2331,(R (R Z5976 u24 24) u88 88),Z2331,Z2331⟩,⟨Z3215,Z6619,Z3215,Z3215⟩⟩,⟨⟨Z704,(R Z4532 u96 96),Z7827,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5393 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6110,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z6835,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,Z7121,(R u65 Z65 65)⟩,⟨Z949,(R (R (R Z4813 u26 26) u72 72) u90 90),Z949,Z949⟩,⟨Z1933,(R (R Z5586 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u127 Z2841 127),Z6311,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z273,(R (R Z4006 u72 72) u96 96),Z7437,Z273⟩,⟨(R u118 Z1112 118),Z5136,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2108,(R (R Z5801 u102 102) u106 106),Z2108,Z2108⟩,⟨Z3073,Z6467,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R Z4356 u112 112),Z7653,(R u79 Z556 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5276 u100 100),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2354,Z6003,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6672,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,(R Z4578 u100 100),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5453,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),Z6136,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3495,Z6889,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7202 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z980,(R (R (R Z4855 u72 72) u96 96) u112 112),Z980,Z980⟩,⟨Z2006,(R Z5661 u96 96),Z2006,Z2006⟩,⟨(R u118 Z2897 118),(R (R Z6363 u24 24) u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4136 u26 26) u90 90),(R (R Z7509 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1174,Z5186,Z1174,Z1174⟩,⟨Z2153,(R (R Z5847 u106 106) u112 112),Z2153,Z2153⟩,⟨(R u108 Z3113 108),Z6543,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4406 u26 26) u90 90) u112 112),Z7693,(R u76 Z612 76)⟩,⟨Z1481,(R Z5309 u112 112),Z1481,Z1481⟩,⟨Z2384,Z6042,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4634 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1786,Z1786⟩,⟨Z2661,(R (R Z6178 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3561,(R (R Z6947 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z6993,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4710 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1831,Z1831⟩,⟨(R u49 Z2712 49),Z6211,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3842,Z7274,(R Z167 u12 12)⟩,⟨(R Z1022 u88 88),(R (R Z4890 u72 72) u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2036,(R (R Z5728 u96 96) u112 112),Z2036,Z2036⟩,⟨Z2977,(R (R Z6392 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4240 u112 112),(R (R Z7539 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R (R Z5229 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5943,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3175,Z6588,Z3175,Z3175⟩⟩,⟨⟨Z683,Z4492,Z7758,Z683⟩,⟨Z1534,(R (R Z5363 u96 96) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2509 49),Z6079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z6802 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R Z7085 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4776 u72 72),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1912,(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),Z1912,Z1912⟩,⟨(R u118 (R Z2801 u114 114) 118),Z6267,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,Z7350,(R u65 Z238 65)⟩,⟨Z1075,(R Z5078 u100 100),Z1075,Z1075⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5769 u100 100) u106 106),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3037 63),Z6438,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4298 u112 112),Z7633,(R u76 Z486 76)⟩,⟨Z1382,(R (R Z5258 u96 96) u100 100),Z1382,Z1382⟩,⟨Z2341,Z5983,Z2341,Z2341⟩,⟨(R u118 Z3221 118),Z6631,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z708,(R Z4542 u96 96),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5411,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6118,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3418,Z6844,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7136,(R u65 Z69 65)⟩,⟨Z960,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z960,Z960⟩,⟨Z1942,(R (R Z5601 u96 96) u106 106),Z1942,Z1942⟩,⟨(R u127 Z2850 127),Z6338,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4016 u72 72) u102 102),(R (R Z7491 u24 24) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨(R u118 Z1122 118),(R (R Z5148 u100 100) u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2125,(R Z5810 u102 102),Z2125,Z2125⟩,⟨(R Z3094 u44 44),Z6483,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4374 u26 26) u90 90),Z7660,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1429,(R (R Z5281 u102 102) u112 112),Z1429,Z1429⟩,⟨Z2358,Z6008,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6700,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4596 u102 102) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1730,(R (R Z5509 u26 26) u90 90),Z1730,Z1730⟩,⟨(R u113 Z2623 113),Z6144,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7206 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z990,(R (R (R Z4864 u72 72) u100 100) u112 112),Z990,Z990⟩,⟨Z2013,(R (R Z5676 u102 102) u112 112),Z2013,Z2013⟩,⟨Z2912,(R (R Z6368 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z354,(R Z4148 u96 96),(R (R Z7514 u24 24) u88 88),Z354⟩,⟨(R Z1180 u88 88),(R Z5197 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5859 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3117 108),Z6548,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4414 u26 26) u90 90),Z7702,(R u15 Z630 15)⟩,⟨Z1494,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1494,Z1494⟩,⟨(R (R Z2398 u102 102) u112 112),Z6050,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),Z6761,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4644,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z1791,Z1791⟩,⟨Z2668,Z6184,Z2668,Z2668⟩,⟨Z3581,(R (R Z6951 u24 24) u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7000,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1840 u44 44),(R (R (R Z5554 u26 26) u90 90) u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6222,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z194,Z3854,(R (R Z7307 u24 24) u88 88),Z194⟩,⟨Z1032,(R (R Z4899 u72 72) u112 112),Z1032,Z1032⟩,⟨Z2040,(R Z5751 u96 96),Z2040,Z2040⟩,⟨(R Z2989 u26 26),Z6406,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4262,(R (R Z7545 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1344,(R (R Z5233 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2303,Z5959,Z2303,Z2303⟩,⟨Z3200,Z6600,Z3200,Z3200⟩⟩,⟨⟨Z691,Z4502,Z7778,Z691⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5374 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6091,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R (R Z7091 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z925,(R (R (R Z4785 u26 26) u72 72) u90 90),Z925,Z925⟩,⟨(R Z1920 u102 102),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6283,Z2806,Z2806⟩⟩,⟨⟨Z261,(R Z3930 u96 96),(R (R Z7399 u24 24) u88 88),Z261⟩,⟨Z1084,(R (R Z5103 u26 26) u90 90),Z1084,Z1084⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5779 u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u127 Z3051 127),Z6454,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4308,Z7642,(R u15 Z531 15)⟩,⟨Z1390,(R Z5267 u96 96),Z1390,Z1390⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6643,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R Z4552 u96 96),Z712,Z712⟩,⟨Z1659,(R (R (R Z5420 u26 26) u90 90) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6123,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z6853,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7169,Z88⟩,⟨Z967,(R (R (R Z4823 u26 26) u72 72) u90 90),Z967,Z967⟩,⟨(R Z1950 u54 54),(R (R Z5613 u100 100) u112 112),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z6352 u24 24) u88 88),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4032 u72 72),(R (R Z7500 u24 24) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1142,(R Z5160 u102 102),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z5816 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3101,Z6498,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7670,(R u76 Z602 76)⟩,⟨Z1447,(R Z5285 u106 106),Z1447,Z1447⟩,⟨Z2362,Z6019,Z2362,Z2362⟩,⟨(R u127 Z3255 127),Z6715,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4608 u102 102) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6155,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,Z6910,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R Z7211 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1004,(R (R Z4868 u72 72) u102 102),Z1004,Z1004⟩,⟨Z2022,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z375,(R (R Z4197 u26 26) u90 90),(R (R Z7519 u24 24) u88 88),Z375⟩,⟨Z1254,(R Z5204 u112 112),Z1254,Z1254⟩,⟨Z2204,Z5882,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6559,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4424,Z7722,(R u79 Z646 79)⟩,⟨Z1499,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),Z6772,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4660 u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5536 u26 26) u90 90) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2672,Z6190,Z2672,Z2672⟩,⟨Z3587,(R (R Z6956 u24 24) u88 88),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z6975,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4676,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1819,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1819,Z1819⟩,⟨Z2691,Z6198,Z2691,Z2691⟩⟩,⟨⟨Z148,Z3823,Z7235,Z148⟩,⟨Z1012,(R (R Z4873 u72 72) u102 102),Z1012,Z1012⟩,⟨Z2029,(R (R Z5716 u96 96) u100 100),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4212 u96 96),(R (R Z7525 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1273,(R (R Z5222 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u108 Z2218 108),Z5903,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4454 u112 112),Z7741,(R u79 Z658 79)⟩,⟨Z1508,(R (R Z5338 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R Z6794 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7026,(R u65 Z29 65)⟩,⟨Z887,(R (R Z4758 u72 72) u100 100),Z887,Z887⟩,⟨Z1879,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1879,Z1879⟩,⟨(R u113 Z2744 113),Z6243,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7314 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1057,(R Z5062 u96 96),Z1057,Z1057⟩,⟨Z2045,(R (R (R Z5757 u100 100) u102 102) u112 112),Z2045,Z2045⟩,⟨(R (R Z3013 u90 90) u114 114),Z6416,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z466,(R Z4272 u96 96),(R (R Z7553 u24 24) u88 88),Z466⟩,⟨Z1364,(R Z5238 u102 102),Z1364,Z1364⟩,⟨Z2328,Z5970,Z2328,Z2328⟩,⟨(R u118 Z3211 118),Z6614,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z697,(R (R Z4520 u96 96) u102 102),Z7799,Z697⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5383 u102 102) u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6104,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z6829,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,Z7112,(R u65 Z62 65)⟩,⟨Z940,(R (R Z4792 u72 72) u106 106),Z940,Z940⟩,⟨Z1928,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1928,Z1928⟩,⟨(R u127 Z2834 127),(R (R Z6296 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z270,(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7407 u24 24) u88 88),Z270⟩,⟨(R u118 Z1109 118),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2104,(R (R Z5792 u102 102) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z6460,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4344 u106 106),Z7648,(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5273 u100 100) u112 112),Z1401,Z1401⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z6660,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,(R Z4572 u100 100),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5430 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6132,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z6880,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7185,(R u1 Z101 1)⟩,⟨Z974,(R (R Z4840 u72 72) u102 102),Z974,Z974⟩,⟨Z2001,(R (R Z5634 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u118 Z2888 118),(R (R Z6359 u24 24) u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4048 u72 72),(R (R Z7505 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1167,(R (R Z5174 u106 106) u112 112),Z1167,Z1167⟩,⟨Z2144,(R Z5832 u112 112),Z2144,Z2144⟩,⟨(R u108 Z3109 108),Z6538,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4400 u26 26) u90 90),Z7686,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1470,(R Z5297 u106 106),Z1470,Z1470⟩,⟨Z2367,Z6034,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4624 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2655,Z6168,Z2655,Z2655⟩,⟨Z3553,(R (R Z6932 u24 24) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z6981,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4696 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1825,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1825,Z1825⟩,⟨(R (R Z2697 u100 100) u114 114),Z6207,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨Z164,Z3830,Z7245,Z164⟩,⟨(R Z1019 u88 88),(R (R Z4884 u72 72) u106 106),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2033,(R (R (R Z5721 u96 96) u102 102) u112 112),Z2033,Z2033⟩,⟨Z2961,(R (R Z6388 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R Z4226 u106 106),(R (R Z7532 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5226 u26 26) u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2225 108),Z5918,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),Z6579,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z676,(R Z4472 u96 96),Z7751,Z676⟩,⟨Z1515,(R Z5354 u102 102),Z1515,Z1515⟩,⟨(R Z2477 u44 44),Z6075,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R (R Z6798 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R (R Z7082 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z911 u90 90),(R (R Z4773 u72 72) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1894,(R (R Z5564 u26 26) u90 90),Z1894,Z1894⟩,⟨(R u118 Z2788 118),Z6256,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7336,(R u65 Z232 65)⟩,⟨Z1071,(R Z5069 u112 112),Z1071,Z1071⟩,⟨Z2049,(R (R Z5761 u100 100) u106 106),Z2049,Z2049⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4288 u106 106),(R (R Z7563 u24 24) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨Z1371,(R Z5248 u100 100),Z1371,Z1371⟩,⟨Z2338,Z5978,Z2338,Z2338⟩,⟨(R u118 Z3217 118),Z6626,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z705,(R Z4536 u96 96),Z7829,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5399 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z6836,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7127,(R u65 Z66 65)⟩,⟨Z950,(R (R (R Z4814 u26 26) u72 72) u90 90),Z950,Z950⟩,⟨Z1935,(R Z5591 u106 106),Z1935,Z1935⟩,⟨(R u127 Z2846 127),Z6314,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z281,(R (R Z4008 u72 72) u96 96),Z7470,Z281⟩,⟨Z1119,(R (R Z5138 u96 96) u100 100),Z1119,Z1119⟩,⟨Z2109,(R Z5802 u102 102),Z2109,Z2109⟩,⟨Z3082,Z6470,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),Z4360,Z7654,(R u79 Z557 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5277 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2355,Z6004,Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z6690,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R Z4580 u100 100),Z721,Z721⟩,⟨Z1712,(R (R Z5464 u100 100) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6139,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z6891,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7203 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z984,(R (R (R Z4859 u72 72) u100 100) u102 102),Z984,Z984⟩,⟨Z2007,(R Z5662 u96 96),Z2007,Z2007⟩,⟨(R u118 Z2899 118),(R (R Z6364 u24 24) u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R (R Z7511 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R Z5189 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R (R Z5849 u106 106) u112 112),Z2154,Z2154⟩,⟨(R u108 Z3114 108),Z6544,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z618,(R (R (R Z4408 u26 26) u90 90) u112 112),Z7694,Z618⟩,⟨Z1483,(R (R Z5313 u26 26) u90 90),Z1483,Z1483⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6046 u24 24) u88 88),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3267 63),Z6752,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4636 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,(R (R Z5529 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2664,(R (R Z6179 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3575,(R (R Z6948 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z6994,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4712 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3847,Z7275,(R u76 Z175 76)⟩,⟨Z1023,(R (R Z4894 u72 72) u112 112),Z1023,Z1023⟩,⟨Z2037,(R (R Z5736 u96 96) u106 106),Z2037,Z2037⟩,⟨Z2986,(R (R Z6398 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4244,(R (R Z7540 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1287,(R (R Z5230 u26 26) u90 90),Z1287,Z1287⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),Z5955,(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,⟨Z3177,Z6590,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4496,Z7763,Z688⟩,⟨Z1535,(R Z5371 u96 96),Z1535,Z1535⟩,⟨(R u49 Z2510 49),Z6080,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R (R Z6803 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z7086 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4777 u72 72) u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1913,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1913,Z1913⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6268,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,Z7379,(R u65 Z239 65)⟩,⟨Z1076,Z5083,Z1076,Z1076⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R Z5770 u100 100) u106 106) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3045 127),Z6439,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4300 u112 112),Z7636,(R u76 Z496 76)⟩,⟨Z1387,(R (R Z5259 u96 96) u102 102),Z1387,Z1387⟩,⟨Z2342,Z5984,Z2342,Z2342⟩,⟨Z3222,Z6632,Z3222,Z3222⟩⟩,⟨⟨Z709,(R Z4544 u96 96),Z709,Z709⟩,⟨Z1629,(R Z5414 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z6845,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7154,(R u65 Z70 65)⟩,⟨Z964,(R (R (R Z4818 u26 26) u72 72) u90 90),Z964,Z964⟩,⟨(R Z1945 u54 54),(R (R Z5608 u100 100) u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z2852 127),Z6339,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4018 u72 72),(R (R Z7494 u24 24) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1123 u88 88),(R (R Z5153 u100 100) u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5811 u102 102) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u44 44),Z6490,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4376 u26 26) u90 90),Z7663,(R u76 Z599 76)⟩,⟨(R u76 Z1430 76),(R Z5282 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2359,Z6015,Z2359,Z2359⟩,⟨(R u127 Z3252 127),Z6706,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4600 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1733,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1733,Z1733⟩,⟨(R u113 Z2624 113),Z6146,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R Z6903 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R (R Z7207 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z998,(R (R Z4865 u72 72) u100 100),Z998,Z998⟩,⟨Z2015,(R (R Z5689 u106 106) u112 112),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,(R Z4176 u112 112),(R (R Z7515 u24 24) u88 88),Z364⟩,⟨Z1181,(R Z5198 u100 100),Z1181,Z1181⟩,⟨(R Z2158 u44 44),(R Z5863 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3119,Z6555,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4416 u26 26) u90 90),Z7708,(R u15 Z633 15)⟩,⟨Z1495,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1495,Z1495⟩,⟨(R (R Z2399 u102 102) u106 106),Z6054,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4652 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z1808,Z1808⟩,⟨Z2669,Z6186,Z2669,Z2669⟩,⟨Z3582,(R (R Z6952 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7009,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1844 u44 44),(R (R (R (R Z5555 u26 26) u90 90) u102 102) u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6223,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R (R Z7308 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1037,(R (R Z4900 u72 72) u112 112),Z1037,Z1037⟩,⟨Z2041,(R (R Z5753 u100 100) u102 102),Z2041,Z2041⟩,⟨(R Z2990 u26 26),Z6410,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4264,(R (R Z7546 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1345,(R (R Z5234 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2318,Z5962,Z2318,Z2318⟩,⟨(R Z3201 u54 54),Z6603,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z693,Z4508,Z7779,Z693⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5375 u100 100) u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6098,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,Z6822,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7092 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z926,(R Z4787 u72 72),Z926,Z926⟩,⟨(R Z1922 u102 102),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6284,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,(R Z3980 u72 72),(R (R Z7400 u24 24) u88 88),Z262⟩,⟨Z1093,(R (R (R Z5104 u26 26) u90 90) u96 96),Z1093,Z1093⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R Z5783 u100 100) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3056 127),Z6455,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4314 u26 26) u90 90),Z7643,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R (R Z5268 u100 100) u102 102),Z1392,Z1392⟩,⟨Z2347,Z5991,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6650,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z713,(R (R Z4554 u100 100) u102 102),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6124,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z6865,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R (R Z7174 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z969,(R (R (R Z4824 u26 26) u72 72) u90 90),Z969,Z969⟩,⟨Z1977,(R Z5615 u100 100),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z6354 u24 24) u88 88),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z300,(R (R Z4034 u72 72) u112 112),(R (R Z7501 u24 24) u88 88),Z300⟩,⟨(R Z1150 u24 24),(R (R Z5161 u102 102) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,(R Z5817 u106 106),Z2135,Z2135⟩,⟨(R u108 Z3105 108),Z6522,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z4386 u26 26) u90 90) u102 102),Z7672,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1452,(R Z5288 u112 112),Z1452,Z1452⟩,⟨Z2363,Z6026,Z2363,Z2363⟩,⟨(R u127 Z3256 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4610 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1737,(R (R Z5518 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z6916,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R (R Z7212 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1005,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1005,Z1005⟩,⟨Z2024,(R (R Z5709 u96 96) u100 100),Z2024,Z2024⟩,⟨(R u113 Z2943 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4199 u26 26) u90 90),(R (R Z7521 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1256 u26 26),Z5207,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2210 u44 44),Z5883,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3137 63),Z6566,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4428 u96 96),Z7727,(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5334 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z6776,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4662 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5537 u26 26) u90 90) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2673,Z6192,Z2673,Z2673⟩,⟨Z3589,(R (R Z6958 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z6976,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4680 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z1821,Z1821⟩,⟨(R (R Z2694 u100 100) u114 114),Z6199,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨Z154,Z3826,Z7237,Z154⟩,⟨Z1016,(R (R Z4874 u72 72) u102 102),Z1016,Z1016⟩,⟨Z2030,(R (R (R Z5718 u96 96) u102 102) u106 106),Z2030,Z2030⟩,⟨(R u113 Z2955 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4216 u100 100),(R (R Z7527 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1274,(R (R Z5223 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2219 108),Z5907,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z6575,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4456 u112 112),Z7744,(R u79 Z659 79)⟩,⟨Z1509,(R (R Z5339 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z6795 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R (R Z7039 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R (R Z4761 u72 72) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1885,(R (R Z5560 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6244,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R (R Z7317 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1058,(R Z5063 u100 100),Z1058,Z1058⟩,⟨Z2046,(R (R Z5758 u100 100) u102 102),Z2046,Z2046⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z6423,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4278 u102 102),(R (R Z7554 u24 24) u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1367,(R Z5240 u106 106),Z1367,Z1367⟩,⟨Z2329,(R (R Z5974 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u118 Z3212 118),Z6615,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z702,(R Z4524 u96 96),Z7805,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5386 u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6107,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6830,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,Z7114,(R u65 Z63 65)⟩,⟨Z941,(R (R Z4795 u72 72) u112 112),Z941,Z941⟩,⟨Z1929,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z6298,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z271,(R Z4000 u72 72),(R (R Z7408 u24 24) u88 88),Z271⟩,⟨Z1110,(R (R Z5113 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2105,(R (R Z5797 u102 102) u106 106),Z2105,Z2105⟩,⟨Z3068,Z6464,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4348,Z7649,(R u79 Z551 79)⟩,⟨Z1403,(R Z5274 u100 100),Z1403,Z1403⟩,⟨Z2352,Z5998,Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6663,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z718,(R (R Z4574 u100 100) u112 112),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6134,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z6884,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R (R Z7188 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z978,(R Z4848 u72 72),Z978,Z978⟩,⟨Z2002,(R Z5636 u106 106),Z2002,Z2002⟩,⟨Z2891,(R (R Z6360 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R (R Z7506 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1168,(R Z5177 u106 106),Z1168,Z1168⟩,⟨Z2145,(R (R Z5839 u106 106) u112 112),Z2145,Z2145⟩,⟨Z3110,Z6539,Z3110,Z3110⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4402 u26 26) u90 90),Z7688,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1471,(R Z5303 u112 112),Z1471,Z1471⟩,⟨Z2368,Z6036,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6736,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1765,Z1765⟩,⟨Z2656,Z6172,Z2656,Z2656⟩,⟨Z3559,Z6939,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z6985,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4700,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1828,Z1828⟩,⟨(R (R Z2699 u100 100) u114 114),Z6208,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R Z165 u12 12),Z3831,Z7254,(R Z165 u12 12)⟩,⟨Z1020,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1020,Z1020⟩,⟨Z2034,(R (R Z5723 u96 96) u102 102),Z2034,Z2034⟩,⟨Z2965,(R (R Z6390 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4228 u106 106),(R (R Z7536 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),(R (R Z5227 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,Z5931,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z677,(R Z4476 u100 100),Z7753,Z677⟩,⟨Z1516,Z5361,Z1516,Z1516⟩,⟨Z2478,Z6076,Z2478,Z2478⟩,⟨Z3328,(R (R Z6799 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7083 u24 24) u88 88),Z35⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z4774 u72 72) u100 100),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1897,(R (R Z5565 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u118 Z2794 118),Z6260,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7340,(R u65 Z233 65)⟩,⟨Z1072,Z5072,Z1072,Z1072⟩,⟨Z2050,(R (R Z5764 u100 100) u112 112),Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z6434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4292,(R (R Z7565 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1375,(R Z5249 u102 102),Z1375,Z1375⟩,⟨Z2339,Z5979,Z2339,Z2339⟩,⟨(R u118 Z3218 118),Z6628,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z706,(R (R Z4538 u96 96) u112 112),Z7839,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5402 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z6839,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7131,(R u65 Z67 65)⟩,⟨Z951,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),Z951,Z951⟩,⟨Z1937,(R (R Z5598 u96 96) u100 100),Z1937,Z1937⟩,⟨(R u127 Z2847 127),Z6326,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,(R (R Z4012 u72 72) u100 100),(R (R Z7489 u24 24) u88 88),Z290⟩,⟨(R u118 Z1120 118),(R (R Z5139 u96 96) u102 102),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2121,(R (R Z5803 u102 102) u112 112),Z2121,Z2121⟩,⟨Z3086,Z6472,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z593 76),Z4364,Z7657,(R u76 Z593 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5278 u102 102) u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2356,Z6006,Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z6691,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4588 u100 100),Z722,Z722⟩,⟨Z1723,(R (R Z5466 u100 100) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2621 113),Z6140,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7204 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z985,(R (R Z4860 u72 72) u100 100),Z985,Z985⟩,⟨Z2009,(R (R Z5663 u100 100) u102 102),Z2009,Z2009⟩,⟨Z2902,(R (R Z6366 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R (R Z7512 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R (R Z5194 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z5853 u112 112),Z2155,Z2155⟩,⟨Z3115,Z6546,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4410 u26 26) u90 90),Z7696,(R u15 Z621 15)⟩,⟨Z1490,(R (R Z5327 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6047 u24 24) u88 88),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z6753,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4638,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R (R Z5530 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2665,(R (R Z6180 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3578,(R (R Z6949 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z6995,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4716 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1837,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6219,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u76 Z181 76),Z3848,Z7291,(R u76 Z181 76)⟩,⟨Z1025,(R Z4897 u72 72),Z1025,Z1025⟩,⟨Z2038,(R (R Z5743 u96 96) u112 112),Z2038,Z2038⟩,⟨(R Z2987 u26 26),(R (R Z6399 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4258 u26 26) u90 90),(R (R Z7542 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1341,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1341,Z1341⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨Z3196,Z6591,Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4498 u112 112),Z7765,Z689⟩,⟨Z1536,(R Z5372 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6086,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,(R (R Z6805 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z7088 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z917,(R (R Z4780 u72 72) u112 112),Z917,Z917⟩,⟨(R Z1918 u102 102),(R (R (R Z5570 u26 26) u90 90) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6272,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨Z247,Z3884,Z7380,Z247⟩,⟨Z1081,Z5086,Z1081,Z1081⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5773 u100 100) u106 106),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3049 127),Z6446,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4302,Z7639,(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,(R (R Z5261 u96 96) u106 106),Z1388,Z1388⟩,⟨Z2343,Z5986,Z2343,Z2343⟩,⟨(R u118 Z3223 118),Z6638,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z710,(R Z4548 u96 96),Z710,Z710⟩,⟨(R Z1630 u24 24),(R (R Z5418 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z6849,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7159,(R u65 Z71 65)⟩,⟨Z965,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z965,Z965⟩,⟨Z1946,(R Z5609 u100 100),Z1946,Z1946⟩,⟨Z2855,Z6346,Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4024 u72 72) u106 106),(R (R Z7497 u24 24) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1129,(R Z5156 u100 100),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R (R Z5812 u102 102) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3099,Z6492,Z3099,Z3099⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4378 u26 26) u90 90) u96 96),Z7667,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1440 76),(R Z5283 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2360,Z6016,Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z6713,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4604 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1734,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1734,Z1734⟩,⟨(R u113 Z2632 113),Z6147,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z6904,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R (R Z7208 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z999,(R (R Z4866 u72 72) u100 100),Z999,Z999⟩,⟨Z2016,(R Z5704 u112 112),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z4186,(R (R Z7516 u24 24) u88 88),Z366⟩,⟨Z1235,(R Z5199 u102 102),Z1235,Z1235⟩,⟨(R Z2162 u44 44),(R Z5865 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,Z6556,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4418 u26 26) u90 90),Z7714,(R u15 Z634 15)⟩,⟨Z1496,(R (R (R Z5331 u26 26) u90 90) u102 102),Z1496,Z1496⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6056,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3272 63),Z6767,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4656 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1809,Z1809⟩,⟨Z2670,Z6187,Z2670,Z2670⟩,⟨Z3585,(R (R Z6953 u24 24) u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7012,(R u65 Z25 65)⟩,⟨Z864,Z4732,Z864,Z864⟩,⟨Z1871,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6230,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7309 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1048,Z5057,Z1048,Z1048⟩,⟨Z2042,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2042,Z2042⟩,⟨(R Z2991 u26 26),Z6411,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R (R Z7548 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1355,Z5235,Z1355,Z1355⟩,⟨Z2319,Z5963,Z2319,Z2319⟩,⟨(R Z3203 u54 54),Z6604,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z694,Z4510,Z7791,Z694⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5378 u100 100) u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6100,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7094 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z934,(R (R Z4788 u72 72) u96 96),Z934,Z934⟩,⟨Z1923,(R (R Z5579 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6292,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z263,(R Z3984 u72 72),(R (R Z7401 u24 24) u88 88),Z263⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R Z5105 u26 26) u90 90) u100 100),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2083,(R (R Z5784 u100 100) u112 112),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4320,Z7644,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R Z5269 u100 100),Z1393,Z1393⟩,⟨Z2348,Z5992,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6652,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R (R Z4556 u100 100) u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6128,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,Z6866,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,Z7176,(R u1 Z90 1)⟩,⟨Z970,(R (R (R Z4825 u26 26) u72 72) u90 90),Z970,Z970⟩,⟨Z1978,(R (R Z5621 u102 102) u112 112),Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R (R Z6355 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4036 u72 72) u112 112),(R (R Z7502 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z5164 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,(R (R Z5819 u106 106) u112 112),Z2141,Z2141⟩,⟨Z3106,Z6534,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7675,(R u76 Z605 76)⟩,⟨Z1455,Z5289,Z1455,Z1455⟩,⟨Z2364,Z6028,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6719,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4612 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R Z5519 u26 26) u90 90),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2636 113),Z6158,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R (R Z6918 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3797,(R (R Z7214 u24 24) u88 88),Z139⟩,⟨Z1006,(R (R Z4870 u72 72) u102 102),Z1006,Z1006⟩,⟨Z2025,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2025,Z2025⟩,⟨(R u113 Z2946 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4200 u26 26) u90 90),(R (R Z7522 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1257 u26 26),(R (R Z5208 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2212 u44 44),Z5886,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6568,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4436 u102 102),Z7734,(R u79 Z648 79)⟩,⟨Z1502,(R (R Z5335 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6066,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4664 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5538 u26 26) u90 90) u96 96) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6194,Z2678,Z2678⟩,⟨Z3591,Z6971,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32711 ok32711)
