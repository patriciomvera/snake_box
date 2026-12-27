import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889492573) (lf 1004400584444756004) (lf 57349)) (node (lf 85837127663781805736280084) (lf 107212584943640) (lf 990866690986704904) (lf 85837127663781805736280084)) (node (lf 31339772715033) (lf 837753097870065688) (lf 9002956971651933814852) (lf 31339772715033)) (node (lf 139103322218653) (lf 1008906378532257846) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 22541666230281) (lf 3285391) (lf 990896932791222314) (lf 22541666230281)) (node (lf 1400995) (lf 13087752250) (lf 7231925398996240449556) (lf 1400995)) (node (lf 8657575997) (lf 8264979100320919928860) (lf 8657575997) (lf 8657575997)) (node (lf 16443580645) (lf 14362001492) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3408193) (lf 122610311200828) (lf 9731956875)) (node (lf 90068884478223274941366282) (lf 8043465042451602014224) (lf 90167201726500) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 136350717116456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1126030764498567338) (lf 122609640030271) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1677910023) (lf 3342691) (lf 990907373118521426) (lf 1677910023)) (node (lf 7717969971) (lf 981863889644290064) (lf 882806686598266936) (lf 7717969971)) (node (lf 51132995510293) (lf 12214255662) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 105012756185100) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 1204359) (lf 139105000128732) (lf 1004418176631062564) (lf 1204359)) (node (lf 270351) (lf 981891931620196380) (lf 6051198665889813790732) (lf 270351)) (node (lf 101717040758936) (lf 136349643374616) (lf 8560280157574954451026) (lf 101717040758936)) (node (lf 1843297) (lf 1135009369000771642) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3326229) (lf 882803389875388466) (lf 10268844169)) (node (lf 88859811084653856798556166) (lf 131954482479168) (lf 81371108704276) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 136349911810076) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 138553498501216) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 3342663) (lf 945863680263340100) (lf 5435957257)) (node (lf 59926403964965) (lf 9297861653864642740240) (lf 9003056033251550101540) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 1080958476085477420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 1004393985495842824) (lf 16040943823) (lf 16040943823))) (node (node (lf 31337759301641) (lf 3277173) (lf 1098999268176199772) (lf 31337759301641)) (node (lf 7852204083) (lf 9150512881256066826256) (lf 8560181064089500958776) (lf 7852204083)) (node (lf 16711950551) (lf 5637668910) (lf 16711950551) (lf 16711950551)) (node (lf 16577781975) (lf 1044957718492545036) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 1004403883113906214) (lf 2483200005)) (node (lf 1826971) (lf 107213926957100) (lf 8560117989505461846028) (lf 1826971)) (node (lf 1126004372998078618) (lf 9298140881439586730008) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 16912449600) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3195173) (lf 1099000916571226162) (lf 13624270987)) (node (lf 7046766631) (lf 963883583041880142) (lf 8117513229723985657876) (lf 7046766631)) (node (lf 15637995717) (lf 774711499179786280) (lf 15637995717) (lf 15637995717)) (node (lf 13282196222757368004648) (lf 9150666037728258162766) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5570224147) (lf 3342673) (lf 945864779774967878) (lf 5570224147)) (node (lf 95119165653132) (lf 774698306382430224) (lf 8560280133385698639910) (lf 95119165653132)) (node (lf 132505178595473) (lf 927836086473326636) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 909832137216704520) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 101715094446217) (lf 3383707) (lf 8117197971152999383048) (lf 101715094446217)) (node (lf 7852040213) (lf 9298239956233342550032) (lf 1044936275868319800) (lf 7852040213)) (node (lf 67626072694811) (lf 1117005965339246638) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710125199416) (lf 860288693830090772) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1543577607) (lf 8658034753) (lf 122606687453222) (lf 1543577607)) (node (lf 6509830161) (lf 123156241842222) (lf 738671706776043540) (lf 6509830161)) (node (lf 68723839311917) (lf 8855211860285916020764) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 1080983764853276736) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3326257) (lf 1044940129259290680) (lf 95117487743109)) (node (lf 128104447402149) (lf 1008926176385433690) (lf 801730897652367396) (lf 128104447402149)) (node (lf 15638077577) (lf 819747495453573160) (lf 15638077577) (lf 15638077577)) (node (lf 16712016041) (lf 8855446079352376918102) (lf 16712016041) (lf 16712016041))) (node (node (lf 5704425491) (lf 3490139) (lf 1004423676739420234) (lf 5704425491)) (node (lf 7583686673) (lf 819734301314039824) (lf 828760191998033970) (lf 7583686673)) (node (lf 133605361377491) (lf 8855364991469339918380) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1098983321566609416) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 107212048072720) (lf 6789149491433807593480) (lf 12550627475)) (node (lf 101717107957911) (lf 774702701878804504) (lf 1044956066809086012) (lf 101717107957911)) (node (lf 53332555817045) (lf 1135043453861691438) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 990873288258060308) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 548869) (lf 68726792364093) (lf 122606552842276) (lf 548869)) (node (lf 121506572230797) (lf 1008895936929988632) (lf 9002893888271801679880) (lf 121506572230797)) (node (lf 4362543129) (lf 963853888912883736) (lf 1044942872938086468) (lf 4362543129)) (node (lf 1135030266232520860) (lf 8855446061760190873654) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 9740061028098951421956) (lf 3178761) (lf 1044957720505810986) (lf 9740061028098951421956)) (node (lf 95119098552453) (lf 1135014320964337722) (lf 7674674278363839266836) (lf 95119098552453)) (node (lf 614467) (lf 85767544635420) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 16643981396) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706439) (lf 3547567) (lf 7248535612) (lf 13892706439)) (node (lf 129205167022219) (lf 9297843639466133225488) (lf 8560172045895129923620) (lf 129205167022219)) (node (lf 44535523139655) (lf 1008898681950863400) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749317144620) (lf 127556167467103) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838921751) (lf 3309929) (lf 115455969452114) (lf 5838921751)) (node (lf 102816619585683) (lf 1134986279256588304) (lf 945857082320977976) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 1135007169977434158) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138555110105316) (lf 1004410478438940684) (lf 138555110105316) (lf 138555110105316)))) (node (node (node (lf 1597579) (lf 1056863) (lf 1044957720103157796) (lf 1597579)) (node (lf 188431) (lf 107213658374184) (lf 738667308729532428) (lf 188431)) (node (lf 1116994424628641944) (lf 8043708241229526974488) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12986944728738600452128) (lf 138550948364346) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1138699) (lf 3195163) (lf 1004413779524010034) (lf 1138699)) (node (lf 819747502366670982) (lf 688163) (lf 8117450179329202356244) (lf 819747502366670982)) (node (lf 56630687883271) (lf 963856087936303132) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 963883575726997582) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 3260747) (lf 1044942878508122180) (lf 88520417976457)) (node (lf 7315234853) (lf 756683906530738192) (lf 9002812839971183280166) (lf 7315234853)) (node (lf 62128917192783) (lf 100067101294636) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1004400582565707784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330320810210796666888) (lf 3424633) (lf 127558314983528) (lf 10330320810210796666888)) (node (lf 3422855189) (lf 1080943082922999824) (lf 8117477220718175928376) (lf 3422855189)) (node (lf 2040033) (lf 136347495432238) (lf 2040033) (lf 2040033)) (node (lf 2039929) (lf 1098983321835044876) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 2023615) (lf 882796792805621798) (lf 10000343173)) (node (lf 1564815) (lf 1116987276527599660) (lf 1044912086343712780) (lf 1564815)) (node (lf 35738222026797) (lf 6346436651858344083484) (lf 35738222026797) (lf 35738222026797)) (node (lf 876579) (lf 1117005965339246656) (lf 876579) (lf 876579))) (node (node (lf 7453250302387237781643) (lf 3162407) (lf 882806688410271800) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 117660831105108) (lf 9003001981259928535060) (lf 3825541157)) (node (lf 14027382921) (lf 8264916056523206393896) (lf 14027382921) (lf 14027382921)) (node (lf 132506789404841) (lf 1117010363385823316) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 3277139) (lf 1044943978019749958) (lf 10403094675)) (node (lf 3154436111) (lf 9297933711458680799248) (lf 8560118005998136262698) (lf 3154436111)) (node (lf 132506252353681) (lf 1008900880973955116) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679219) (lf 1004417075240370184) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393353) (lf 3539327) (lf 666607515668217864) (lf 12416393353)) (node (lf 11363716797751540088852) (lf 85772107743256) (lf 1044942872669356092) (lf 11363716797751540088852)) (node (lf 121510733439179) (lf 138546787287086) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 882810540257738772) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4764917767) (lf 17249050873) (lf 1004400584847409194) (lf 4764917767)) (node (lf 15100813469) (lf 136352529055790) (lf 8117306064141126238228) (lf 15100813469)) (node (lf 8389107741) (lf 85766202310684) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 1117015860944044096) (lf 1597603) (lf 1597603))) (node (node (lf 702640716170477700) (lf 3522869) (lf 122607895412792) (lf 702640716170477700)) (node (lf 101716168319113) (lf 1117015863829921888) (lf 9002812838871671652388) (lf 101716168319113)) (node (lf 58829979639883) (lf 837761893963087912) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 9150666047623862812768) (lf 8255283307) (lf 8255283307))) (node (node (lf 5704458261) (lf 3318163) (lf 111063493083210) (lf 5704458261)) (node (lf 4362444817) (lf 9150404794865009737744) (lf 882803388063383602) (lf 4362444817)) (node (lf 1089990970954113218) (lf 1116987273641623596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306159701) (lf 666609717040283660) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698373275) (lf 1008913528579162128) (lf 747672312182259720) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 83567179055128) (lf 1099005860212703292) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 927841584031465526) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1044957719029415956) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 286739) (lf 114852565098911132447113276) (lf 891817740586237988) (lf 286739)) (node (lf 121506572181645) (lf 1135014318682636312) (lf 8117513223126915891208) (lf 121506572181645)) (node (lf 35737953443865) (lf 1116976278525181976) (lf 9002956972751445442630) (lf 35737953443865)) (node (lf 794719) (lf 12482773050) (lf 794719) (lf 794719))) (node (node (lf 92919001325703) (lf 3326217) (lf 1098983323848310826) (lf 92919001325703)) (node (lf 1026915284316102818) (lf 1597504) (lf 9002839851673342902292) (lf 1026915284316102818)) (node (lf 1663171) (lf 1116978477548437532) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 131955757547606) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3260741) (lf 891820491177246788) (lf 1140973581)) (node (lf 8633913990596238000266) (lf 6862891436130552741904) (lf 909817291930681380) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 9150666016837537234984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1004379691844468744) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3244397) (lf 1098993765584724050) (lf 14429659287)) (node (lf 837769598262853778) (lf 123154966773776) (lf 1098979471933276216) (lf 837769598262853778)) (node (lf 47834326425623) (lf 963872580610506798) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 909804096918732812) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 1098983323445657636) (lf 1089541)) (node (lf 1319067) (lf 11275624488) (lf 765688906493804556) (lf 1319067)) (node (lf 67623924949019) (lf 1080947480969510936) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101305041) (lf 9298239979323086733370) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033287691) (lf 3490077) (lf 1004423675128807474) (lf 5033287691)) (node (lf 1035927981061849222) (lf 15033720928) (lf 9002902902068126203924) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 8043744272225569259548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1135020364117213262) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7674566190327676371080) (lf 3457359) (lf 107759388057668) (lf 7674566190327676371080)) (node (lf 33538124849165) (lf 8043537100045640073232) (lf 9002839861568947552294) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 837764092986343468) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194641) (lf 74773166522376) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 134153237332076) (lf 10330428900450345582600)) (node (lf 4094107669) (lf 8855401004873196158992) (lf 8117504242315940200504) (lf 4094107669)) (node (lf 136354475983000) (lf 14362001454) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926621122665) (lf 738671709124853780) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11074117765) (lf 9445859000902036996286) (lf 1004413778718703654) (lf 11074117765)) (node (lf 2214830105) (lf 102265520603182) (lf 8117450174931155845132) (lf 2214830105)) (node (lf 4094124061) (lf 774704900902060060) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 136347495596096) (lf 1990885) (lf 1990885))) (node (node (lf 9887652990688889487364) (lf 3309867) (lf 909832140437930040) (lf 9887652990688889487364)) (node (lf 57728185999397) (lf 123158389325908) (lf 6789149506826970382372) (lf 57728185999397)) (node (lf 1712325) (lf 819747494782418984) (lf 1712325) (lf 1712325)) (node (lf 16175145189) (lf 1135026961187029076) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161207443) (lf 3359063) (lf 122608834936902) (lf 14161207443)) (node (lf 4362461229) (lf 9664053264) (lf 990885382684377130) (lf 4362461229)) (node (lf 63227757764691) (lf 113261241024556) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 990866691188293640) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 878294295977984016) (lf 666607518889443336) (lf 6107144219)) (node (lf 31339772796967) (lf 9297861658262689251352) (lf 936859778536783932) (lf 31339772796967)) (node (lf 138003407855819) (lf 1008926169741606958) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 891794096455729172) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 11208302727) (lf 17249018081) (lf 122606955495466) (lf 11208302727)) (node (lf 1008894837687255184) (lf 13087719478) (lf 7231871355800711905300) (lf 1008894837687255184)) (node (lf 532543) (lf 1008892084880785436) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1135043453861691456) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907479523460) (lf 3522871) (lf 107758515421244) (lf 774704907479523460)) (node (lf 1044936279962468516) (lf 1135043458626453624) (lf 8560118002699601379364) (lf 1044936279962468516)) (node (lf 12175328519692063694914) (lf 92364614402088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960491) (lf 122604942254092) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321931657349) (lf 3473761) (lf 1099000918181838922) (lf 86321931657349)) (node (lf 7583834153) (lf 8264979093723850162192) (lf 9002893911361545863218) (lf 7583834153)) (node (lf 8929206034056095482002) (lf 8855446056262632734764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306045013) (lf 1004392886252634124) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 33537319477261) (lf 1135014318145765392) (lf 828737102253850632) (lf 33537319477261)) (node (lf 1515577) (lf 1008889885857529880) (lf 8117477227315245695044) (lf 1515577)) (node (lf 68725987057693) (lf 1080963973643763766) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 1098983322371915796) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 1153060609606975708) (lf 1004413778584485924) (lf 1204357)) (node (lf 990879889489084556) (lf 107212853215260) (lf 9003001974662858768392) (lf 990879889489084556)) (node (lf 101717107875993) (lf 117657945423896) (lf 9002956974950468698186) (lf 101717107875993)) (node (lf 1843423) (lf 981886979388473402) (lf 1843423) (lf 1843423))) (node (node (lf 9731907717) (lf 3293453) (lf 1004403883919212594) (lf 9731907717)) (node (lf 1368103) (lf 117660831105088) (lf 936830091722719252) (lf 1368103)) (node (lf 1459212463387459588) (lf 117658213859356) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449927751) (lf 131956025983066) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140957193) (lf 3211591) (lf 909834883244310596) (lf 1140957193)) (node (lf 4094009387) (lf 702640712344371216) (lf 8117513238520078680100) (lf 4094009387)) (node (lf 113813078204559) (lf 11543101484) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 860277697908342792) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642887) (lf 3457393) (lf 1044957723861254236) (lf 14429642887)) (node (lf 8929061901273685835922) (lf 927820693713305616) (lf 8560172056890246201400) (lf 8929061901273685835922)) (node (lf 14430134471) (lf 1116994970222805038) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 990868890211549196) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630585349) (lf 2105567) (lf 1004396186532397094) (lf 4630585349)) (node (lf 1826977) (lf 94568939110444) (lf 7231952416195958210572) (lf 1826977)) (node (lf 94905178124558541550600218) (lf 8855401009271242670104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 14630469696) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403029131) (lf 3440927) (lf 122607492759602) (lf 10403029131)) (node (lf 22542605918217) (lf 16912449571) (lf 8117504222524730900500) (lf 22542605918217)) (node (lf 127008023109831) (lf 9150666010240467468316) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 9298122896727891165262) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936836693155217544) (lf 3211601) (lf 1099000917779185732) (lf 936836693155217544)) (node (lf 95119165653132) (lf 6862963493724590800912) (lf 91266713354278) (lf 95119165653132)) (node (lf 15101206735) (lf 8264979109117012951084) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731804368) (lf 1004410478170505224) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268893321) (lf 3416479) (lf 6051162634893771505672) (lf 10268893321)) (node (lf 7852204053) (lf 8855446040869469945872) (lf 8560235107285029503032) (lf 7852204053)) (node (lf 67626206978123) (lf 16643981358) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 860280997248581652) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221798021) (lf 8658067553) (lf 1004423674323501094) (lf 13221798021)) (node (lf 2214797329) (lf 1597486) (lf 1044912086612508684) (lf 2214797329)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1080981565829988416) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3178801) (lf 945860937456959544) (lf 86321394720907)) (node (lf 7046766601) (lf 981902379597906006) (lf 747687705345048612) (lf 7046766601)) (node (lf 1613961) (lf 927833887449923624) (lf 1613961) (lf 1613961)) (node (lf 15638241449) (lf 1135039055815114836) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 1004417079669555274) (lf 7748434236364146507923)) (node (lf 3154452497) (lf 1080943082922688528) (lf 882798992701292586) (lf 3154452497)) (node (lf 102158438020456222141603906) (lf 123156845821996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 1044957718224109576) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361555) (lf 107212047761424) (lf 738665109706276872) (lf 10537361555)) (node (lf 93696104730989123407855638) (lf 756688304577249304) (lf 114356457701436) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1117015860944044078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1004417076045676564) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 891817740988891178) (lf 13356032135)) (node (lf 352291) (lf 1008913531129298998) (lf 765693304540315668) (lf 352291)) (node (lf 1564859) (lf 819740898383806492) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 123159127523406) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301739535) (lf 3522875) (lf 122609103093820) (lf 5301739535)) (node (lf 1044936279962452104) (lf 6715299469142098378768) (lf 891802890870947876) (lf 1044936279962452104)) (node (lf 129207314800843) (lf 113260972589096) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 122606687084582) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572884127876) (lf 3162467) (lf 1044957723055947856) (lf 83572884127876)) (node (lf 11216124825265393434640) (lf 9664200720) (lf 9002947954557074407474) (lf 11216124825265393434640)) (node (lf 64327135158341) (lf 9298239971626505338924) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 860285394758287372) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51131384569877) (lf 107212584779800) (lf 8560117987306438590472) (lf 51131384569877)) (node (lf 8120639543) (lf 819738699360550936) (lf 936856481880997956) (lf 8120639543)) (node (lf 12839492372788973043740) (lf 123157516910646) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 1004393987374891044) (lf 68727732019293) (lf 68727732019293)))))) (node (node (node (node (node (lf 90117) (lf 68727329366109) (lf 860288694903832612) (lf 90117)) (node (lf 85837127663781805736230924) (lf 963859940656201752) (lf 74774038937608) (lf 85837127663781805736230924)) (node (lf 66524279136297) (lf 10201071640) (lf 8560280149878373056580) (lf 66524279136297)) (node (lf 138553499295962) (lf 8043744286519220420662) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 9739988966106397196292) (lf 3293443) (lf 1004423674591936554) (lf 9739988966106397196292)) (node (lf 1466531) (lf 927848738104918074) (lf 9002812830075578630164) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 8855274910680699322396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 14630469716) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 3440961) (lf 127556167467068) (lf 9731956871)) (node (lf 90068884532266470469812234) (lf 8264825971336519286800) (lf 1098968476816998436) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 138549740404776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 122610311200831) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691192343) (lf 3178857) (lf 1004423677276291154) (lf 3691192343)) (node (lf 7718002739) (lf 1008885487811166224) (lf 891813885987225656) (lf 7718002739)) (node (lf 64327672045589) (lf 1008906378532012078) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105330) (lf 122604942229516) (lf 138555110105330) (lf 138555110105330)))) (node (node (node (lf 1597575) (lf 140754468896988) (lf 990882084351082532) (lf 1597575)) (node (lf 778273) (lf 1008913529384468508) (lf 666609714691473420) (lf 778273)) (node (lf 136351858475176) (lf 138548666662936) (lf 9003002015344788996178) (lf 136351858475176)) (node (lf 70925010313297) (lf 12482936890) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 11342585993) (lf 3375385) (lf 1004410480989077554) (lf 11342585993)) (node (lf 88859811120682653817520134) (lf 136352529055808) (lf 1098959680723976212) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 138548935098396) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 136355548954736) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907356971112272592904) (lf 3162443) (lf 1004418178778546244) (lf 82209907356971112272592904)) (node (lf 59926403964941) (lf 6346436645261274316816) (lf 1098968476817391652) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 1116987273641312300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 860280996443275272) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143619751945) (lf 3252619) (lf 1099000919389798492) (lf 18143619751945)) (node (lf 4094058533) (lf 9298086833846011674640) (lf 891813888537444408) (lf 4094058533)) (node (lf 15101255833) (lf 117653516058670) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 105012756578316) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 105014501015590) (lf 4630683653)) (node (lf 1237135) (lf 11544059948) (lf 828739304498331660) (lf 1237135)) (node (lf 1126004372998013082) (lf 8855446045267516456984) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843843) (lf 113255335444544) (lf 843843) (lf 843843))) (node (node (lf 11476885643) (lf 3227941) (lf 105015708975160) (lf 11476885643)) (node (lf 31338833174537) (lf 981897981551394894) (lf 8560235087493820203028) (lf 31338833174537)) (node (lf 13356277897) (lf 94569274638376) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 981902372551442516) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5570256915) (lf 3162451) (lf 1004418178912763974) (lf 5570256915)) (node (lf 11611177100) (lf 8264916043329066860560) (lf 1098969576329019430) (lf 11611177100)) (node (lf 16175079633) (lf 94563637657644) (lf 16175079633) (lf 16175079633)) (node (lf 140753663492304) (lf 909801897895477256) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10268876937) (lf 3408255) (lf 8559919828922833928200) (lf 10268876937)) (node (lf 11363464596172407341076) (lf 9298275985030361579536) (lf 891820483057057852) (lf 11363464596172407341076)) (node (lf 67626072629275) (lf 123151745450030) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 1004403881905946644) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 8657969249) (lf 1098983323579875366) (lf 2617319431)) (node (lf 6510092321) (lf 123158389325870) (lf 7231862348601457147924) (lf 6510092321)) (node (lf 68723839311901) (lf 9150359765465805717532) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 1117012562409111616) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 3375413) (lf 1044957721445335096) (lf 95118293082253)) (node (lf 101716168335497) (lf 1080983770423492698) (lf 7231925407792333471780) (lf 101716168335497)) (node (lf 1908873) (lf 100066832859176) (lf 1908873) (lf 1908873)) (node (lf 9150666052579048063144) (lf 8855446081551400173658) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946361877) (lf 3539291) (lf 1044946177043005514) (lf 1946361877)) (node (lf 4362444841) (lf 7896026197850478526480) (lf 7674674294856513683506) (lf 4362444841)) (node (lf 120410953375891) (lf 981879282807242796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1098953083654496264) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 963877532305375248) (lf 747672308961034248) (lf 14698111123)) (node (lf 101717107859607) (lf 774702703086764056) (lf 120953527566396) (lf 101717107859607)) (node (lf 68725987057755) (lf 837769590544482358) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1004423673115541524) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 90119) (lf 114852675792889672658419804) (lf 882810541331480612) (lf 90119)) (node (lf 88521223348365) (lf 1008913529116033048) (lf 8117477194329896861704) (lf 88521223348365)) (node (lf 8120705081) (lf 981868287690801176) (lf 9003056050843736145988) (lf 8120705081)) (node (lf 138553297944732) (lf 9150593966940080570422) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 84122371432583) (lf 3211529) (lf 105014769844266) (lf 84122371432583)) (node (lf 125905692598437) (lf 524323) (lf 7748461254658811691028) (lf 125905692598437)) (node (lf 680003) (lf 963856087936139292) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 16912449620) (lf 15369543845) (lf 15369543845))) (node (node (lf 927820697673220230) (lf 3178821) (lf 14966161468) (lf 927820697673220230)) (node (lf 837764100167843978) (lf 6346382602065745772560) (lf 882795694166409252) (lf 837764100167843978)) (node (lf 61028331806795) (lf 1134999473396285480) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314407980) (lf 12818677855) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893331) (lf 3342697) (lf 122609640243282) (lf 10268893331)) (node (lf 133603213631667) (lf 113259361976336) (lf 990893079265771576) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 102258876825646) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 891817738975625228) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 1007735) (lf 105014367191076) (lf 1335443)) (node (lf 516119) (lf 878301994170105896) (lf 738667311950757900) (lf 516119)) (node (lf 136351858360472) (lf 8265069170114444247064) (lf 136351858360472) (lf 136351858360472)) (node (lf 12987084341976450695200) (lf 8043744288718243676218) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 2885787659) (lf 3375389) (lf 945860937054306354) (lf 2885787659)) (node (lf 1035927981128999074) (lf 1597524) (lf 8560172037099036901396) (lf 1035927981128999074)) (node (lf 12027736550504854511682) (lf 981870486714220572) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 981897974504915022) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 3293515) (lf 1044942872669577284) (lf 114908697043081)) (node (lf 4094009357) (lf 92368640737296) (lf 828753594928267302) (lf 4094009357)) (node (lf 53331750412305) (lf 819749695819005996) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186217) (lf 860288693024784392) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 1099005865245966440) (lf 10330428900450345598996)) (node (lf 7852154917) (lf 1134986279256752144) (lf 8560199078488010473528) (lf 7852154917)) (node (lf 1843353) (lf 138546787123246) (lf 1843353) (lf 1843353)) (node (lf 66528440393833) (lf 1098955282677751820) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074084997) (lf 1958111) (lf 1004410480183771174) (lf 11074084997)) (node (lf 1826959) (lf 1116999921515298860) (lf 76973062193164) (lf 1826959)) (node (lf 35738222026781) (lf 756690503600504860) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1135020364117164096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3227943) (lf 1004410481391730744) (lf 1155085)) (node (lf 2751766537) (lf 119859854393428) (lf 1044916484659019796) (lf 2751766537)) (node (lf 1908935) (lf 8855211866882985787432) (lf 1908935) (lf 1908935)) (node (lf 16712016103) (lf 1135024762163740756) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 3391829) (lf 1044943972181205062) (lf 12013707411)) (node (lf 7449468967) (lf 819734300642885648) (lf 828755797172748330) (lf 7449468967)) (node (lf 1080987069898670224) (lf 1080958476085624876) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986896947) (lf 945830694914506760) (lf 7986896947) (lf 7986896947))) (node (node (lf 6789122479188201341064) (lf 123156241842243) (lf 7231790284410349322248) (lf 6789122479188201341064)) (node (lf 11363716799950563344404) (lf 8043483061248158040088) (lf 107759387836476) (lf 11363716799950563344404)) (node (lf 138003542139083) (lf 1008923970718318638) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 882786897200971796) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4765048839) (lf 17249050865) (lf 860288695306485802) (lf 4765048839)) (node (lf 10805780625) (lf 138549404860462) (lf 738671709997269012) (lf 10805780625)) (node (lf 68723570745373) (lf 10469359644) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 1135030259721961536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3359031) (lf 1098983324787834936) (lf 774698310208405636)) (node (lf 128105521160357) (lf 1117015865977405536) (lf 828752495416639524) (lf 128105521160357)) (node (lf 50033081278475) (lf 102265856147496) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 9298240000213807661152) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704491029) (lf 3375457) (lf 111057922941002) (lf 5704491029)) (node (lf 7583834157) (lf 9297978747454954586128) (lf 936846584397135922) (lf 7583834157)) (node (lf 981902380672499858) (lf 1135001672419541036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131123) (lf 1004384090159480844) (lf 8121131123) (lf 8121131123))) (node (node (lf 1286173) (lf 1080953530431176720) (lf 765686707470549000) (lf 1286173)) (node (lf 9076653869361651925142) (lf 10200924184) (lf 134148204101692) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 100061195796534) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 105013293449236) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852675792886373586534460) (lf 891802892548751396) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 756690501989851164) (lf 9002956938666584981512) (lf 720662262378037388)) (node (lf 66524816023593) (lf 1134990677303099416) (lf 9003002008747719229510) (lf 66524816023593)) (node (lf 778331) (lf 927843783054721082) (lf 778331) (lf 778331))) (node (node (lf 11342520455) (lf 3178765) (lf 1098971775352168490) (lf 11342520455)) (node (lf 8412490009117514285188) (lf 113262784528448) (lf 882786895388966932) (lf 8412490009117514285188)) (node (lf 1728707) (lf 1134992876326354972) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 136353804124246) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973577) (lf 3293509) (lf 891820484734795844) (lf 1140973577)) (node (lf 1053944578863022218) (lf 702640711002193936) (lf 8560226089090658467876) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 819749693805674540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 860268901815189512) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 3309933) (lf 1099000918718709842) (lf 12282159251)) (node (lf 1089973376620322978) (lf 131951059927056) (lf 7674728341350577111096) (lf 1089973376620322978)) (node (lf 12618104422856248672326) (lf 981886979388424238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 1004413776973873164) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 2105595) (lf 1098968476817285156) (lf 872488965)) (node (lf 1319063) (lf 13087604776) (lf 765688909715030028) (lf 1319063)) (node (lf 94902964506261946789871642) (lf 1134990677303263256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17248821469) (lf 13825065024) (lf 17248821469) (lf 17248821469))) (node (node (lf 5033385995) (lf 3522845) (lf 1044940128856637490) (lf 5033385995)) (node (lf 1384489) (lf 15033983072) (lf 7748542319452104507412) (lf 1384489)) (node (lf 14430101703) (lf 9298140883638609985564) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 8043744299713359953998) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 936828446616682632) (lf 3490127) (lf 122608700719172) (lf 936828446616682632)) (node (lf 59926403915789) (lf 8855193839290336739344) (lf 882796790993616934) (lf 59926403915789)) (node (lf 1513262256791076880) (lf 102266124582956) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8657969257) (lf 122604673794056) (lf 8657969257) (lf 8657969257))) (node (node (lf 84122774184073) (lf 3219847) (lf 134148204101727) (lf 84122774184073)) (node (lf 7852236857) (lf 9298122862643030704144) (lf 8560226100085774745656) (lf 7852236857)) (node (lf 1794139) (lf 14630469678) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 1004392886789505044) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 2105473) (lf 1004417077253636134) (lf 13221601413)) (node (lf 2214830097) (lf 107214866432046) (lf 882782500026875916) (lf 2214830097)) (node (lf 8389107771) (lf 6715389547731715719196) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 138546787287104) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997286160605194) (lf 3326251) (lf 1004413779926663224) (lf 9887652997286160605194)) (node (lf 57727112224777) (lf 131954482479188) (lf 747687702123823140) (lf 57727112224777)) (node (lf 15638077637) (lf 837761893560336424) (lf 15638077637) (lf 15638077637)) (node (lf 132506789388457) (lf 1080987063388209236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013756563) (lf 3408215) (lf 1098987173548294214) (lf 12013756563)) (node (lf 3154485265) (lf 79170474721296) (lf 1044928579018129450) (lf 3154485265)) (node (lf 63228026200147) (lf 11543412780) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 1004423672310235144) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107127819) (lf 774708755769425936) (lf 9002677715489687502856) (lf 6107127819)) (node (lf 31339772698647) (lf 6346436649659320827928) (lf 111057922768956) (lf 31339772698647)) (node (lf 120410684874907) (lf 1080983764853276718) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 1004411578487455764) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13355786375) (lf 17248952545) (lf 882810541734133802) (lf 13355786375)) (node (lf 1335331) (lf 927848737836482614) (lf 7748380189865518874644) (lf 1335331)) (node (lf 516155) (lf 1080949679992455196) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 13825114190) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3359035) (lf 122608700391484) (lf 1171471)) (node (lf 1044928033423917192) (lf 5756068777307456864272) (lf 828752498637864996) (lf 1044928033423917192)) (node (lf 12175256455500754599946) (lf 1080956277062369320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255266891) (lf 122605479125012) (lf 8255266891) (lf 8255266891))) (node (node (lf 702645114753925252) (lf 3490145) (lf 1004418179583852624) (lf 702645114753925252)) (node (lf 7583637521) (lf 8855274904083629555728) (lf 9002902918560800620594) (lf 7583637521)) (node (lf 51132995625029) (lf 9150593961442522431532) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131109) (lf 860278797688422412) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521677) (lf 878294296514854936) (lf 7231952413996934955016) (lf 51129505521677)) (node (lf 4362543159) (lf 1080947480969199640) (lf 9002920942854914785348) (lf 4362543159)) (node (lf 68725718556701) (lf 1116992771199598646) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 1098959680724262932) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1335429) (lf 140754468946164) (lf 936853736860024868) (lf 1335429)) (node (lf 990878240020267148) (lf 13087506460) (lf 1044909887589253128) (lf 990878240020267148)) (node (lf 136901614297257) (lf 119856968712216) (lf 9003002010946742485066) (lf 136901614297257)) (node (lf 1827035) (lf 1008908577555349562) (lf 1827035) (lf 1827035))) (node (node (lf 92919001325701) (lf 3326221) (lf 105015306321970) (lf 92919001325701)) (node (lf 30239724216359) (lf 119859854393408) (lf 945837291111677972) (lf 30239724216359)) (node (lf 1459221259480481796) (lf 119857237147676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 138553095848026) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3227975) (lf 1004413780731969604) (lf 44531361882121)) (node (lf 3020251149) (lf 8043483056850111528976) (lf 8560280132286187012132) (lf 3020251149)) (node (lf 131405532684431) (lf 927836086473179180) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 738665112055087112) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429905047) (lf 3482023) (lf 120953527591004) (lf 14429905047)) (node (lf 4094107699) (lf 7896134284241535614992) (lf 882806689282687032) (lf 4094107699)) (node (lf 135804116164807) (lf 1135009369000722478) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1004423672578670604) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 860285396503117862) (lf 1409392645)) (node (lf 1269911) (lf 107213926809644) (lf 7305739392490930634764) (lf 1269911)) (node (lf 102816351084699) (lf 8265123213309972791320) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 15033172032) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3490079) (lf 1098976173398417458) (lf 11476770955)) (node (lf 57727112241189) (lf 16913031292) (lf 8560226080294565445652) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 9298239962830412316700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 8265123242996786741326) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1204243) (lf 3244369) (lf 909835982755938374) (lf 1204243)) (node (lf 11611226276) (lf 774698305040252944) (lf 7748515307749944885286) (lf 11611226276)) (node (lf 16174948559) (lf 8855274919476792344620) (lf 16174948559) (lf 16174948559)) (node (lf 140753663541480) (lf 891817738707189768) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12416393367) (lf 3506557) (lf 6789032397843495747592) (lf 12416393367)) (node (lf 4093943829) (lf 9150593946049359642640) (lf 9002956965054864048184) (lf 4093943829)) (node (lf 51133398212635) (lf 16912449582) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259515448) (lf 1004396185324437524) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 7231862348606289805445) (lf 8658067521) (lf 1044940128051331110) (lf 7231862348606289805445)) (node (lf 4362346521) (lf 113262784528430) (lf 9003056020057410568204) (lf 4362346521)) (node (lf 4362575901) (lf 774704903452196892) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 1117010363385823296) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3211569) (lf 1004418177973239864) (lf 95117487743115)) (node (lf 57728185999369) (lf 1008923977362178134) (lf 765702100633337892) (lf 57728185999369)) (node (lf 15637979273) (lf 1080956277062221864) (lf 15637979273) (lf 15637979273)) (node (lf 16712081641) (lf 8265123247394833252438) (lf 16712081641) (lf 16712081641))) (node (node (lf 1220629) (lf 3359067) (lf 945866978798223434) (lf 1220629)) (node (lf 7583686697) (lf 1116971880478523408) (lf 936842188229836842) (lf 7583686697)) (node (lf 102158438002440724053245970) (lf 131952938975276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 105012488142856) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 878304191582781456) (lf 8117306057544056471560) (lf 10537361547)) (node (lf 93696104730989123407757334) (lf 92369177608216) (lf 1098992666072973372) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1135030259721961518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 945860935041040404) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 1004411579963850794) (lf 7305658333200028598407)) (node (lf 417827) (lf 1080971125167358006) (lf 9002776801278559600660) (lf 417827)) (node (lf 1564855) (lf 8855256896282189807644) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 131955220676686) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301723147) (lf 3244349) (lf 122609505796156) (lf 5301723147)) (node (lf 1400875) (lf 684626312492679184) (lf 909817289648865316) (lf 1400875)) (node (lf 120410416439435) (lf 11274977320) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 107764958093380) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771907383428) (lf 3195235) (lf 122609506025552) (lf 85771907383428)) (node (lf 11216124835160998084624) (lf 927820693310537744) (lf 1044932977333436466) (lf 11216124835160998084624)) (node (lf 46734814781461) (lf 9298276000423524368428) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 1004400582834143244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569869) (lf 10939990040) (lf 828737105475076104) (lf 51131384569869)) (node (lf 35737953558569) (lf 819738700702728216) (lf 9002947964452679057476) (lf 35737953558569)) (node (lf 139103322218715) (lf 131953610063926) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 860280998322323492) (lf 68727732019261) (lf 68727732019261)))))) (node (node (node (node (node (lf 155653) (lf 68727329366077) (lf 1004403882979688484) (lf 155653)) (node (lf 86322065875085) (lf 963877532842246168) (lf 7748515291257270468616) (lf 86322065875085)) (node (lf 66524279136281) (lf 927825091357048856) (lf 990899677409542212) (lf 66524279136281)) (node (lf 123160135155868) (lf 8265105215404137693238) (lf 123160135155868) (lf 123160135155868))) (node (node (lf 9740061023700435124228) (lf 3318163) (lf 1044940128319766570) (lf 9740061023700435124228)) (node (lf 1351717) (lf 1008908582051905594) (lf 828743699323617300) (lf 1351717)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 15033172052) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892722831) (lf 3506497) (lf 127558314950716) (lf 13892722831)) (node (lf 102815948431499) (lf 8855121781696298680336) (lf 7748515306650433257508) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 927833887852838952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 120959097626716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838675991) (lf 3211625) (lf 1044950569250971730) (lf 5838675991)) (node (lf 63225610002451) (lf 1080943082922835984) (lf 909828284765143096) (lf 63225610002451)) (node (lf 64327135043605) (lf 1080963973643681838) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885498596) (lf 882810539720867852) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 1204363) (lf 1056891) (lf 1004423674189283364) (lf 1204363)) (node (lf 221207) (lf 1135014318951071772) (lf 9002677717688710758412) (lf 221207)) (node (lf 136351858475160) (lf 927825091759816728) (lf 9003056058540317540434) (lf 136351858475160)) (node (lf 53332555735073) (lf 131953878499386) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11342651529) (lf 3424537) (lf 891817741525762098) (lf 11342651529)) (node (lf 100616656707719) (lf 138551552344128) (lf 7674728321559367811092) (lf 100616656707719)) (node (lf 56630687948871) (lf 7896134290838605381660) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 138554572243056) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3195211) (lf 990899676537126980) (lf 79724190736521)) (node (lf 4094009381) (lf 756683905322778640) (lf 765703200144965670) (lf 4094009381)) (node (lf 8781650092016033906830) (lf 1135001672419229740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 1004396184519131144) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 3375481) (lf 127556167499880) (lf 31337759285257)) (node (lf 4094058517) (lf 963849490866536464) (lf 7674755362948341383224) (lf 4094058517)) (node (lf 2040023) (lf 123151745286190) (lf 2040023) (lf 2040023)) (node (lf 16577650871) (lf 76973062479884) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 122606687060006) (lf 4630814725)) (node (lf 1564823) (lf 94568939421740) (lf 9002839847275296391180) (lf 1564823)) (node (lf 9224227823600260169882) (lf 9298167903037351002136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 963883575726948416) (lf 843811) (lf 843811))) (node (node (lf 13624369291) (lf 3309861) (lf 122607895019576) (lf 13624369291)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 9002956945263654748180) (lf 57728185999399)) (node (lf 1712327) (lf 774711500521963560) (lf 1712327) (lf 1712327)) (node (lf 136905372803303) (lf 1008923970718318676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570453523) (lf 3195219) (lf 990900776048754758) (lf 5570453523)) (node (lf 3154468903) (lf 8855211853688846254096) (lf 9002812842170206535722) (lf 3154468903)) (node (lf 15101206673) (lf 963864884029161516) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 1004413776705437704) (lf 1990771) (lf 1990771))) (node (node (lf 12416393365) (lf 3441023) (lf 630578721870413832) (lf 12416393365)) (node (lf 11363716799950966112292) (lf 702645107840745496) (lf 936856480001851452) (lf 11363716799950966112292)) (node (lf 104576584825608357357961242) (lf 131948912214062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 105013293056020) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4764803079) (lf 8657969217) (lf 1099000915765919782) (lf 4764803079)) (node (lf 10805813401) (lf 131952334995502) (lf 7674584206371291693076) (lf 10805813401)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1135026961187029056) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3424565) (lf 105015709368376) (lf 95118293049477)) (node (lf 128105521160359) (lf 1135026965952036954) (lf 7674647265562168016932) (lf 128105521160359)) (node (lf 1044949476048404616) (lf 8855256902879259574312) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1925227) (lf 9150593986731289870426) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 3244381) (lf 1044946171204460618) (lf 46731190542357)) (node (lf 3020234769) (lf 8264961079325340647440) (lf 828760195219259442) (lf 3020234769)) (node (lf 133605092909203) (lf 1008900880974118956) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 1099000913752653832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 981891930814890000) (lf 8117315064743311228936) (lf 12550627467)) (node (lf 100617327796375) (lf 94568200896536) (lf 1098999263142838332) (lf 100617327796375)) (node (lf 53332555816989) (lf 102266795671606) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 1044940126843371540) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155655) (lf 114852675792889672658419772) (lf 882795693293994020) (lf 155655)) (node (lf 121506840682645) (lf 1080971123154092056) (lf 8560226073697495678984) (lf 121506840682645)) (node (lf 3825541145) (lf 1008889885857677336) (lf 9002947965552190685254) (lf 3825541145)) (node (lf 138553499295900) (lf 9150666024534118629430) (lf 138553499295900) (lf 138553499295900))) (node (node (lf 92918464454791) (lf 3227913) (lf 93465736896554) (lf 92918464454791)) (node (lf 125905424130181) (lf 1335360) (lf 8560117993903508357140) (lf 125905424130181)) (node (lf 1614019) (lf 1008892084880932892) (lf 1614019) (lf 1614019)) (node (lf 1099005867796758692) (lf 119861129461846) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187857) (lf 3195205) (lf 134153237332028) (lf 1187857)) (node (lf 1053944578930204834) (lf 702640709794234384) (lf 9002893903664964468772) (lf 1053944578930204834)) (node (lf 61028197556295) (lf 8265105207707556298792) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 860264503768612872) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893319) (lf 3178861) (lf 1098993765584617535) (lf 10268893319)) (node (lf 133602945163411) (lf 9664364560) (lf 1044936275599523896) (lf 133602945163411)) (node (lf 1761367) (lf 12482723886) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 891789698409218060) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597587) (lf 1007711) (lf 90167202013220) (lf 1597587)) (node (lf 778263) (lf 878304193193394216) (lf 747674507984289804) (lf 778263)) (node (lf 1531963) (lf 981868287690965016) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 8855446063959214129210) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 5033271307) (lf 3391773) (lf 1004418177570586674) (lf 5033271307)) (node (lf 1035920284480454790) (lf 14362894422) (lf 9002893894868871446548) (lf 1035920284480454790)) (node (lf 12027664488512300269574) (lf 1080949679992766492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 1008919572671791182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817677) (lf 3342667) (lf 1044957722250641476) (lf 114909770817677)) (node (lf 7315365933) (lf 756683907872915472) (lf 7231952430489609371686) (lf 7315365933)) (node (lf 62127843434513) (lf 8264961094718503436332) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 1004403881100640264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 1099005860212703327) (lf 10330428896601853558792)) (node (lf 7852154901) (lf 8043744265628499492880) (lf 909828287046959160) (lf 7852154901)) (node (lf 16711950489) (lf 13825065006) (lf 16711950489) (lf 16711950489)) (node (lf 66528440393785) (lf 1099000914021089292) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221568645) (lf 1958079) (lf 1004411579695415334) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 1135001675037114412) (lf 1098955282677465100) (lf 8191210140627507527822)) (node (lf 68723839311931) (lf 92369446043676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 123151745450048) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3309863) (lf 891817741928415288) (lf 80999653353768227677749252)) (node (lf 7046766629) (lf 123151745450019) (lf 9003056024455457079316) (lf 7046766629)) (node (lf 1630345) (lf 9150359772062875484200) (lf 1630345) (lf 1630345)) (node (lf 136904835915945) (lf 1008926169741606996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3424597) (lf 1044957722384859206) (lf 14161191059)) (node (lf 91277957943849737030778894) (lf 837748699420803088) (lf 9002839863767970807850) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1116987273641459756) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1004418174752014344) (lf 8255332435) (lf 8255332435))) (node (node (lf 1269787) (lf 878285499884830736) (lf 7748299118475156291592) (lf 1269787)) (node (lf 11363716799950965997588) (lf 8264843990133075312664) (lf 1098986069003108412) (lf 11363716799950965997588)) (node (lf 121510733373595) (lf 1080981565829988398) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 1004410478975811604) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9597689991) (lf 17249050849) (lf 1004403883382341674) (lf 9597689991)) (node (lf 15100813465) (lf 138551552344110) (lf 9002749779680795328532) (lf 15100813465)) (node (lf 95509714830349899919622172) (lf 927827290380156956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 1117024657037197376) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523466) (lf 3424567) (lf 1099000916973879352) (lf 774704907479523466)) (node (lf 128104447385737) (lf 1135030264486920288) (lf 7674674287159932289060) (lf 128104447385737)) (node (lf 58829174300683) (lf 11274813480) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 9298276037806919712880) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 122609103372362) (lf 83418980732527781374738436)) (node (lf 7583670289) (lf 837748699823554576) (lf 97863783120946) (lf 7583670289)) (node (lf 1089988771729391762) (lf 8855419034664868462636) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 860277698176778252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025429) (lf 1080971122617221136) (lf 765686710691774472) (lf 33537051025429)) (node (lf 9076653869361651826838) (lf 927825091356901400) (lf 8117459212916736180292) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 963870381587300406) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 81371108990996) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1106053) (lf 139105067245789) (lf 1004411579561197604) (lf 1106053)) (node (lf 8117288054694580748428) (lf 878296495806578716) (lf 8560280116893024223240) (lf 8117288054694580748428)) (node (lf 66524816023577) (lf 113259898847256) (lf 9002947967751213940810) (lf 66524816023577)) (node (lf 778327) (lf 102260219052090) (lf 778327) (lf 778327))) (node (node (lf 84122371432581) (lf 3195149) (lf 1099000916034355242) (lf 84122371432581)) (node (lf 1026913085091496068) (lf 117653516058659) (lf 891794094777925652) (lf 1026913085091496068)) (node (lf 1613893) (lf 113260167282716) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 138552827412566) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898505) (lf 3342661) (lf 1004411581708681284) (lf 44531361898505)) (node (lf 1417261) (lf 85771570872336) (lf 936838889694953508) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 837764092583591980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 666607518017028104) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 3342701) (lf 1044956072647655516) (lf 14429642899)) (node (lf 1089971177395601554) (lf 136349106503696) (lf 7748515317645549535288) (lf 1089971177395601554)) (node (lf 12618104422856248672278) (lf 1008908577555300398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 945832893937762316) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 1099000915631702052) (lf 1409359877)) (node (lf 1319055) (lf 92364614205475) (lf 9002812825677532119052) (lf 1319055)) (node (lf 94905178124558541550665770) (lf 8043744270026546003992) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821457) (lf 688192) (lf 17248821457) (lf 17248821457))) (node (node (lf 5033517067) (lf 3359007) (lf 1044957721042681906) (lf 5033517067)) (node (lf 2751782949) (lf 16107724912) (lf 9002920916466635718676) (lf 2751782949)) (node (lf 13893165191) (lf 8855446047466539712540) (lf 13893165191) (lf 13893165191)) (node (lf 66527500754985) (lf 8265105228598277226574) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 936836693155233932) (lf 3539279) (lf 1098986074036666436) (lf 936836693155233932)) (node (lf 59927477723149) (lf 774698303832293392) (lf 936839987327369254) (lf 59927477723149)) (node (lf 1513271052884099088) (lf 837764094328520748) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584161873) (lf 882810539452432392) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268893333) (lf 3375485) (lf 134155384815724) (lf 10268893333)) (node (lf 3825508373) (lf 8265123208911926280208) (lf 936849884811231288) (lf 3825508373)) (node (lf 51133398278219) (lf 15033172014) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024313) (lf 860278798225293332) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 11074183301) (lf 8658067577) (lf 1004418176765280294) (lf 11074183301)) (node (lf 4362346525) (lf 10939269166) (lf 936825695555420172) (lf 4362346525)) (node (lf 33539064438813) (lf 6862963500321660567580) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 981902372551442496) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997285959254020) (lf 3359023) (lf 936853738202202168) (lf 9887652997285959254020)) (node (lf 3825541129) (lf 136352529055828) (lf 8117315080136474017828) (lf 3825541129)) (node (lf 14027366537) (lf 92363272077352) (lf 14027366537) (lf 14027366537)) (node (lf 16712016101) (lf 1117015860944044116) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 3424599) (lf 1098987168514957382) (lf 14161240211)) (node (lf 7583686701) (lf 963849490866225168) (lf 93465736609834) (lf 7583686701)) (node (lf 63228026216531) (lf 117659287601196) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 1044940126038065160) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107389979) (lf 878296495001272336) (lf 6125057697579801018376) (lf 6107389979)) (node (lf 65424767508519) (lf 756688303369289752) (lf 990906273405468732) (lf 65424767508519)) (node (lf 9224371956933029675210) (lf 1135026961187029038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712016057) (lf 909808494965243924) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11208351879) (lf 1157563659344281824) (lf 882798991828877354) (lf 11208351879)) (node (lf 303139) (lf 107214598209590) (lf 747678909252026388) (lf 303139)) (node (lf 516151) (lf 1116978477548290076) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 117661569302606) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973579) (lf 3391803) (lf 108864469516348) (lf 1140973579)) (node (lf 8560118005452542083208) (lf 6346364587667236257808) (lf 9002839860469435924516) (lf 8560118005452542083208)) (node (lf 12175328513094792527882) (lf 1116985074618204200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 122606552866852) (lf 7181262891) (lf 7181262891))) (node (node (lf 702645114753925252) (lf 3514795) (lf 990906280049344592) (lf 702645114753925252)) (node (lf 7583834129) (lf 9150422809263519252496) (lf 8117504239017405317170) (lf 7583834129)) (node (lf 64327672045651) (lf 9298167914032467279916) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131093) (lf 1004393985764278284) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537050976269) (lf 774708756306296856) (lf 7674674271766769500168) (lf 33537050976269)) (node (lf 3825655849) (lf 1116976278525034520) (lf 7748569367438147846212) (lf 3825655849)) (node (lf 12839492374438441861204) (lf 1135007169977516086) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298289549712696230074) (lf 1099000914557960212) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1597573) (lf 1153060609606975708) (lf 1004417077119418404) (lf 1597573)) (node (lf 990879889489035404) (lf 927848736091652124) (lf 9003056017858387312648) (lf 990879889489035404)) (node (lf 136901614297241) (lf 123155503644696) (lf 8117513262709334491216) (lf 136901614297241)) (node (lf 1827031) (lf 1080966172667019322) (lf 1827031) (lf 1827031))) (node (node (lf 11342520453) (lf 3457297) (lf 122607492366386) (lf 11342520453)) (node (lf 30239724199943) (lf 123156241842240) (lf 990873288056471572) (lf 30239724199943)) (node (lf 11953940565910645915652) (lf 123155772080156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 131956428636256) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957261) (lf 3260743) (lf 1004417079266902084) (lf 5435957261)) (node (lf 7315234859) (lf 8264843985735028801552) (lf 990882085223497764) (lf 7315234859)) (node (lf 8781650092566125297862) (lf 94563637510188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 1004392885984198664) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 3178869) (lf 122610311331932) (lf 1253401)) (node (lf 3825623077) (lf 8043708236831480463376) (lf 9002893914660080746552) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 524334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1044940126306500620) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 1004400584578973734) (lf 2483134469)) (node (lf 1269903) (lf 819749701120606252) (lf 7453313345080875483148) (lf 1269903)) (node (lf 855786745484361882) (lf 8855419023669752184856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 16107044928) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3522847) (lf 1098983324385181746) (lf 13624254603)) (node (lf 3825541159) (lf 113255335444515) (lf 936830093601931284) (lf 3825541159)) (node (lf 14027382981) (lf 774711497971826728) (lf 14027382981) (lf 14027382981)) (node (lf 108807751488355205487820840) (lf 9150593980134220103758) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3260753) (lf 1004413780866187334) (lf 3422724115)) (node (lf 95119165653132) (lf 94567664025616) (lf 9002893904764476096550) (lf 95119165653132)) (node (lf 14027448465) (lf 9150422824656682041388) (lf 14027448465) (lf 14027448465)) (node (lf 132507124957392) (lf 891787499385962504) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 88520954912905) (lf 3539325) (lf 630578718649188360) (lf 88520954912905)) (node (lf 7852236837) (lf 9298167898639304491024) (lf 8560280143281303289912) (lf 7852236837)) (node (lf 67626072694859) (lf 1008919572671741998) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872496543863466164280) (lf 860285395295158292) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 8658034801) (lf 1044957720237375526) (lf 1105927)) (node (lf 6509830169) (lf 13086916654) (lf 6567779561946705330196) (lf 6509830169)) (node (lf 8389140541) (lf 7895981168451274506268) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1135024762163740736) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3244337) (lf 990896933730746424) (lf 95118293049483)) (node (lf 101716168335525) (lf 1080981571400237142) (lf 765702103854563364) (lf 101716168335525)) (node (lf 1908945) (lf 1116985074618056744) (lf 1908945) (lf 1908945)) (node (lf 136905372803241) (lf 9150566962934502342742) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1677893651) (lf 3391835) (lf 1004418179181199434) (lf 1677893651)) (node (lf 4362461201) (lf 1134986279256440848) (lf 9002956957358282653738) (lf 4362461201)) (node (lf 102158438020455122562727954) (lf 136350985551916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 74774039224328) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 107212047908880) (lf 8560027915313891016712) (lf 12550643867)) (node (lf 93696104730988573316399126) (lf 8855193843688383250456) (lf 990907372917112892) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 1117024657037197358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 945837291984273428) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3219847) (lf 909832139498405930) (lf 1122313)) (node (lf 1351843) (lf 1135014320695902262) (lf 6789203541226405904404) (lf 1351843)) (node (lf 4362575929) (lf 837755296893321244) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 136353267253326) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723143) (lf 3350935) (lf 122609640030268) (lf 5301723143)) (node (lf 58827831894059) (lf 83572547584016) (lf 936838887815741476) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 123156577386536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 122608834625599) (lf 16846250155) (lf 16846250155))) (node (node (lf 85772108734596) (lf 3228003) (lf 1098992666072973375) (lf 85772108734596)) (node (lf 1466419) (lf 79170474868752) (lf 9003056040948131495986) (lf 1466419)) (node (lf 64327135158293) (lf 837769590141796398) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 860288693293219852) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85835946946058649289785356) (lf 13087473688) (lf 9002839845076273135624) (lf 85835946946058649289785356)) (node (lf 35737953558553) (lf 8855256894083166552088) (lf 8117513256112264724548) (lf 35737953558553)) (node (lf 123709890977949) (lf 136351656640566) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727731888189) (lf 1004396186398179364) (lf 68727731888189) (lf 68727731888189)))))) (node (node (node (node (node (lf 286725) (lf 68727329235005) (lf 105014366797860) (lf 286725)) (node (lf 121506572230805) (lf 981891931351760920) (lf 8117450172732132589576) (lf 121506572230805)) (node (lf 4362543145) (lf 83568521379864) (lf 9003002007648207601732) (lf 4362543145)) (node (lf 1135030266232520860) (lf 8265123229802647207990) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 9740061028098481635332) (lf 3326211) (lf 1044928579018416170) (lf 9740061028098481635332)) (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 7231952420594004721684) (lf 88255274378863047984037892)) (node (lf 581699) (lf 10469507100) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 16107044948) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706443) (lf 3522881) (lf 12818677820) (lf 13892706443)) (node (lf 129205167038635) (lf 9150269686876188377104) (lf 8117450188125295378468) (lf 129205167038635)) (node (lf 1695823) (lf 963862685006069800) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 127558314950719) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838659603) (lf 3228009) (lf 1044957723190165586) (lf 5838659603)) (node (lf 63225878437907) (lf 1116971880478670864) (lf 936849882932019256) (lf 63225878437907)) (node (lf 12544308438262509879364) (lf 1116992771199516718) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 138554908754148) (lf 882782499154460684) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1335435) (lf 1056887) (lf 1044940127917113380) (lf 1335435)) (node (lf 778267) (lf 774711505823563816) (lf 6272631652368769122316) (lf 778267)) (node (lf 1116994424628641944) (lf 7896134288639582126104) (lf 1099005860212736104) (lf 1116994424628641944)) (node (lf 12987084341976450695248) (lf 136351925076026) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 6198790635083801870468) (lf 3490073) (lf 1004411580500721714) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 13826023502) (lf 7748515297854340235284) (lf 127005875314855)) (node (lf 47834057990151) (lf 8265069172313467502620) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 138555109113976) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 3244363) (lf 1004423676336767044) (lf 114908697059469)) (node (lf 3020201997) (lf 6715371526736136437776) (lf 765703203366191142) (lf 3020201997)) (node (lf 1712209) (lf 819749694476828716) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 860285394489851912) (lf 1974385) (lf 1974385))) (node (node (lf 84626873552489231146975240) (lf 3408249) (lf 127550597431391) (lf 84626873552489231146975240)) (node (lf 7852236851) (lf 1008885487811330064) (lf 7748542339243313807416) (lf 7852236851)) (node (lf 1761433) (lf 131948912050222) (lf 1761433) (lf 1761433)) (node (lf 9150697582724241866934) (lf 122604942622732) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9463472261) (lf 2023647) (lf 882810541465698342) (lf 9463472261)) (node (lf 1826967) (lf 107213927120940) (lf 882782497342455820) (lf 1826967)) (node (lf 4362575931) (lf 9150666008041444212760) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 1008919572671742016) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3326245) (lf 882810542673657912) (lf 13624500363)) (node (lf 57727112241161) (lf 1135020368882270286) (lf 8560280123490093989908) (lf 57727112241161)) (node (lf 15638077639) (lf 7895981175048344272936) (lf 15638077639) (lf 15638077639)) (node (lf 16175145191) (lf 1080981565829988436) (lf 16175145191) (lf 16175145191))) (node (node (lf 10134659219) (lf 3227987) (lf 1004423676470984774) (lf 10134659219)) (node (lf 7449468971) (lf 9150359758868735950864) (lf 828755793951522858) (lf 7449468971)) (node (lf 16174948497) (lf 981879282807078956) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 936853734980976648) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715631349897) (lf 3506559) (lf 6051198663690790535176) (lf 101715631349897)) (node (lf 11363716799950966112276) (lf 702645109048705048) (lf 990899676335603772) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 136347495596078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130745) (lf 122605479100436) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4764852231) (lf 8657838145) (lf 860285396771553322) (lf 4764852231)) (node (lf 10805813393) (lf 131954482479150) (lf 7748371182666264117268) (lf 10805813393)) (node (lf 8389107757) (lf 837755296490569756) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1080987063388209216) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 3506485) (lf 101162318291000) (lf 6346382602072256233604)) (node (lf 128104447402121) (lf 1080987068958376032) (lf 801730900873592868) (lf 128104447402121)) (node (lf 1663051) (lf 9150404808059149271080) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 9298239996915272777818) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074117) (lf 3277149) (lf 1044957722653294666) (lf 46730922074117)) (node (lf 7583670313) (lf 8855256889685120040976) (lf 9002839868166017318962) (lf 7583670313)) (node (lf 133605361344659) (lf 1080958476085788716) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 860268902083624972) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1008895936393117712) (lf 8560036922513145774088) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 8855211858086892765208) (lf 127550597431356) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 12214337590) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 1044916484390510612) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 155659) (lf 114852675792889672658288700) (lf 1004410480049553444) (lf 155659)) (node (lf 121506840682637) (lf 1116999920173121560) (lf 936823496532164616) (lf 121506840682637)) (node (lf 8120639513) (lf 1080947480969347096) (lf 8117513257211776352326) (lf 8120639513)) (node (lf 1826911) (lf 9298239977124063477814) (lf 1826911) (lf 1826911))) (node (node (lf 9731907719) (lf 3293449) (lf 122606955888682) (lf 9731907719)) (node (lf 774711505958748292) (lf 548928) (lf 828743702544842772) (lf 774711505958748292)) (node (lf 1630403) (lf 1080949679992602652) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 123159664394326) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3227973) (lf 134155384815676) (lf 9346855575561)) (node (lf 1053936882281627786) (lf 6715317483540607893520) (lf 891802893421166628) (lf 1053936882281627786)) (node (lf 43435743043599) (lf 8265123222106065813544) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314358828) (lf 630578720997998600) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12282175639) (lf 3195245) (lf 1098993770618060882) (lf 12282175639)) (node (lf 133603213598867) (lf 117657408552976) (lf 101162318004280) (lf 133603213598867)) (node (lf 65426781003847) (lf 102260219002926) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 1004411577950584844) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 974943) (lf 122606553235492) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 107213658521640) (lf 747674511205515276) (lf 86441664369572614215221262)) (node (lf 33539064487979) (lf 1008889885857841176) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450596896) (lf 9298167921729048674362) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 2885804043) (lf 3440925) (lf 990896933328093234) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 14631329882) (lf 7748524305053594992660) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 1134992876326518812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1080977167783460942) (lf 1908841) (lf 1908841))) (node (node (lf 720655664502898824) (lf 3359055) (lf 107764958199876) (lf 720655664502898824)) (node (lf 7315234829) (lf 7895963147455695224848) (lf 8560118003799113007142) (lf 7315234829)) (node (lf 62128917192721) (lf 9150404810258172526636) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 105012487749640) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 1099005867393450088) (lf 10330428900450345598984)) (node (lf 4094107685) (lf 8265105194513416765456) (lf 7748569360841078079544) (lf 4094107685)) (node (lf 2039961) (lf 688174) (lf 2039961) (lf 2039961)) (node (lf 66528440295481) (lf 860277698713649172) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000375941) (lf 1827007) (lf 909832139229970470) (lf 10000375941)) (node (lf 1318945) (lf 1135014320024813612) (lf 7674728317161321299980) (lf 1318945)) (node (lf 4094124077) (lf 756690504942682140) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 131948912214080) (lf 1925349) (lf 1925349))) (node (node (lf 9887580933094851559428) (lf 3162411) (lf 1004411580903374904) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 123156241842260) (lf 1098959680724369428) (lf 31338833158153)) (node (lf 15637995657) (lf 9297933724652820332584) (lf 15637995657) (lf 15637995657)) (node (lf 15638257833) (lf 1117012562409111636) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 3490133) (lf 108858899685446) (lf 12013723795)) (node (lf 3154485289) (lf 79169132544016) (lf 882798990016872490) (lf 3154485289)) (node (lf 50033618231379) (lf 1135001672419377196) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 990896930509520904) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 878287698908119056) (lf 8559955857719852957704) (lf 3959660571)) (node (lf 1499191) (lf 8855139800492854706200) (lf 108858899480636) (lf 1499191)) (node (lf 138003542139035) (lf 1135024762163740718) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114361) (lf 891817739512496148) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10134560903) (lf 17249018097) (lf 105014769451050) (lf 10134560903)) (node (lf 15100813457) (lf 100066497396790) (lf 747678906030800916) (lf 15100813457)) (node (lf 1564735) (lf 85767544487964) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1135039055815114816) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3506487) (lf 107764957872188) (lf 774704907278172292)) (node (lf 828755251310133384) (lf 1117024662070427760) (lf 8117396144929766834212) (lf 828755251310133384)) (node (lf 58829979607051) (lf 927833887450071080) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960523) (lf 122604673818632) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321931657363) (lf 3440993) (lf 1098989367538212938) (lf 86321931657363)) (node (lf 4362412049) (lf 7896044212248988041232) (lf 1098976173398392882) (lf 4362412049)) (node (lf 1089990970752647314) (lf 9298140892434703007788) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599349) (lf 738667311078342668) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 1116999919636250640) (lf 9002812823478508863496) (lf 33537051025421)) (node (lf 9076653868811560468630) (lf 963853888912736280) (lf 9002902928456405270596) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 1008906378532094006) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 122605479493652) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 1138821) (lf 141304224719069) (lf 909832139095752740) (lf 1138821)) (node (lf 990879889489084564) (lf 107212853067804) (lf 990866692060708872) (lf 990879889489084564)) (node (lf 66524279021593) (lf 10201235480) (lf 8117513259410799607882) (lf 66524279021593)) (node (lf 778319) (lf 963872580610555962) (lf 778319) (lf 778319))) (node (node (lf 92918464454789) (lf 3244301) (lf 860288695843356722) (lf 92918464454789)) (node (lf 1026915284114751620) (lf 117653516083264) (lf 909808493555843092) (lf 1026915284114751620)) (node (lf 1459221260487139394) (lf 10469670940) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 123159932829786) (lf 7047274535) (lf 7047274535))) (node (node (lf 18143082815497) (lf 3162439) (lf 909834889686761540) (lf 18143082815497)) (node (lf 3020251173) (lf 7600761199080276983824) (lf 9002947946860493013028) (lf 3020251173)) (node (lf 131405666967755) (lf 94562295332908) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 1004384089891045384) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159239) (lf 3285391) (lf 1044956066809110620) (lf 12282159239)) (node (lf 1089973376418857106) (lf 138548129792016) (lf 8117450199120411656248) (lf 1089973376418857106)) (node (lf 12618104422856248573974) (lf 1080966172666970158) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 1004418175020449804) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 860280998456541222) (lf 2483101701)) (node (lf 1564833) (lf 1008913530189774888) (lf 828739301277106188) (lf 1564833)) (node (lf 94905178124558541550665754) (lf 8265105198911463276568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 14362001472) (lf 15101206689) (lf 15101206689))) (node (node (lf 9597722763) (lf 3408159) (lf 105015306715186) (lf 9597722763)) (node (lf 31338833174565) (lf 16644595832) (lf 7748569341049868779540) (lf 31338833174565)) (node (lf 14430036103) (lf 9298167905236374257692) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 9150548944137946316878) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 936836693155233928) (lf 3178833) (lf 1098986069003329604) (lf 936836693155233928)) (node (lf 95119232770189) (lf 6715389541134645952528) (lf 990883183661121574) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 8043618180232095678508) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991999184976) (lf 882780300131205128) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 101715094462601) (lf 3391869) (lf 5460866824533992112136) (lf 101715094462601)) (node (lf 7852204069) (lf 8855419019271705673744) (lf 9002947957855609290808) (lf 7852204069)) (node (lf 51133398278171) (lf 16107044910) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515496) (lf 1004393986301149204) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 13221666949) (lf 8658067569) (lf 990896932522786854) (lf 13221666949)) (node (lf 6509830173) (lf 13086752814) (lf 9003001976861882023948) (lf 6509830173)) (node (lf 68723570860061) (lf 774704902110019612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1008923970718318656) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997286160605188) (lf 3506479) (lf 1004417078461595704) (lf 9887652997286160605188)) (node (lf 7046897705) (lf 138551552344148) (lf 8560036937906308562980) (lf 7046897705)) (node (lf 1908933) (lf 11274666024) (lf 1908933) (lf 1908933)) (node (lf 136904835899561) (lf 1135030259721961556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161436819) (lf 3490135) (lf 1099000917913403462) (lf 14161436819)) (node (lf 4362461225) (lf 1008885487811018768) (lf 1098971775351881770) (lf 4362461225)) (node (lf 50033618214931) (lf 119858310889516) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 1044909887320743944) (lf 16443662547) (lf 16443662547))) (node (node (lf 85232590957988797898440714) (lf 89619861717008) (lf 6789140484234552836104) (lf 85232590957988797898440714)) (node (lf 93694038668630720082395158) (lf 6715371531134182948888) (lf 1044949469739221052) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 1080987063388209198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1004413777510744084) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 1004410480452206634) (lf 11208417415)) (node (lf 319523) (lf 1008906383028650038) (lf 9002758786880050085908) (lf 319523)) (node (lf 516143) (lf 1134992876326207516) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 119860592590926) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154255887) (lf 3440955) (lf 122608834625596) (lf 3154255887)) (node (lf 1044936279962468488) (lf 684626311284719632) (lf 882795691481989156) (lf 1044936279962468488)) (node (lf 12175328519691862294538) (lf 1134999473396121640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 105014367084580) (lf 16040943819) (lf 16040943819))) (node (node (lf 85772108734610) (lf 3539297) (lf 1004423677142073424) (lf 85772108734610)) (node (lf 11215908652483279650832) (lf 9297996761853464100880) (lf 936846586276347954) (lf 11215908652483279650832)) (node (lf 51132995624981) (lf 9150666019036560490540) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 1004396184787566604) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 107212584632344) (lf 8117396129536604045320) (lf 51129237020685)) (node (lf 3825655833) (lf 1134990677302951960) (lf 8560226106682844512324) (lf 3825655833)) (node (lf 12839492374438441861148) (lf 12214501430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 860278799299035172) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 140754468946140) (lf 945846088077295652) (lf 1138823)) (node (lf 270359) (lf 107212853379100) (lf 1098953083654602760) (lf 270359)) (node (lf 136901614182553) (lf 131951596797976) (lf 9002956978249003581520) (lf 136901614182553)) (node (lf 1827023) (lf 1116994970222854202) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3490065) (lf 882810542271004722) (lf 92919001391241)) (node (lf 56628540203047) (lf 123158389325888) (lf 1044916484390223892) (lf 56628540203047)) (node (lf 11953940565910645915652) (lf 131951865233436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 136354475212896) (lf 16577798375) (lf 16577798375))) (node (node (lf 44532435656713) (lf 3293511) (lf 945863686705791044) (lf 44532435656713)) (node (lf 24741897609229) (lf 8855139796094808195088) (lf 1044925280752042020) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 1008900880973807660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 860278797419986952) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745439023113) (lf 3228021) (lf 1098999263142838335) (lf 13745439023113)) (node (lf 3825623061) (lf 8265069165716397735952) (lf 7674737348549831868472) (lf 3825623061)) (node (lf 1843415) (lf 113254932676654) (lf 1843415) (lf 1843415)) (node (lf 16577880247) (lf 1044912086343999500) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 860288695038050342) (lf 4630618117)) (node (lf 1564827) (lf 94568939257900) (lf 7674674273965792755724) (lf 1564827)) (node (lf 1126004372998078634) (lf 9150566928849641881624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876647) (lf 16643981376) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3178789) (lf 1098976173398679602) (lf 11476787339)) (node (lf 2751782921) (lf 113262784577614) (lf 9002947938064399990804) (lf 2751782921)) (node (lf 1630405) (lf 6862963506918730334248) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 9298167932724164952142) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5570207763) (lf 3293521) (lf 1004417079401119814) (lf 5570207763)) (node (lf 11611226252) (lf 7600833256674315042832) (lf 9002956955159259398182) (lf 11611226252)) (node (lf 132506252353743) (lf 11543248940) (lf 132506252353743) (lf 132506252353743)) (node (lf 140753663541456) (lf 1004411577682149384) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10805780629) (lf 3359103) (lf 7674476113383164837896) (lf 10805780629)) (node (lf 7852236821) (lf 9150666003643397701648) (lf 990893080339775544) (lf 7852236821)) (node (lf 50033349713947) (lf 1080977167783411758) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259417144) (lf 1004400583371014164) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1006706695) (lf 8658034785) (lf 105014501408806) (lf 1006706695)) (node (lf 4362346513) (lf 117660831105070) (lf 6789140490831622602772) (lf 4362346513)) (node (lf 35738221912093) (lf 8264916049926136627228) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 1008926169741606976) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3309873) (lf 1004423675531460664) (lf 86321394720901)) (node (lf 92919941079177) (lf 1135024766928781398) (lf 6789203550022498926628) (lf 92919941079177)) (node (lf 1712265) (lf 1134999473395974184) (lf 1712265) (lf 1712265)) (node (lf 16175145129) (lf 9298140915524447191126) (lf 16175145129) (lf 16175145129))) (node (node (lf 46730922074131) (lf 3440987) (lf 990902975072010314) (lf 46730922074131)) (node (lf 7583834159) (lf 6863008529720864587792) (lf 1044928579286925354) (lf 7583834159)) (node (lf 102158438020456222074355730) (lf 138550008840236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 122604674187272) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 13087408144) (lf 738665112927502344) (lf 14698127515)) (node (lf 101717107957927) (lf 9150341748868272947224) (lf 1098993765584617532) (lf 101717107957927)) (node (lf 1810525) (lf 1135039055815114798) (lf 1810525) (lf 1810525)) (node (lf 8255266907) (lf 1004418175557320724) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 22541666164743) (lf 3227907) (lf 1004418177033715754) (lf 22541666164743)) (node (lf 1368227) (lf 107214866481210) (lf 801722101559345172) (lf 1368227)) (node (lf 4362575905) (lf 102265050841116) (lf 4362575905) (lf 4362575905)) (node (lf 6778560549) (lf 138552290541646) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301985295) (lf 3375425) (lf 120959097602108) (lf 5301985295)) (node (lf 90068884532267570048622626) (lf 684626313834856464) (lf 1044925280483246116) (lf 90068884532267570048622626)) (node (lf 981897982089117834) (lf 131952670539816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 122609103093823) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3309923) (lf 1099000918584492112) (lf 1237015)) (node (lf 3959873587) (lf 963849490866372624) (lf 1098976173398786098) (lf 3959873587)) (node (lf 64327672045637) (lf 100059853537326) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 1004403881369075724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127537679366701088780) (lf 927848735823216664) (lf 882780298319200264) (lf 85837127537679366701088780)) (node (lf 66524816023607) (lf 9150404799263056248856) (lf 8560235113882099269700) (lf 66524816023607)) (node (lf 139103053766813) (lf 927841584434233398) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558109) (lf 860285396368900132) (lf 70926889558109) (lf 70926889558109)))))))
set_option maxRecDepth 524288 in
private def p38306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc983462f8c2218baa98c71d0e3619aaa97c47b031e0f9aa96c96f135326ac4d4552b8c22095c2f7862aaa5354a4a958bd907fe2f5aa95c415080a3382a94c4170806104c5fc55279c9e39642a78e60aa4b1a8c3715407a592501c2bd942297bf20d441e88188adb1d8c2b6440188022f7aa91c1db01ba084a99fc86b10354cf693b933f0af64cf2a90cff5232615ec89c456d82ae15b2a8fc86b29421aa4335551d89221bfc335551b8cb6008c157444188f21102a8cc2310476072a673c04b00e2029a469c5a70ad1104647e88d28803100420883fd19cd100667a84011be5545e11c824703952ffe02c84a097bf2ffc5ef83fb18215456a8582650476085aa89c14d0add544630e86190b61543e03882aeaa1b186c30e85688d531aa43538850aa1709940e5531986c236a2934c493029a15b2933c7e90881389e71392670ae649a2713c5810af64c62650ce3f1942112c71354a190d65282a84c4930ad9541e34a80650d82021c9fdc989111f25a444753efa7de4fcc28493faaa0b09fc35182aa888711e4221550388f21fa4221550183ba0862a7fc8550ede203a919c26701c604d214bc27d0d120a5a918d23324620c749255233865a0c6491954fd8ce61b0224cc485093153ee13c80ab06050a1e1918286a9f319cc24e54f784fa0b741f582b0a9eb047409091baa9e701540b954f19d323a942f18e9ca3d347a4160921aa8cf122437a946729d553be01f849ea9db11e43aa8759087d53ae13c80b50605127e33c849e850f19e4376848504f202ac01f8303050e127a489c969122553a634580590529539e3448780a9cb014414754e380a20a5aa70c915114323f44505211a42248642bc92068feb193c32887f4a9bf05ac10054dd90b6120aa6dc61110c614bc31654d981c603744118075005d535e24286790935535608d8b90a92702aca4954d38cee201438654d1891e187c30e84baa99f02d418041399ab21c0c7504133827208d409954cd84fa015414a54cb86b60dc45a754c982ae15c21ecc47507b1531e01c849b0106222e445890ca49f00e4019924ea98b1a1407854c38072126aa60c02f28b60e341f554bf80a203c2a5ec0bd09fd52ee30e8195005e07641264b8b8a5e14a45c548d593822352a5cc237049204c2a5bc6110c5a07fca5ac96d296726e445647e38fca1f8c33542938dee1c92078c27d052503b6076801701e10ab613f82aca96302f428054af8d021f3437154ad8fce17fc40f54ab817a140aa54c5ff1041529e482897392ea25caa52c04f28de00baa51c7e103aa10daa50c71b10a1527e3b18157072908763a9866b0f2e1e1210dc21b04620872a47c64b291e1c32a4ec69b00d612c2a4dd2df29330214460888b9366222aa4bc2d325bd5256401870ca92700cc08d80d0a923192ca47c98d136225e2a46c6eb0e11522e37683230e115226073820504160932a43c12b01d5521624d94838e1a264648788cf93462642143c287119d52063d2819b07d5248e49182879362242a0dec03f04f20c7c33f8286836706f40d9824ca8ff19f40218585093d51f63328651094151ee12b822f0c5622d44e0896aa8f3171c117895d137222daa3bc1850f2206bc3df9475914e25d44d647d18e3e1cfa3e2c47503061e4c1ed87bf11d627044d2417d8d0a0a420bbc17d003205da3a1c7c50fa22142387c49128e91c2e387863d0e151cf639e88370e8551d637f80c70a0151ce9c782dd267151c633587250eaa2142a37c149028e0932a17c27d05ba0a3a464d46f1191208e102820b01ba09340a3942e904320844198822a85f09fc074802f040a082ca17544f8506513aa34c009000651a2290c61f0a41247e4b4891e922f26c4491487990f2245aa37c9b1130524ae246892aa8db26c4467494992322492440c881129151ae0048001130b1a54257487d90fa261248cc87d123151a637584f4a8cf13d444288d092571a1c2504885910a24aaa32c85d0f75518e4d888c8a8c309f414b545f829a05eaa2ec971113b266c44e4195832a0664017545b832e064c017418b831a062c01754598fce077c2ec545782960e523c4c08d012e00ba3c1c7890ca21e0aa2ad45528ae103c1fc8bf8a8af51546f983f71821515620583f308122ffaa29c329064e0c5c9194d37a8a611642238d371a72178469a5453a8a651542278d470bc23522a2ace1b0bc23862a29cd43089e3852a28c7350e624f02a27c14b0eb20e52a26c23304760862a25c6710f661de2a24c1dd03b650fa9b1d44928964d8c1d393b6a8970ecc1cd9378a8934dac9c383a127b5511e13f80230cb60ac2a22c235047a0862a1dc3df08494b7e13a828695434b7ca1d8aa126060e749b75443907620cc1828442a5bf4b7c1d9839b075e4ba2a20caaf0a9e2ab2a1ac83b106607742204aa187420edc97049ed93da2a844ee836114ad27b6a1a8a6706ba27b2a19d433152150ee96f943aa87f052c0178665072d4b7ea1f83a7077a4b7aa1fd2f507464d9aa1ec35f169b0dd45a6543ba5d64d841d59390a87338941bf8dfaa86f1cc439a93e6941f10242058a0ea86b0d7c1ba89d8a86729641af8ab4a86301d4a17c077049950b61af837516b550ae16e8342a443014c25051c7809e05ea8dcd1b9238e00cc01b9220a38f46e48e3803d236d46e601a803b008246e2a14c2630905) (ReplayFast.packedGroup 6 0x1774ad8d49f088156be0719588ab5b268448055ab82e205bc01755a9926625faad3c62f2aa206baad2c87d131d568e4638914ab435174317559f813e09acac7959d8486072a04bc09701c204caacdc4832abe06baaccd45b07d9565e07f8512ab2b1fcc2ee559381c2036c01755918c1a176aac7c09f2b1b09ac097558b831e0faa4dec103026d22dea5988b6916722cc4de5589814604caac3c5272b0b1b7c39e558381e60932ac0c313067955fe0c783ecaafb0284aa4557b80e20ab2abcc4cf026d55de35182acaaeb09a43008638aae7077c2ed5571899a04daab7c1e90fe6176aab6c165040155ae48289730c5d55a60258294aacf1f9c2ed556590ee242aab1c5450c71558602594dcaabf229c482553d83a21f6c2a785c4aa6f220448855298fb61712a8fc9a112d953e648988b88823104445d54f780aa53763428294a9b325ec4b554cf910e25aa037c06d00de0932a65c8831171531e117897ea9871c7c29154c18e3e1d02a5bc04b051d52862f8955aa92b151c39e549382ae1d8c1cb5489802a00840bd548584fe547aa3dc04f29b1519e027948891a7124c4695449a9ee0ab2a1fc47b298150a6308947aa4e71214a4249c98f2254f24e3c257296d271624294c68c57217c31549c38cee52523e2c4050f8927061419448937f0a0ca1f49b986c649ca4dbc6132a6d26ce01c94f893631f94a5049ab816a519a250c49109411006a94840093470dcca65499b88e2537224fc485093d261624294c292eb1bd4a6749698646524a4b0c48713090bfe13c82fe860709e4181430184f20c02316c6110c5912ae24384aa8963121c25843db88ea0f6a151c27705450a8613b82a089eb122427a43dd88ea0f721ebc47507ad10d62398434869b11dc1a6490988e250a2241c4710905126e242849a892f121424b455b8916156a256c487095912be24384ae8ab3122c2ac455f8916157a2e3c6130b8d144630b8510916b242445a49079212241a47cc90911f123c648488f091d32424474422f92ea08ba4a7c975129d22c64ba88b0926725d449948fd92ea258244fc975113d229e4ba88a6802723f400948e191fa2382463c8fd118d226e47e889a912323f4448488392d2220a49fc969127d22664b488989333266c4cc4931933624c24a6c9ab129923964d588e492ab26ac4aa49a1937226da4aec9b912b9252e4dc894a91eb26e447a497b938225ea443c9c1110d256e4e0895a92a327044a8492f938224ba479c9c111e523ae4e088ea932f265c4d04967932e259a4b2c9a312c924ee4d1893a924f268c49348fb934623ea46ec9a311b9225e4d18896927326cc49c48db9366236a45ec9b1117921de4d88876928726c44a14831939220c24c0c9c3106125fe4e3883092fb2714418497b937e20c2325c97d0c9525e64bd864a917b25e432548bb9302192a45cc97f0c9508be45d822e916b22f411748a9917208ba443c8b5045d075e45481d68027221c00948839106004a43fc87f002521ee43d801290ef21dc00948ad84ae1844316896d137222b40e78201136e1f74407896b138223cc1d68436aabb015caa1443388e610ca21bc473086d10e623984388b8b184c2e245938c2a164a2cac6150b29165e30a85968a2b185c28a45138c2e144a279c48909e513de24484f689e31224278455d89161572aadc6110c55189e30886268c531844314544384c6510a982c4792609339e16f8ce6aa1f09fca875221891a48825ffc48d17fd5476140951ca4cf11e493355138926544aa71c27d29c5539613e94e4a9b70984a6d54eb8dea53aaa5ec491297953263b194c8a9571244a55547f890a51faa51c473294505f613e817ca9631244a58549d890e5272a3ec05328f951662ff9458a85f0154a17429584fa0a52147c27d051d0a4613e82908a4b187c292430b85020c2a187c281061d0c36140830caab3124491045d58c361752aa1c48d09411416248850489ff124427f44fd892213f2a2bc28328ad147e30f851e8a3b187c28e45238c3e148a1f4c47b07d10fb623d83ec87df11ec1f74569892615a2222c479088910fe23c843e887b11e421e42af84fe0aba155c27f05550ac613f82b086230a04188439185060e421cac283072915c624985708ad7124c2b542a984fe0aa22cec61d0b390f9e23d83e687d711ec1f5439985060e621c9c28307250e5e141839686270a0418944bb891e12ea280c4910a01140e24885028adf124c2b745dd8c3617722ecc61b0bb1175e30d85d68bb7186c2ed46398c3218e2a8dc48f2a855436249950c8cd319a4a8d55578d125332a74c27d29d1527e141949ea90311eca40555580ae24aaaa2d545026d554e0d5955192de22964d588a4916f22dc117554f80861272aa6d4e10939255e4ba895691db26ac476554b80ea0932aa4c26b026d551e0ee8212a67b0aa415580150c9a0a52938d2712679551603a82acaa8701e435584baaa8352d4a95449d890a1272a21c61110ce18aa99dc1e5288549ce1b28367170915b6249856ca4e349c49398585267549c62be857924e154fe32680f0a7fb15f49fe53ff8b0a15f49ff553d90be1854a9b854f12b625744e089b912d6254c315821f0b2954ee42f85ef2a56095ca9cc977040222ce48488b2aa6f07543f0854f0b8954d6050953384d6072a982c7e9087d389e713930524c6)) (q (ReplayFast.packedGroup 6 0x1e415856bf8cae007c15856bd803e03a2b5dd5e504015a8e19d80eead2f1a0caae568b815a231444c80d4a0c71a54255505f8b9252aa82dc6872441415e45381aaa09f1cbc3835047838a10a2821c47b1afe10145f4503f88f211ec0ab8763073140ee467870ca06f39b42028df09fef150409b4fb588f25a8a7b9c47b1e3f35341fe8d2e8607413c1818f73006600fc78f84d9208d0c0e82b8315209e000cb4b8ff72d1611e423d833720be40dc82186ed20c63ed4b14903b073610bc81f830305d651b482d898d2d7319bcb58c72f0e11415e82780312d2e3fdc23c847b28c21944344839320ae40ea827d04f1f6a410c831c47908f60efc1d2906320765aae3ac8392a09f11ec23c96292076413c82bd063074e410a827c47b08f258a481d96971fee01543449461062a413cb5881eb20ae40dc19b8f7301aa02a405696aaa0af410c0f5905f062a210c23c883b085e5adc7b9821120ae207c4048e28ad6f02ac06a56b1ad1605dcb5b841f03865ac2b5bd05f08f25a5c7fb805502f6009434487850cbe0c4c81b86ed0f061fdca3083152aaa411cb5ac67924e55ac63e582f6ad5f18c4306504fa0be226c4ca889328da410cb4b8ff700aa1a24a30831508f611e4b14903b209e3dcc19b9037085e1bb417f96af2d62415c4048e2106be1c2ab58c47b08f258a481d82112d6205dab57c4790fee1c2c1af8e10a09f410cb4b8ff700aa1a24a30831508f611e4b14903b2d6640dc82796b52d5d413e23c86e50dd60c4c063904ead5f5a5c7fb80550d1211ec23c962920765a2c3c187870cbe0c4c01296af02f15ad63fb870d2aaa19e482356b3885e1bb4a7d56b1ad161e0cb57c41f073640fab56c89711855aae82786ff06255a5eb4b903b07523ed41ce903f0756418cb54c47b038a1f3c21256a78d021e12b52c211238d5a8e05d830aad431ea4212569f8d2a0194258569d8d2a53f2934c59924d15a6e0a68178ad331a1c026569788f211ec1c996290eb23ed41e09062ad2b11e423d839307225a4e3288019052910862108422809b0134aa156918eae544a210c83b08f6212421087d6ad175a2c81d847b2d263fdc1ce83ab207e5a448315693ad1640ec23d969320c60eb41d08fb5207e10860e28420ad275a2c81d847b2aae3ed41cf903f2d231f3c211568f80965a363448294ad1711e423d8393072258a4328875900323ed414a906307823fdab44c47b00e20aa2a61c54129855a1e22e899aad0b11cc3ee897aad0723ac47f55a3892e568c96f45658aca16723b0c86f0dba1cea3aec7610eb95a0694493b707824bb2b3fc87304de152431c567daa5a1f02b3dc0ff2b8959e641a88450e7559de3c881850b2d59d62f187db10b2095cadb84692c4959ce13080f92c5a18bab38c0630072021c4458498acdf1e440c2885f04ba06ac45188a5114e25444b789ad0b2e18bc3df84a30a4e1abc272566d83d21fcc2ec562790b2589ab35c101020600ba04ac095011600bab34c1cf0fba10dab33c8590bc618b2b32c79503120f6ab31c1850f22165247bc8ed11ed598698082cb240523d647a8980aa3f547c409565f85ae0b2498f565d8c5e595c4788976acb7005407754a581760a04a52565989ba0be2611c4051845595e20281830f260f6a09cc1391d3959560cd859c97a3178c5e8565384ba06bab28c7910f75308e0c1964e82ab0764109415182aa05441264bc9984617c45e4564f90be569e12e95a6ac9b005400f80eeac97096c22e885b0812120ab24c47903ba0932b23c5fd0c7159160ee8442ac8720cc39f5641970e14ac724563f8a5239f2760d63f1dd22efc2958ec0ac7f58fc297852d1d7958fe5dd8529174158760c4961c954358a455055afab5e36e471f83511ab958f618780bf017604d2ad7c5272b0a149caba95af2c7358e45ca563b83ba499ab1cce9f0a5e3a8ab1bc3f316d158d63ac8784a99f18041349500915706243ca822f11de0f620d3c611030a533c3174111839e11cc12988ab03fa044408c88a9114a069a455c8af115622944438113034d58ce03182a2ac63080411281a6ac5f1f6c731562d8a2224c64988970a9470dfca51562b8bda0974b13562982960e42b13d55b2c4b547c407562381f203dc6e05621aa3e18b2b0fc4930922175ab0ec79507b1586e3bb816b259124d645a8934ac3350fc335561783c60932b0ac8a51151584e0e28176ac2322cc407560f809e039a456c5f11159583611e85daac1723cc49784370a22073427385daac1321f44bc55bf8a26144434a95bf09ed581e24d960581a2580e44d8914ac0321f448655ff80fa0a6435782f6abfb210c40f55fb8fe20c1c22155f9809201bc01755f7838a16c2afac06f014d57ce11e8136aba7095c0b295d32a5557c60ef85fd043157be0808134abdb07a422055eb8c9e197c3c255e9860a577aaf3c16503fd57964588904aaeb21b4aba55e380fa1392af0c95112d618baaefc389005d57760ec81db0f1156d60e795b4abb707640ed802eab6b115cada55d9872e562aaebc1dd2a05575631795d3aaa206c2ae8c835107a207aae7c0d50e1a573644d8994ab9721acae4c6df0e75571e1709556ab8b1c64288475d8eba2142ae1c05528c1570643e88c0ab7f221445c55bd807e0352addc7e70bf6207aadcc055039556de2f888590c5956d63ee8438ab67) (q (ReplayFast.packedGroup 6 0x6947e74ffba19a3df40328f3a855311ec154801529713d568138f2b1eaa3fec14b553f885e34c27fdd02700aa3c4cb7c839f1e4d3d568138f2b048a20ec11b847b10921f5c7b08ffb1eaa56e481396ef29720acca7e8989122612742c28f132a7e5182adcd02700863c4cae1953f8ca25bf41d08f26a97311eca9f82aaa29322444c590272e0e00c401c80432dde3c4ca178f2b052e3fec16b94fc9eab56e4a2a4381a1ca433434a90aa85ff5a2481391291eaa00e417f97072d8645248138f5500ca00e441d847b10920e04326868905560acc16e80870fae0674a5c4381ad8645248138f5500ca00e4142838105665b2c04381a52b863f921c0c47b0552005407842ffa34a5a248949701210a5b0c8a490271eaa019401c847b2e160bfc15982a905560e0400f86570d1e42cc1c291630a02141cb7a84aeae175a2489490271eaa5c2601c970791225c1648a849a85ff409c7aa803909360c54b619149204e3d540328039010a440cb8090850dda242c487946d119e5c141b082ff085e5be48595705ae024214b81c6ed0e115c06b619149204e3d540328039049208dcb749163234a1bac24d8915121e224446796bf062a0cdc3848f9d025e268c79d56bf88f211ec18696bf06155a26b4491290cf24692b44c66f0ce644ba813c2df2d110c867a38321204e19d4339900aa04f44a433f902686433d1c1908302adff32f41ae8cc0ad8b213441d96c4adfb11e423d814b07315bee0c296512d9f51d40d556c786ea0d846d056c589be1d02b50c01502f152e623d9455084a4382808c065010d3fee7b087b31e553cee08c80849def0674b50474f823221dc44980cc88df00540108178884311ec210432186425be43a7846f204e0eac859446fadf21d9cb61847b1dee40448158fff0e920e841d68f3b20063ebc78c846f0566108277bd6f92d8611ec1d58045214a42dcb7d82a9056652e4b78474fa0160eac84f446f80723bdc34a827b090a11bc3a790172dd23fec37688bd1216535a79dc767109a20ec424968905c61cec80187d70e5e1ecc6ee8e6d01460d745df438188f211ec15482ab00425b3a190c38106423cea85ec065034a021a83ec043093a42f44864321ad8611e423d907d2dd65be47ff90b7008a5b1c32b96fb05520acca5c92df062a0c84b6254b9856652e2b7dd6c70cae011423c801f00e20c4c793906705a652e419092dead8f011423c847b05560ac4159801f29724b7c18a83212d8d5be623c847b07260e4432c96f780420ac2b75c47908f644d4b55909ea0fb11e423d90a52d56454a79dc47908f646acb5590b287030e0489490271e7641f47aa56e381760c4a83ed027008a4694165832920f93cee02291a52d120acc1948de59bca4b7a3a5c0ab01a10e063a596eb07023cd4b4482e3073a431a1c0c3811eb65a24171839d21c90e061c080452dc60acc79d96f590f25bce485849aadc70114b7783292dc55bc619492de9e775b0c23d82a905565a2402e801f0cae3cec7a085010a0e25821c0c045090a5bbc13d86eb07020e0c45c56efad8611ec3478695056201c479d4de5918a0e0e489849a870311e423d838307023792b75c74b2d86213441d8f19202240acb44869505661cec39786bf130e233cb7590170dd638f46db83510e115baeb748ffb0dda0c74384474bad8611e423d874b05660b4c15482ab20164044815805d003e195c347803906263fec1c290170a02141c4b08879121626121c2c6ed090a09ec23c847b016a126c48588bd10ee0e1c1c28de48e975b0c3a59011074643d283ed2df2dda23123a5c46f2dd6402c77b902b0e9e1d2c80b474f80721a54032848704f61bac24d890b122a243443c88bd112241f23a5c0391dee1a54032848704f611bcb748ffb0dda5bb44c488b90d7e1b043a8874f0e962174394897f12ae126c485891510f222442589663010d5bb64898984add75bac1d190eeadd7261401b869500ca24544868891118e21f404292df06da1afaa5cc69529715ba623c96e78dfe031c18956e3a5be52e646090bd90fa42ae39786bea0fb21f44b084b10ea21d3c3a580870d7e1b04389966310ba406e4ab897e9e8f0c0cb61847908f63d1c326866d0c9e194434586830d0e0aac15882b300ba007c010807106260e64a5c901b22a646ac85e903123624244243869504f600dc376832125be22fc43c88bd09621d442c69509231d406e23c847b07320c4c80d90a51ffe42cc83390b7090e1a5413a80370dda0c8496f88bf10f222f425887472155406eb73901b0756409a80dc4870e9209ec23c83130d2a406c43c88bd2dc6258484585070dd6140483e501b93061afc1d5902b09a21cb480d56e38d2a121cb7156e787564042b72c8c3119e1c22b71c879117a258437a86ed0a0e14048b454b99ec23c641d58f269edb1bb445e4f4789ae3db426c8f5509a23d1c426883b2a86014ca5c8f0d0e825b8639a96df823a2e4ab6ec6f509e95b6e1ba96d986c23672b6bc2dd29995b5600c95429edb01f4181847908f62ffcaa180150032015c02984d709a20ac4a5c865907323db4426883b0e820464b69cb5117265b461af8b78ad9f19641cc56cd91022472b65d02705ba4382b64c61701fe08ba57ccaf907fe2beab63c30b20cd5b161869066a1571634a8490aa9edb3d9c7bc83a91ed95b0e23d96c18d56) (ReplayFast.packedGroup 6 0x187474848f58fc223d4a514bef909620e439d861d18722fbc1af8c08aeb7098c43387db0bc61174b4395ad101d5d6630e861b0e8a1d1c7cb9757829a15c2ba4c61d0c365d22baac14b29e55d4e3eb9510aea30674a88574f8b0a15ec7d68f972e9b1d5ca86574b84261812ba4c14d0ad55d1e24994c8ae8b243443e891511221a5403286bf06da0212ba1cf8f2a363dd2ba0c7f303d2110aad1c6eb0cf2568ab9fc27f04fa0bc2b9ec53b0a452f4630885ed0eda18ac5e6d52d0f752f2e5e58bd117995cee20c83ecae73580435f573785b242aab9ac06b05415cce1ef82b0a1b302b486c57318ab600342585491a9225c62b96c54d0bbe5cb2b97c7e70ba95cb62ea972b8b6a3a0ab94c4d10e795c9e37f8502ae4b19bc86895c1ab824b7ab91c1192e4302b4068571f8c06077c306571d83be1772b8dc6eb2e331cb43845717815a1bac27a57158d2a019425757138dda0c8ca7d571187be0abab87c6972c655c3634a86c0a9971baca6556558f4a595247dc8fb1185232e18281e508790de6150837911ba232ab85c04f02f65c1e01280eeae030ad496f56fd8b92544ab7cc4832d973ebc3dd5695804a03aab44c1450ea21572818cfa91ece40c484d83a91f8946ae375870ca31f02a418950319f523d9c818503f9ece0e8c84f503187460eec7de4fff8dda1c327f8c7cf0f093ebe48389ae9f533d9c7ff8fa91f5e0e948034fa99ece3ea480390031ffe0e9cb5490309fb70afc78c4fa99ffe0e6c8034f679ece3ea423c847b2c520e4c3ac90311f5e0efc8034fa99f5240fc154827708f211ecb5996ab1fb60e441c99695004a1d1432f83132df25b2c7f8918f212212142bd86ed221a0ec487582e905d63d84b4491aaadf35accb7c83b907663f12b7cc47908f60e441c9865f004a0c4cb4a8fdb2d565acc1548843109a20ecb7c8fc11f720bac40d8fc51fca1cec40283450e5e377ab7cc47908f60e441c9865f004a0c4c3a296951fb63ea4b7c83bf21dd5be62c28485055209dc1df90c320de0ba417586ed1e5e440cb44c9b30d2e53e27edd6ab23625acc8978feb1f4616147ed83b921c951a619b8fb49fb71214154847908f60e4cb4a865f05660ba417596891eb64694845806313661a5c1a2890b28c60a827d4cfa90cfa19dc8974fa9ad9619e4b5591b09ecf3d9c33f867b225d3d9eb5994691fb63ea4a3496b31fb60f047b34fdb9fb60f041dd96ab22195bd600f80eaaddf006401280e8ab4712744c887089fb711e423d8393207e3f6cb558ff10af2197cb448fb9008a0aa415a83172b453ea6b558fa8add70ad415456ab88f211ecb5556cb86fa5baab61c2fb06755ace23c847b2c515a2623c96e2ab73021499e82a0a9d715ec24e546986fa11e423d96292dd60f047e45439868a41ca99ec3610d7d452619992dea1eb1bb44e150d98b6a13da86ac69500ca1afc042852d095d434634a872d0d7d433634a9078a14b22d44ac9662a0f31cd435f49498a1251a44a4946a9e1b3c3401c80331f093c3679a803f1e19410e1a983691b4d409e34a86be9eab19bc34a872d0d7e56943844f47929213d2468d6b311a22264b5b430386c20dd45f442a986063d1c15482ff08f654141708f55200e11f48138d9d06c21b7c71e502796f208dc23d950504920b9c26e81369eab0ebc1ce96f92135163632f8312870f1f2ca2a4385911612721c0c0ab015a41ccb749116864300e424e888b01090bfe23d950505ca431c23d950505ca0b9c79582e12006011415986a30562017433f832125be0bfc4624321862a0c5cb5f906a85ff223c042812109ba4352154cf4706065b0c23d8321204e5a2417f82a9062a3d541c282b305ba431c79590cd2df2121434a8065212e09ec1c08879096216341c386e50cae197c45e82b10ea2008483c4387ad864334795806510f212c42c6827b218e00e4242847b214a433443c84af0a0e51b413d84790626410c280906b117a434405a94eb070e21da852c0a9003e0094158865910ee051483cd50921b10e064c18380a08711e418990cd20d612bc37a85070a0243427fdc91f11713f3e16c808688231bd420894ea9eab09fc23d8f5526793dce16d8039122a2434448887d010e1014a7e4f55a04e0bfcb7c8f551e4e11e4426883b08f61cec7ad872f28713d56b7c96c31eaa3dcc8524f8b88f211ec5b9837f16cd3dce1cd90f49eab3d5401c968905fe0acc24d8695007211ec48a890d112221f480894fd033a1ea4a2a4f55adf23d5484f4f3b80663cea7aac39b21dd0e1613f847b26790aa617f9689204e5b0cb5f82a905660b741c290c722223cd40328f551312223c7b9803100aa021c0d28fc89ee741cc863884d1076212414b91350fae1ecc897873b0e5e0c746bb4f55ad86444434a82b32d121afc397912e870b0aa416e82b32d7e5b0c23c847b22923d5401c8fcf1ee643348358ffb0d2a0194042810d01d6007c01280bd0562434432c8399212e0e148724f73ad86452415482dd1eaa3f3c01c82b32d7e11ec82190791ee6021c044805d02320ac47c591538c9a538a7b9c83b10920a5c3eb91530f663dcc18c90f4a08720ec42480652022021482182970fad410e0ce847b20863dcca5cc405082a349a821c36906a6410c6d44fcf80725b0c15482dd056601540288ffb1f9e04647b390bd1f153f3e042808900ca)))) (q (q (ReplayFast.packedGroup 6 0x13ac8a6825d09163c1c307861b02b603d40338065095206a445e88a30dca221c566c5bf2ec903d60ad81150c3e18747548185157a127448584a509d6097408f8619033a16c43e7974d230e122c783860f10ee074c07a81a91146221c05880af2ec2459a07ac61f0c3a3aa408a825d21c6125408f8f0700fa5e3c27283210a4e03d40d388671c85267e035869b095d13ae08f86190c3a04540ce85b10f9e438c12388470c3e546c26684c520ba0fb47ac91790586069403183211fd214aca27978b1bfd129608f86190c3a04540ce85b10f9e438cba691870916091c423861b0c3e3b347628ead159a155c2aa815f229a546c1f683f71c01057e30d861f094e129443b88bd015213ac372850522cd047e08f912d186646640af91af1096210441c86190c3e13448bc91a910321ce44018ed71d6214a476c487f8ad6543401081678cb253420afc48d235e045430e861b133e3fa40b3857d02be461ca64950d0ad642d4328947d0032134425f84d9235209ec2508fa122f245347ac9167090e0194056850910fe249cb8b499fa35e5d248c3857518664662496c61d0c36187c5cd854f1739047e8d7892d235e19f408f803f0086011401c8fa11fd240a47ac9749230e1d1c60490e305d25dd4a7287a92352441418a8337100a42243bc86ed2076267abbac0391eb201148148115033a0ba42155761aefa4222b3ec0ad22cd573ea9687be9d8302c403384f50c92004a08fc115033a3b0408f4ed1829601540bc411fa35e3b443a3867d093a24444cb8779023e1fdcbc091989da346bc30e861b1da2461a454c95511513b4624994c9216a5d241d68fe89d831ea4a884c09822a067441c884707e25d4a0fcd5532ab5047e4039104822b30248b391a90dd60454896811f233207e48c385b50ae63b0476891af0e8e1574007800509ee248c24f4ed183f2461c08f967c9d831bac4a38881124e244427b8003093d07e608f919923520454896861d0c36124ca6490b52e923fa40218581027a127c48a88a102da07e48824bef80e65342496c5850af25dd47f4411fa35204548968bef108220e430c861b0c0618140f5811f1f4208447f4881b00865d8cba6849f1d06461c48a8557114205b208fc61b0c32181430191a9022a44b433c8c0922ce1bac056803f2b9e0cd48824115908220e430c861b022a24b408f4c33908220e430c861b125b206c301411f823e461c08a91af235230248b388411072186c8cc88190aea16d44018ed0823f186c30e856b2a1a1944b6a4115aec21a1c3b38c0922ce12246198bef1e0e212c41c86190c1e187c0268f592aaa3fa4a8b813f006a0fc43e784d1097e45e439c914d0b22163c28480652f2224b449288911232020c257810d023e04543228ec100261ef405989a911515e4626891791812459c25f914d0a1246a4b8b905b1f415e3e15982cf2aae40a2b3ed1991812459c2da978d0aee15ccb3e8fe8af1b186c741578b87a242d2bc4c11b0a122e720fbc0cb0472090430d815b03ee08542da857719555e1e06586190472090430d974aaf0b2104b964c09981232cc8c350f5864643d2659c61d0c36187c27f84fd004a197c2b84c098c36187c60494bd1f41302611c82410196302410c8cb2aeff0d7c6ea4dc99ca63b641af8dc8996746a460491992efe2fbc30d9105101207ec657854f19655dfebaf8c0998123fa4bbf97812efa032c420883910365e0e19f8c38aeff5df484480ab23521bb406586190c3640a433d8333007a0d04bbf97830c0a573e3fb91a903d6573abc1d1a906665dfcbc0c6190c36180abbfd1052352032c4208839047209048cc881f043220240fd8c64aefb186c30f80c70dfe1412bbcc759072d30268d4977918125dbc896577b82362c62604c03b027e122c2bd8c0929dd5de60fa9104aeef16442c7850f0a1a531a61ecc3d187530a630d861f1852153c6125775ae92461a61ec52918795dce3fb8602aa9b04fcaa6816c986730cc5f788411072186430d86031836305c2a791872a1a1d5c40d5771a0b6206abb7c61b0c3e13fc27e80170c9e550a07ec0fb01fa21da622c9a90f7d30ce30c861b23325d7c6199199220a20248d44c418d12538a619cc4118663112bb6c61d0c365d1abb5c3ef08495da60a5817897972f2cbb48c3b0be23102bb4c5e50bd63112619c5e118655d9e1d79104aebf210441c881ea9c308e41208216a907186c30f94bd09fa1c3c27f8fa10dca195c844801f23525344191914d090e19e4a4194ee9873015414b4c378c32187430f8c27186e14a461c4bef97de438c30e910508fa38da604d4e102d92fbe604884b10722fbc2a387409ceb212c41c874097df186430e8e8f17de0fc40e28e74acfb55548964e758c361874746975f04c239d48bc8fe909a216bc8968e811d261784314858510be59f2bb2c4fd22cd5d7e30e8b8e9ceb18745c7861d0c3e5d7c2958e74aebf186430e8e8e9813186430e861f18125d7c2a5917917163ad42968baeaebf187430d8e8d0c3218747478c090c3a187cbaf85291ce95d7e0868bef22f202847ac975f1fd200d426884c5225a453403280831112224443c8915096218ec24e97638b0a15ec8d79761ae9a461abafcc0910c61874baf97610bc23a02bb0c0cb02b618748cc8211193207444e3575f97de02841258239025d5d7644b888c9813) (ReplayFast.packedGroup 6 0xb1cb8782a12ce21b0419086bf0f261c540c187b1021e045ca6340fb9dfe15cc30787ff0e2e16dc3ef803f0ce615cc24e8911132e245444d890b128621e432385e30ef21eac3d8897b12fe25ac49980fb0a2a08bc2c8869881f7088407d83c30c5d08be499822f0c4a1442213c331030e45c477f8623002200fc07a86730ae6127448889971216250c43c86490c8e18fc242860f084e1f7c2db84cd227a17e438b86990aae163c2c880fd0ffe178c3bc87b112fe137c117862522b11ffe30c8e848d33191c31f9730878700fc2f283c28bf3133489e81c300fa3bfc30c860f0c3e12ac257859100ce137c8ac8e79182a1894b0a81a8884f00fc3398573093a245444d890b1286186c30f855d001e04ec73b81c30092186430d84df22b205cc74b81eb078714ac067418786621bac8da86470662188c0088573007e03d4339849d1216250c2da855d0ab204ec006890d10fa24444cb8915113618fc0c383c3084e1de44038f330ce60b4c36044278ce6127448a88910f66109c0ce81c51e5a0b4c04344278f66186430d8e972cde306a1e1c0ad0092070c0b981eb064e03520c3c6470662188c0088573007e03d4339849d1216250c2da855d0276032c11c8241030e01240e1821902e5061e1988623002215cc323803f01ea19cc24e890b128616d42ac855d030e245c05684f30d32243443e891112ce265c48a889b0c7e20e430c88470c36109c3bc86bb0d82201c3ff85f912521f5c1f88c2d1d9a0f0c12e905711cd24a630c861b1dca30fc2f88529081a569c442c081019d17e62d78ece884f1bac07a87b3084e0714874442781ea1ec43d987ab0f52191c2da855d02761a642fc90011dea401478e8ed705660b1c21383df1ff117e6a7981eb0ede17e2008d74901ea446c89c91230ce21d1c2ba8f591d8216d424490d91252221444088b9002215727acc61d0c3e1a5c34a8f07a096546c88a4ed78dde183c379897f12ae25cc2da80ad0c32186c30f85590aba00340c381430b2e128c27285271d9618bcbbb8eba9d9707cc08b811f019d3b0637591329d6316ec2dc94c69c87187430f90652a36455a6ffc61d0c365d5a6e4d7492305188e19886229957186430f83210d7e2c6e08687270a95188e311803f006600f48938f53204a2aa6345804c8c474584ba49183015a12248d180f5109620e430e861b233a188c8bb87390e5a3a64748854f1d0d188eba491830ce2187430d84d109be449c7a98579130a3a047418aa90c46242a468c61d0c3e1a5c34a84a7a0b2546c8a3433181ea2344aaa8b1b0662129c89346238aae21dc311914700ca2b3626f8f528c47187430f951b20b213240318f52894f00fc07a86732e9a460c05684890c3a186c30f8acd1d023a0c7398aa9093a15542ab84e9121621dc45e805d094e188a566c03f01ea5d348c180ad109620e430e919d159a153c397873b1d212b36375867309ee1bc648b96f286632c6c056974d108232ac339803f1b922b3424d891511361bc406a83151872408419890fc8de3186430d85e90de12b360658acc9b9315ccb964cabae9a032c42086190472090430d91230b6a5cb474b85ef0432326a654c03f01aa302644d970496375d34065915d22c2446c2b98acd8c3208e4120861b1d063a142f28219192d2346ba680cb049608e4120861b1fc63f5c10a8fdf0b6a234465585731f9a5a6478b84d11fb204c408d8b1a91a33f5c7f1974d1fbe16d4420972d0c32186c378c5ef1d2d1a662da96888c471a3ca6891468b8f1d64287c14b072d13ae1ef944e89535adcb01849e894b186c30f94bc8343186c30f8e7682bf26a44be411faeba021208ad05b0c3208e4120861b2aaa5d2a07ac0f5225a047c08a95551fd1045607a912d023e04540ce86190c3a5a642d88f590f9e069487140f5a20a03d4814811f0c32187408a819d0b621f3c1d790e281eb047cba6918701ea04540ce857323325d8c7f48c3900aa0c540bc8177029607ac10890b51f4244148d4803f0cf2126c46889152112226cbbe967d01a903d608a819d1096210441c815f01ea00fc0218fa11fd205dc10891a9220a207c39d9199101237220afc679235103d608f974d230e04540ce86190c3a16c43e790e301ea04ec09f8fe902f20154bb3902881eb5e3424e890b094a13ac8a6811f2e9a461c30c861b01ea057c2db85bf2332459cbb9948282bf0454252825d023e186430e819d0b621f3c871974d230e3c1c307815f0b6a142428791790c52137c4b58f590342221a0afc11504ba250c43c811f2e9a461c2458f070c1e459cbbe908904f203f40af855b0c821d143a884b1216a12a43a6806928f112a630e85df0bc617947658ca92bae0e5c0a594e082bf122c2aa815e81eb127448584a509d6453408a811f0c3218740ce85b10f9e438c48788cf122e21e448a974d230e122c30d861f1d522af40c2858f01ea3fa40d28f5909be45e42548877095e02a431f86990b8e13fc8b345c783a6045412e811f2e9a461c2458f070c1e16f476088b5106246a443188590e0912a608f974d230e187c30e8ea90b1e155408a8185157a09742458f070c1e019c25488bd0dca2b3445a822f12c6171c37591a88b8f1f7c783860f22ce171cbbe862321121bc44bf4acd8c36187c56640f5823e5d348c3861f0c3a3aa42aa8115030a2af424e890b094a)) (q (ReplayFast.packedGroup 6 0x1d1c2dc45f9890a15fc87a899129dd16ee37687a90cde49cc2dc87f70e8a539a2dcc6ed04f219bc242849b1216243c45e88cf0d621c222c9d0fb0b2644022dbc7751db1164e40185750e5a3b622a9c6ed1ea908be00380f5045e19ccbb79132845f03d40038fef002240bc659918b2efa423c27480cb0c36187c27e86e50c9e5dbc899803f045e242c24e85792f0646d2117c279045e0c54ae14379868a0de2274c61d0c3e1a5c34a8186884f00940b9422f891651b445e94fb0ea21d1c21690b90b8e46d20d0c6ed28da22f4b8987510e8e10b485185c72271004607a8009118221f41668675000e00440a090ab1fdd004607a80112e92002446188cf118a244c193803d0cea186c30f976f09fa1b94b58919d231644cc2b9849c80cf44cc83b86ed2d61004642588390e7603d400488c3119e231444c8327007a19d430c861b0c3e13fc302860309fa02a40f587f70dca0334086811d0a96413c8bd400781ea186430d8011000e00f41938009118a2264033916d0c0a02b40f580d480cf03d433a803d064e0024460887d059a1cbc03380fb0d7d019e37580ad045d002601e8675064e0b3496f400780ce0684019803f000e40bc8998aa91ebd001eba4803f006603d442588390e760024003842709b23c72213c0310a290026810912315523d32003c66f007e002400180070c3a446c7ac86eb0e5e0cbcb58898d122e22f427b85550aa63b1a1e1c68b17fd07ee30e861b03f506860088067084e13a43b3902f0b2645b405697492316212c41c873b019603d4125823903420f0c26f917b026a5b821e1c0cb0496187411c861b1ebe04bc16c8119165e2cc42a78b2c8343186430d82b30b6e3d7c08c81a1010a223444b83c3019916de41c884705d2070cba945938656442a2c8c509133d155e70e83611b1513a642588390e76019c213974901ea45b48c5902f236a02b402a95571872442c18a84e90e6a45ec28a91330aae137c7af45578ce60464b0344e98196092c30e82390c36549c23e90e905d23d7c0978556884f019c00880f5109620e439d84e90b221bac056866f0c32186c19796b1132622642134591ae92032c125861d0472186c8ae901922e21cbcaab90f92a4e11f486982e9025e3d142abc11903f513a607a866f0022019cba4832f09d2457480c80550e5e145488d8579093a243c467870b100a43e228ac68b2a8513d6065824b0c3a08e430d9159026a04740fd44e981ea19bc37584e911362654b5844e9815a186430d842781aa0f0e0f5860486631bac05682218c32186c48a890f11360882117c6190c36231446188990443233c06a870d03d61fdc30342158d2e018c16382a083f72ea45db854f176107ce33a94968343187430f806500c6061e8a8951b20c1050e3c9897a821f1a5c34a80699ff2546c80a4067af0e004607a833100223f8c7eb80671fea3f8c7e680cb0472090410a80691fea3f8c7e6857f2f1901a60a0857f0ce200fc24e8911132e242c43c84891de61874307861b0b6a16e47ef849329923efc13d8749021e1eac3d888bd0dde13a44bf89570286164c2ca8069095d050e30c861d0c3e3ad42f28ca48283187430f86970d2a3edca8d8fd2821f1d243bc88071f8d019e07a80671fbe16d42688fd90196092c11c861b0c3e12fc26c8fd31e2e04c4bc44067891a02b4244861d0c3653247df950d0ad609ec32c86510276008402694d109a23c5c7e98fd900661424032887b12325c52008c3310196092c30c82390c36187c31180112e92019c26884bf09b204c4087917322863d34284811b17322e7c2f08b9c821f0cc4311801100ce1344087857522fe032c1258239097e13648ab81311eca045e284811b1259043e19886232f0a019a067c1c52a21019eba4915d22e215d44208839103245b44018e8a8023188c19880f5108220e4ba48011090a19cc01f8067019e45748b885730e8e127448580fb117a20648b68803157103ee30e861f0d2e1a54828951b2279033e01f80f50ce61214ba4861d0c1e187c05680fb1e02464c067857f1366043c4858915121a21e4a3189171122226c43e84f709ea045c2dc82d90282450ca8d90550d2e018cb8782a12ce21b0435f87930e2a060c3d88eb082831a54032850d028212c207dc03f0ae64364491849c819f03d4339974923263d342bf84cd093a450c4858917028613d2033c6230662004401f80f50ce65d2430c860f0c36187c32380fb1e0245748c980ad0afe12744858911132e033c7a681c3099a450c0c3806700d2137c8b985091cee39e460a85bb0bc61894443944b114606ba0c3d749099a450c43c915d12c2050e28484df22e5033eba48119019d050636080870f561ec480d9662819f15fc01f8673093a245444d80cf03f643f2087c03f0ce6127448a889b00be043c19080d105a60b6c16383152042436ca17905481f7191c31f86230662004401f80f50ce61874307861f0ae6127448589151286226c0c38eff22e2109c7a280fb2d1215642ae800f001a05040a181a10e2e0884828951b045e045c0f9810f0642034416982db062a4064a1790d283e724d42884117807e07cc08b80ce845f149c27242219216518c01f82c72e1e0a847658f7301fe22aa07dceff007e19cc2b9849d121a21f4485946310f218fc30e860f0c3e1f7c2db80fb2e2a44f4a8d905100c6) (q (ReplayFast.packedGroup 6 0xb4c79046ef877a4112087c61d0c3e043a34cd0df075e4402325c0bb061d1926ba480cf21b60ebc87e40cf8f9e033a323c647073a0ebc84e4647a18a0e8c84c462591222482311c5732e5516d6aaa816689030b3407a416782ce3fba23fc3df07250a5e33a82cd20f1059e0038f6b0c36187c24080111f6609d42da81671fea0a5c07a81410cea122445c891308fe3f642688fcd0bf3011424d447f8b6a05047fa82970912192c467872d0e0a200c6198fe282cf03d40088fb30cea11fc34381671f99171e30d861f017a14122dac6eb0dda154e7eb977d1f7511fe0088fb3000e3dac07a847f24423f32240d4bd1fad11fe33a8167808a126c48a88c7059a5bc2008c28701ea059c0088fef0d120144425884110720904a3083371f8e1cec221872f1c7a111c71240119866004214bc61d0c361d1c3a48fdf2e8e3efa143c01102ce068610886190c3618120b3c011000e3dac61981a11f1e059c7d397491f2e3bc407a884b049620e430e82390c1e186c30f955718720ba47c1873b025e0cfc397952703f65df423f848106ba3e4c6df8dcd1ba616fc2de97768343059c7d397491f2e03d4425824b1072187411c861b03423eb4aab82e90e7604bc397952703f60d746e68dc50a9e374a0d0c61f0c3a546c7ba866f2e923e5c245975903420a1c4ce82970ef21ea40674297900a3e0a143c69704ee19bc45e80670dd63ddcbbe8f92834315e425f8f8882cf3dfc7d380f5109620e439d872f2e923e5c30e861b2a4e11f47c1406784f219bc7b64011908220e440f8067000e03d4425884110721864120861b00220a5c2a98287066e1cec221816703421a242e396d70b6a4674830910b211e42e41a2842f1b26178c6ca45b58482210422185b52162440484190590b731cbc21783451b2d16d630c861b1012411483883450e5e374c2f18dd6852f0a5c2a9cf9b1f4e20247c14297848e211c2da83ed01ea20e41438315066e17e43eb9557289e16e415984df099a0a5c874910b073642e214bc2971012420c8bb8553228d0a5e83890fb0aa643da143c055052e0a1a2fcc1670f0606822dcc5b505ee059caab81a08b6b0a1c3c186890f0e19643ac85af00aa213c123884702f20084a24428782ce06868da91a31012443a0b3c1671006201c8854167a33a2014880401180ce001c07a884b108220e4120873b002206840b38f9b233a0cdc3979101088639bc2238e308343186c773977f1cc9059e0d0872f1f4e1294ba48166845f1024110c1ab019b557c2414011909620e439d805501ea211c14b80110fae033439791b521d21ecc6bd836b1ce1033606681a18c32186ca7840cda33a468c86f872f0f663bb2008c055052e50bcae1828f0cda193c328868b05660ba46ff8011233a468c82c91271ea6460c39780630af235e46ef83530641004630c861b0c3e13f4066801102cf45b42da918a819b35bc77383551ba9019e7f18fef01ea212c42088390c32186c40f873b00231cbca784007800e03d4117801100ce5df47dd866f2ede3f3401f822080cf03d41178011000e5df47dd8fe300ce5dbc7e640678dda0c8c337803f24e620247e34011845e0044003806701ea5df47fe80cd204a059cbb7900e82cf1bb419180ab0cde121401f85f9206a5d24810857329de0a1c4858915121e10b44a1889b119e171c06a870d200217acb4440cdaefa3ff4bb78623201d019e07a822f000e5dbc03397492efa03340b381a10c4641fa0d0d77d0e8e1894311909482cf5d24420824122461d1c3a891392146110c2e340cdae9219bcbbe86190c36187c0b390771eb2448c13c80ab06461bb424581a12922224c4c6911d09be180c3028f390fee07ac0198707163603320b3c66f2efa00fc31185b90f5254440ce81c3038a126c792906d122a1ecc16d8891212a404404386890f0a41ec02e81668c4b032cbc14623807e19bc110c49b0dda0c8c055803f044116e633780cb0b725e0c84a45bbac0253f22dcd74920fe12142bc94ef1222265c3bc880520e1019ebb780f50cde5df42dc8067210641dc242974920fe15cca778911121a265c43e86230e8e16ea311d77d01ea42543239557056653f22ddc8030ef1019e19182792ede03d4337977d2e9216ec32386232246122c0d0898d00cd188e07a976f2e9216ec32386ed064619bc242803f0c4618943a28649232615cc3a88287218210b428746498d125d7c3c3464781ea213c12388470c36187c34786970d2a390c344975f0f0e197c3ac8505003e5344a24904c8c4b00fc24286ed064609e432588bd291e225c48596b70be653ba311c27900aa03d430d861f11a2468c344975f0f0e1d1432f864b0a0a225c01296b703d605ea2ddc6ed04f219bc2dd84850bf223448c185790e8e53e4a7745bb8dda0c8c13c866f22463d6431191268b735dbc07a866f2efa1ea4ba485bb0b7241dc8918f59224e44e413c83230dda188e24588030e8e523a2dcc66f2efa139c01f849b122a243c44d88cf0b72420c84a87b320da0714197861b0c3e270c37285050152009406a81eb29e516eebaf87828b7300fc19186230b761bb419180ab007e19bc30c860f0c36187c93985b9093620043fc878d12162454487946d1136233cb8983012d6e1d2cb8c870908e617ac2f880f70e523aecad495c48b7716ec8d14623864600fcba485f92306) (ReplayFast.packedGroup 6 0x19640e9c015055905860b0866f2265061e3448ff082c33ce401a815b2a2e432c08bd51105b606943d49506816302c4328950d0d0e30cc2c940b1809a01a430e861b17fe02c491081172daa15aa08bc1171e9a15f408a8f64822f056c8dc976f092a092c11c81611ee2406481084d10262045c80e416180ca177c243807f04ea19d416981692022541c444889110f2262cb8a84b10d7e1e4442e83c107760ed40b087bb10ee26b44a785870aa222f427690f88163061c2c984d1016215dc8108f4d22e60b4c01b806503a6021c0ce81a5165e436a0e9c88910f25c54284976f22b902c62c984d100fe186430d902523063d4c8bb867505a600dc03280b11112224443c898b2e2a12c435f854f0a523a5a058cf5300ca02c40e980868b27164c8d1857d2305164e2c185772325061e246861d0c365324ba681870b0615c681a84e9875243020c3d025021f468c1d590b081f7247c46240b1a1be3d4c01a90bc815f20e430c861d108e545c43d4069830e01a4057867309d201643369542815f1abc0c38069002203ec08780af01622c6c27440b1802241340ad888d1072186430e88470c36134489f8e75165a1ffca8b81a50b6230dc3eb974d1252153c61e8c28815f061c03483c309d2121407d888d1366243443e807f0c32187405785b10f520b64a7e40af890a03ec44689b3122a2284087904d0d5e061c0348011016200d40ad819d2a2e05b416e85711c860efc05745718d5e061c03480110d120a5402887f903ea02ba087c6af030e01a400880fb111a164c494848b021e390c34485710c82005402c94d109d219644d9890d10fa165c3c24641830e01a43578011021e390c34485710b2624a424580fb111a00d4aa184e913662454486889110fa165ca88819d052a1e141598659112d165e07d888d00fe1ea43e794fd05b61ffa2b8c593125215ec2b8410f8b2624a4357818700d200442be8593125203ec44682d9021d164e30e861b10fd043e247810f0d5e061c0348011016203ec44680351572183c24585930f521eaca88819d097e13a44d9890b122a250c45088910ab615740b681d11151164e07d888d00fe1b044c48913136615c625f84e880d3187430f8068830f03ec446807f030e13ae01b86752e6e0ca44c588c703e5061e30e861f030d13a630e861f1e0d05060a5817a816304fc09e814112521d8c05841d3833a2cba0aec3df084503ee26690f70d5e413407d80fd202a05741dd816682bb0e8c1d780b109d61ffa0a0c61d0c3604ec09f8571125103ee26680fa821f187430d87470e9224a4a6480b081f7043c80a904d1c8603ec32c86af0282043c80a83c11c8505060b383ab076e02c43ff83df28ad043e82680fb0c9a0b7cab440fb97de413407d901505be55ea07dc0fb016205743ff8bef176d03ee5f7904d00e2091c423837d01f60fac15840fb97de4134171957a80ff1abc34786970d2a01fc4468bef028200440b3810f03a602c407d83ab0ffe033c72141d38d1e1a5c34a807f111a2fbc0a0815d18361ffa0aecbef1385050634b869500fe2234347904d0282043c07e8b311c8505061d483b5016226743ff40fd85be5a3a07dc6af073a0e7c554407f8d2a1a5c35780fd1c8601fc008810f077a02be40090f680ff1a5434b80fd1c86164c7ac803915721a4c31d86410c32183c30d8585075a127448589151222250c4508891132e02c4bb6892900fe04fc2ad816d0aba07ac0e888a90d6a1de43fb85eb0c12234203fc6970d2a03f472183ad01625db449485931eb200e431d8585093a242c4a1864102ba15740d186950d2e164c7ac80fd1c860efc2c2815d015e2ae40cf860f0d26190401c863b093a242c4a183ad01625db4494855b0b2e256445a8955121a21f434886430c8a074c2e0887712fa01fc3d884e90e561b0a058c61d0c3e24b2057c0390c76127448586430c8a017c43b80af016203ecbbe907081fb1a5434b80fd019e05043e785931eb200e455c86930c76190431f86190c3a183cba687830b6224a43fb819d0af604fc24e890b122a243c4a188a11122233c2ad855d02da074445482b305a61acc087868905220c5438384e891530224043825300c2017c454859681fb1a5434b82470c3a211c30f86af0ffe2e7472180fd0022059c087839d1836546c1f68c25a89e40f207ec6950d2e1ffc03e815b2a2e069434a8697173a390c16d85931eb200e455c863b0c86191430c861b0c3e5d34a8889290f5215ec09f849d185e3094616890b122a243407e88a1112221f40b680870d8607442f2806110c650a22c9c6950d2e12fc2c987ff173a390c3438c1b076a2ffc0874c1b8d2a1abc008810f176f0ebc87b4b9d8d5e0edc1dc8aa88b27164c25f86950d2e2e7472187cf0d0e1e143ac90a7074a43da5cec69516630efc87b4b2f8c3218743e785b08b27134434a86971096210441c86af0022059c0879749019e13a461987391252390c40c83bd0b252cb616e94e8963716142bd8e432e9a24a255cc61d0c3e3bf4a8d8ef89553004408749c3a09a267617180712e2124d61088604925b429ca8d903c9253187430f90552a36450a491c2df2a1d239e17c82ae912f534402e8086911b187430f8f3f2a363c8243dc7d70b61200630e861f2a3641123ffc61d0c3e433ca8d90408ff3187430f97428e53518c44447178576))))) (q (q (q (ReplayFast.packedGroup 6 0x45c058815f01fa0b6479c415f856653a2058c0090162057c3578167019e0a420afc009015e057c166905b201d057e0cf82d302be5a641dd90f2833f08e4120815b0426092c80790091ee25a640fa8f1d09a204c4bbd901c81630b4416d900f2d323c72004c6af04ea002405882d1033e40247b883b1000d067e16d81170d5e0c8400840b18012045c357819f002202c4190c0fd07623cca0cfc00904ea1abc0cf80071ee20ebc7c1419f876a05761d89008816300e40348673015e0e1485e400989d21abc05880cf02ce04fc05787cf00120acc13a811702ba010c339849d122a2284159833101fa10ac0ce816d033e0b64799419f83ea0e947bd415f87763cca058c009022e02c480280fd05b23cb2058c2cd001309d433986af02be01140588f7f000e02bc24e8915118e0022058c15f008a09d433981170d5e1f3c0678167015e127448a88c70752067c0048f7b01623c420cfc15f008a19cc03486af019e059c057849d122a231c03f890d10fa1afc96f806506da0c820afc27500d219cc08b86af02be3dc400880fd015e010c788849d122a2434448887d09d9057e08b86af000e02bc0af9005033e03f4796419f80fe19cc357800700761274486887d0d821ea40ad807d2a2e54420afc06900fe19cc3578007007602bc24e890d10fa1b0435f885d122a2244485894310f213a409f87670c1e057c77a81611e3a0194b8a901109620c84389819f0346163cb2880f9134a26bc45a897b0b821d342ae415f80d201fc33986af000e00ec057849d121a21f436086bf122a224448584e9027e1d9c08b848701fa0b742768eef09de217430e860f0c3e341468387130b1e057cb2844ef92861d342ae87df146a22f2276c07f0d821ea4ba8901089d309d403486732e9a1d9c08b807f0d5e3e5c003803b015e12744858915121a21e444888c710fa13a427686c10d7e2174004902101fa3d3403290110962598cb288951134913b6ba684ed059a4082276c0fd05b23d32274c6af000e00ec0348673015e127448a8891022e13a416882db204203f47a644e9807642f47a683b501fa408213ac06904ea13a40218673015e1274486887d2e9a045c03f84ed1e9a03f426f9021052e45ca276c673093a243443e89151122242c43c807f00ca0b6486a8cab22e513a6357801102ce5d24324902084eb1abc13a84e909da059c067902f21d20ebc88544ed89d209d427682cd205d13b6034807f0ce6010c057849d121a21f436087a9122a231c08b902f25be0ed41d4974521d242e40588f5e89d309d40348673022e1abc00880af0086127448a889100a20e7434480fd052a0acc7af90bd21d10e7634484e884eb045c13a839d0d120144274c2dd05290e7613a86af019e059c0218673015e1274486887d0f9e0cc4339811700fe0f7c21182b321550cc6198900107764272198c3a9074a402213ac27505ae0a4608b82d9059a3cb407e900484eb19cc03f86af04ea0044057907c84eb01a413a867300fe0a448028497122a2434448887d0d824344207901d09be3c7401c9010852319cc022849d122a231cb7842758d5e02bc2b9816704ea1a6402782110282191a13ac04f200a4094108900902f60e6c0a59000822f1abc08b801102ce3fe413a86ef20c909d61238847019e41041f6839d1849045e03486af015e0cc48258673022e127448a889109da419413a87450a0a0a443d487850d123fe41da904102c23c8438b901085230cc48258673015e01a4282827509da41943578117093a243443e829120aa187430d969d09d23b242aa8ece89d3091c42387cf20820fb41fa85af17f509d6057833120961abc08b8673093a242c4a18275052241542ae89151142186430d850502da07ac27784e90c0e4162282c4ed20ca02bc034833120961abc08b8673093a243443e819d2a221ea43e7969d081a4102274c7f7015e0cc482586af022e19cc24e890b121e233c2749051208a418423291aa89df02bc30c85e51d0913b61df904489d301a4243807f2efa40e4033906086630a4482a8275015e01a4198969909a23c8482980352ede4144274866f20c113a6032848700fe187430d861f0a122af47548eab2e2a15544908919002613bc4bc4331852241540578069090e01fc30f90650ce21d1c26890532ede41442848abd09b23c8419897150dca3fea198c03500d2019414890550e8e19c413a80af090e01fc30d861f157a5c5475589211232004c4bc80a909de141482842918c3a186c24994c9207a5d341d6906484eb187430d813f027a4154ba3903c822f010c02280111ff102c6171815c815f02c40578117077643ccba6857b21f9058630c861d0f9e07242d84117815e02c408b83c12271045e05780b102b6187430d85852a42124ca6484e8815f02c43578161022e02bc8078585206902be0ad861d0c3602bc14885852a4209d483242918c3a186c825912304eb0b742b596932a1902be0ad82470c3a211c30d8275209602bc891427582b6091c30e88470c361614a909065015f124ca64950d015e0fac32c8922822f058405880692e9a448c81090550ce6010c13a80fd21b6056c7a69517022d09d6ba6858123061a24021861b0c3e0b740c382950522197c00b8051062a462c282974f22ba0cc424d4161816201a42bd857d201e412c89c868901fa058416e8187052a) (ReplayFast.packedGroup 6 0x47ac59793248e674d3c1ce924688ff193c23f873317ff1a245ff93008e6711fc14786af0c9e20fc41b881b0e664c04603868d06324b7461e839c8e670acc1f8866d0d160b74174828d0e6632ac612832b185248bc92991c506da0d54394473385d20b7434582b307e2193c399832b063230a41b6835518660e7491792530e524712619d32726b21ca48f647338d161cca23fc28f0d5e30cc23f8abd05e634ec6b7c4df262934ee39a8d5a9a0f02ec0754abd8ca2193c3268abd07be3416b7b839488ff30cc98086af17f61cd498a847f09be0bca23fd3010ca2193c18692dd08fe4b9c2178d3297f72fec69d4c3d907e014c61e4c379af21ddc6b34c338d1230dc6194cb3846208f40974cab8c9e20fc61e4c3f9abe114c6994c37907e20dc40d8c36987b192c221964503ca03ba61bcd5f08ba34fa619c2e90d160fc4399c66d18490a3e147872f0e652fee2238d4a851f0a3c5fd828f2602193c6618bff980e0c645dbc64b25b91ca601c8063042a1ca40424aa9808e03aa51ac26704250a3e14787350e6733fc6ad83631c790a3e147872f0e660cb46ad4733851e1cbc35c832f063a33fc16082d90e664cd48f1922d264a012c05d94868e672bfca7292308d731cbc6ad45178a2e52c2147c83f106e1a2440d86b9051e1ccc1b38c288e6730a41b5846719ed0a3e14786890d1619b49ec93cb27d64a840218585093a242c486946310fa2edc61b93390d2e2ffc1aa86be8d7320fc41b868910360a3c61e8c3f05821ae45548c3326860efc93a46b9907e20dc344881b187a30fc16c86af0d7252dc8f446b9907e20dc344881b187e0dcc1b886b90e660b641f88aff1866281451a8b3b1a9a15142d285af1a9235145f181852b4d30fe667845d198130f69ec8bb719961a2c9e5864d0d124fac14792a1008619b42c2849d12162edca31864f186e4ce45ff83610e4a14f45914c37851e4a8434493eb186628141d6936c97f70b0416c8bfb25b130ce328864f107e2bfc55e844307be054c1ca4bb785b22eda616d247245a2cbc8de4c2988ce11647374c2585664f2ca398b2f2405306eb9c849a973320fc41b868910362e62597c697165d2e665cc8d78980f301c196832b2455301e914832f26012ffe10a8597240601ac26493ce95ff193c3268afe88d733dc2358c4a851f01541474bfb8c9a55ec8ef4bd184ce04ba5dbd4b724052e761b78d4a973311746a54b3192f626943dd4b2f80721bbc58dc063121624544869463112221f4adc4aff855a007c1874abd907e2ae621f844101860c3a51aca350e5e2aa66bc8d3b089a352a51ad37726b610bc69d872f06e254fc9bb4a058ca219341ef971100420e62501c1d902b1270e13f947a8823122420848ab8c2a22aa4d9c25d2ba9267641f9642834f09740d3497d8cca50fa4bcc04329d525d642a8bd092cb19bcb9b49598a5659ca4a8c8592c55253e2f9961a915b114c456458f84ae163a4a3c03d229124c6339954e925b19bc86849298cf246aa491c66f2e35242623b96c891a317a4a9e462b8c2218aa35ac85f0f8917e633f85f886470c8c35a4641832e19020f9c03703e522a682d8c32912f0b1cb87488d831e5cea43fc71f2e7915963ce856490f7115cb34480184d2591a3ffc2692be11fe612b95b68fbf1214a7747b1890a26ca3d5c27912e91d3643389088e570bb4ab0464980961922143c15b050d1c5e08294c28e27186ca2c4117822e4172383c231047a04d2377c67313091ad605586ed06011ace2e485028d3351bc0bd46938092070c0bc46918d3a1a7c42843d98f260f62347c62d1262144a324c2ed298919160ef85d88c87211441f87652a61190615283ec8b83099c081824c8b6b15fc2c292c68b2f1a5c1504421aaae533434284208b27187c082824c8b1f1794aad455594062814335455184aa097c12d8af28a0b25944a344f589ea05ac0b18c0689eb2f1c0b48c8889df153c2f492c089db1bfc06385ff0a0513ae3a082f30e3a0ac2274c7210cd50e7605d83108643186cb0b429184ca567c04f80df01b2062c0e5427584ae08020fdc2610a56599a0fbc85f2ca1067e2848e7a82bf45c4bbe9094815f217c12e95e12cc501061e083ad2001002600480af008244ca058c7590f01010600480af02be403c020911d00fe137c2758f38808300240af80af201e02c4034861b0c3e1abc02080071f12067c4a494bd22350106004815f015e403c03480b10082067e1949724815f057c0588069109620e430c861f0d5e067c03281fb015e00d426882750cde1ce40fb90d10e5a26247578ed3111e14ac04241f789a201fc0fb427583f613440cf86872d32057c058974d22f602bc034824b0472488409882750a125dbc42588390c321abc7c9915d02362e9c294874109e909d603f86190c3e5c547568b9910f2046c29789831ee219d435f41fb8d5e16d20fbc4eb2039067e35785b52e9a5a647a686872a86014c78881152ede3d4c0fb8f4482bf5d3408b824b0c3208e430f86af0022056c057815f2d322cb426895171cea067c13a8f4d1e9204dc39a81fb1d5e14ac76942758d5e00440d290db21ae092c11c81370e6a04840fd419f849608e46188137180e0dd457f415f8d5e004405780b10012045c0af90cb076243ca0afc011073a0b740288f8902b608e412090f3042607d462740b18012)) (q (ReplayFast.packedGroup 6 0x192c1188267088a315c698816308a250dc4d9405f8caa035c14287330e06028c36c82f907e20bcc6c9810d0566193c336864d107e00dc96f88c51186223c46e808506ee017402f806108ee1c9415881050a7a0f7c09981371a92192c127823104ce18442228c571a62058c0e79029ac2a06aa066c25b02c6116c06681ac97f7054c1264abd957a2fea80ec45b1af5406e0f481e10add40661318d6f0896110c68a5015806e07cc0329498a023217c7fec1af28ea1eea7fcc98328c63e4a690cd2106ba352a7f8c64f0c9a1c927f4c19b07d93f5e42e87c49f770ca418b93549f6f192c9aa4fa7907e20dc40f47339dfe1cca614c0451bc91cce3998c291a953e86130862f28ba048a7c9c69b2e693e3e12a846313352bfe01e874b2d5a4b7a381cc3d15fd087e3b78857115e22c44d489bb29fe204c41587028363177c40f41ad8362087c0d64f7782d654ea665c2530be21fe43dc896f12da046445294b32c612e7611282008f7317c43fc94b504051c0e39787b8873b1c0c1ce8ccb173a2d127bace6f1cce323c70e8f7390b222b27b6c3f916c13d7e0f0878895f33d7c2078af89ebf2da41fb8b069dff3bfc1b5836d06aa2d3a7accc0f081e39b2792d451276a1cbc9d9431b9e4a0c6a7aac25b2b3526e671e83511b6d1c0e38189b906d60db45944cbf86d60d546ce4c3d997e30f2445c1e90889022644580889e93014c077431ba5ba0c6c9154f3f8d2e0854464c8c90d7d3c96197831d244d3abe430825b1d5d3b4e7278d7b1da53c866078d7b18852f363b78bcc9e0f1dd45e6cbcd0c5d16de3b785b69e031e4c4ba48e991d220c2775ccb51da6253c7754efd84ba3bf277fd043170a0d445ac4efd8f26060c42f8efc8e071c0c4dc8b329dfb18bc4b78ef9914a23b44d483d903560eb43dd4ef58e5e4fe2779c1771de33bcc77845b5a55616d49664ef38e6a1cc49654ef1a57a1cbc95d4eef82d21dd4966872f259d3b9e0b4877507993b6642a876f0f753b5e3c98183298d3b3e42f8ecb84ba18ba6c9c5451b2539967328d2f07e63532499c9331359247e466891f29393b0676587311d813b2e98f873526293b2631888189d8f16ac2d484249d831cbc9894eb182322cf2757d6572d06120a755c4d1026d364e137864f0c9a364a1edc9a5135e23ac48383db043e120a622c483188a240a73bd25b0232487273ac25b1add39961fc840b1a4d390eaa9862e9c6318bc0b495529c4b06ac6ffc22503f9375634b86be9ba7098c6b74173a8de05ca4ccc9991b7f090c0974d93826e04143924d7ba886529c3a64d6f90ce55ac3a64d61a7f6021235cc53d026d0a3e6b5876f1ad1035e14780d70d713446ae7862e86cf029417c40d781ae1a0434492ff065a0d9c6ad4ce582d2316a1b3c36701ad30ce44c97209733111c69949998c9e19344268cb30b261c92399cc3316790d9e344868125fe0cb4146cd3f06be346206bc83f106e206c1468367065a1ccc06b8d79100a266206bc28d06ce2e6440280d6997b1e4c3df40d7865a20fc41b881b1a9e0d7c69240d381ae000c0694b998e66266636c93208e670cb44cc832d0e650d9e146883f106e206c97f8b990db20d9a616c039185932ae0f485dc86cf0d9c61ece3d06c633fa381c36906ca33ca1b3c36b0e060d9c67b4c3386ea34fa5cccb991ab52ede2958d6097331cc426e92fc873b0e7459d837116450e761b9837519810a363428bb7051a2e64196831d26a60cbc1ce9248985b5c240424b99907e20dc40d8c2d18662e6261bd52d0c5d30ce6198c2d8d0a4fa461b86851a7e0d7c69293e90eee354a1cec64f19560e725dbc68515fe0cbc19694e524912cbe0ee84408d730a3c35c8c2d176e30f498f86d9165d30f6342942707664f02616c6810d124c7a5dbc28f0d722cbc5db86d9263d2ede41f88371036193c3429427176e0cac18c92590c964d7a5dbc6850ca22e646168d4f077e0e9c3b792cb26f6353420d9456965f0a3c35c864f15fe0c645978bb7180d2cbe195868529ca496257fc7331333332c6a583571a411cce399837106be32f239bc97113321cda399ccc106b6345a35cd3e70d0a4c02147c64f165e1ae4196831d051e1a24399428f965e0a3c35c831d065a193c41f883710361ccc3578845106e1f5c18e832d065e1cbc57f828d187a33941a88d109a77102c2048bbf013e311a688cddd17fe377a672c6530c9e39b45ee840f07f249349ab8c0f1be202ec1ce958b0c82577a61ec31d065a0cbc32792370c964d1a5eece6f0ede39b257fc6af108a20dc3eb831d065a1cbc61e82d719e634441ff84150f6633945ee9357031e2bfc1f64c3d863a0cb4397934715fe4cac1608cfe98532d141ae8d2097ff1dbc2059390965f193c5978bff165e0a3c41b883f103630f4614836b06aa119c6d54cbf86d60d541b38cd4987b1abc42288370fae4fac9c787b3187a39b41a88ddc987b0dac1aa8da8965f0a3c3578b2f26024bcc16b847d1982352c17c87351add2cbe41b86af108a1a243eb8b2f173220dc41f881b186734fc616c35f08ba3492612c4df23f52cbe9f5938f0f6635dc6a6835f1a4511fe6608ccf089a32fa147c64f08fe1ae4196831d051e1cce603864b25b50a3e14782b308fe1ae434582dd05d20a34399832d065e19b46558c2c8e670c74196832f0c9e1ccc3368c2d073a) (q (ReplayFast.packedGroup 6 0x25ac497896f1352239442f8e751a2e350c6a080f702d21dd44ea8ee70a2626cc3de81f301f65a7aa48c71b107e0774b22844105020c3c1c59490a0f70a34690871f20f5525e62b835d18a141ee42f907b08b6350c6a0852b164504462288110a457217c9155491805254c283dc43520f5521e262859ca907060c90e547990aa51e2a3ed4e32b86567aa3dc2b105ed47ae41f883723d551e612b9376a8e71984392545d839e1144a6f54598f964a7aa2bd5512ab5514e11d8444a89706748a1497584ba25d2a1fc5f126f550be35284e4a64b50bc6b5932518c950be12e895126ee316a9fdc0a305ed4fe613f828307d14fa637c864aa76754b43de537788d24dda9bdc2512ab625bc4b688a529662e765ce81aaa6ef17c43b7917fa2fe556a9b6c601103d4d7eb4287dd08ae4d6e4da880ea6b31a743715357acd609329a9c8630eda17b496587bd10561cbc405534386be314299ac037293207ca993cd1d06be350a992c25d02c648742f7952b044a54e2274c72309d14c863ba9290a627098c989504ba096556a989c86707fe18bc413896ea59721543b687baa57b21344258172a57710241105275a51e1cbc946527388ba496e2348c56a4b334a462c81830f260944929422184b60882413c9a9104e1d9cb28525382d21dd4868501987e64062926d22d2ca908860b1845b0441492602781748ecb1d9c3b25237907e20dc40d5231947e29043354f1fa9723c7a917d4e3026548b614184930ec619aa915d043184657fc65e522989ba0bca523ca49149619aa522ca45148e19aa913c20901dd209e3ca8189107e21144aa88ed104d487612e81652aa654aa8f6c4c52ae127560c280af2ca215f472145c583aa1712413c5952c3a15341be87648f831d5c3c247bd8f82209c3de49d393aa274c33551eb8ece206a86ac3571a39348e68f8cc8968f2d1c1ae8d22968743545a151e9889a1f743b6880ea3c7192c18780bf2b1d4716085824ca37b095c58951b988ba374a8d7c4471ba546ae2058d3ea3530da46ce5199888e35ba8c5c547230f0284099428f8eea0a3a8bfc96f12da26a44d087bb105653fa21ac4351679017e02f913d222945ee05f830e99bf45ec66f8351069e33da66fcdab06c6337a8bdcd25199e0d5c6a74ea78eea3a9a8bcc5dd047616728b9cddb1bc23bf46c4516d8ede1ddc6e344eb826613ac8a88015003e099c077516789ce59ea8aec461082a266a8accd9d06c6335a8a8c137020613aa73ac4151ce933d66dc8efd1b012f565ea8363069e2fa25eacbd506a22f6266eccdd06c60d3c6d44cdd99ba0d4467a514d88ba35ea8a4cccd1a9a0d5c6914d1f9a3e0d5c6a451438816103c5f1513f86ae347a661ccc306ae34625f0cbd306ae2f8289ec5470da21cf2899d57b2a8944b6664895119890c6ea29831a92a309744ba876d1056254288ad115167a448e5bc835116a1447657b835115f5446eb049026a22b43d4882c36906a6367287dc5ff2ae543d669f835d1a31346e6a0835d1a35438e692835d1a9d43665f0835d17c543566a4835d1a3d4346b6787baa19f1e4c47ac61311e942f66da90b58a5636b2855cd8306fe3652844c1632111429e42f862e886b14ac6a843d791d623cc1eb83450869423e2a1873c966b554c31447b982c6096423487b9035304640d44b238bde0964207885f138e0464ae949c782c6103c42f89c71c850d961b28b23166a0d8c1a78b4e966b2cec1ab8b3496470d945918b2506a22ca21b2d08f06ca0dbc1ac8d16a11f5bfc1b4835319a909d60cd83ee8353058c23487f90be225bc4b688a5296606a41128274a11311a43dc48dd8142237283fc1890b2941f62f887f908d2547a656c16302d232b2672c16319c941ee12e862f12da52cc0b18e431366089408c81fc91eb11d447a4bb7976e2d12312c0652d3e189404250798ede35d283bc91f1f2541b642c85ed2ab5418644e81229c1b10541fe8e0ca0bb17c42318d7aa0af0974030505589be55d2829c3ff197941462cf8d44938f08944e3504fae823982826c18307b1412e2ef881c97972f2c790504384ba597281ec8630c5d40ee4318626a07317ec2ed502f8eea1eea629c45b18a5406622d8dd29f6f2f8c5f0835f17cd035e06b835506d62fa206bcc0f06a22fca02fc65501ae1c0c39980a300be0c5c19483250c9e1934392853d1f6e04ca7fccff9204d2af66b09026887710ec12647378f2610143df406190c61cdc317405f8caa1ccc38180a300be035c14286d905e60be403080a31b2635c41f8864f0c9a20fc41b8abd0e4a35ec082853d0bbe04dc40f82671af217c463040619a96017e399870300be0d7c0518d931a3e195406b87330e06017c1af828501461b6417c83f10db2028c327864d107e1c94082853d026604dc325823104ce314480c845b286d017e32a80d7050a1ccc38180a30db20be402f8061083e2f8a030c6550e061ccc0518d9301ae0a1402f8d4901461b6417c82f30532218c03083f117c6353469385a71a8a350cb32877511d62694b2848dd820a14f4aa4406188322f8a02fc7330e06028c36c805f205e018446e502f8e621cd490d48dd8e061ccc0518d931a91018632a87030e66035c14280a30db20bcc17c806107e2218cad381831a4d01861f880a31b261b64327864d107e0f7c6a4872510c6041429e8133026e) (ReplayFast.packedGroup 6 0x10d60b483f104ba2bd438f84351c86219c69f49d395ea1c7438d805f13a648c2523caf501661b6ca4a83649383538c8a844eb8396570c17c428f907e20dc76441d784aa116c24140b383ae16ac05941d795ea0a3c6b98d690166017c38d871d148e075c8a489c118c6478c6a68a4b149213ac732828d167656bcaeb8dd3088e34f24e0c8451a9a219c13185ef2a56116c4b68d7b29660fc4732945d2b160e2c69e480d84fe09f4177428f95ea0a3c5a1862b1a4513ae04f8265109a212c422818f08320faca858641071a05c44e09356851f46ac4068af5051e1dd442f8d3f04c60a345268b9d09d618bc4b789a918a52e76131885f0e3e2cdc3c987bb135a25cc21a862e966f344c1ae8b36967718ac5a44a4d95ea1c7438d80b300be21140c7841907d6293459d8b99813e51f436f82f8967720fc41b89d30eb2206a526c783149a0e2c6904a4f84c214ac317480d998634fa147cc550c562d02146c5ed22990446205901c816702cc1468be70b862f8c3158be0816702cc1468d77101a075a059d44b0166044457a8a4f0a921c6cb3f860104d258f438e8783051e18ac2159133269a4cc4585c3451a31293e87a8b3c9483196432f8724947f058c22d88b2942b1b7c84748b384a222cc24149d38e3a1c6c02f89d3142a0d7451c4a3ba92e2c2a50ac71d0e36017c4e9953106ba28ea088c0b3228633940888c5718b6218412d87752df6167c62e4111a28604446a98d3f10c24962088d143173a02cc57a805f02220944672967f0bbe17ec50a8d3f10c22e6250acd431ac6218450a81d12d76120a088c25119ca2bd402f811110c228542418903120a229445881ab035a089475881fc82232cec41f871b00be28fc52095310e3e350430b8a4f1a6204440c29050973b2bd438e871b00be20fc5ce4c55a05233125a0cd431a3a0d745a04b49a1c62d225ced14302ee33943c1828f25464a4461f8425149e49cc5264b9984b6116c1108483044a241445894de9337059412d84630be6266c459c903120a22944588b9c8403080445994fe8303060c3c990d081672f94059828d030235dc406c62b229106060c08d5888ff58d41f54181901a11fc059914315ea2e64086818110be097427590a712de26a491b876718a71eec3c98d2889d7017c41b852719861b7c051922f09d52e66059847f101a450c086818115ea017c5cc8e750a4e56146614b99a9222e6257ac28d1ab50606146805f1a9628fc52095311a86217c12e877502d25bec6a28af51a8e1784aad896f114a25344d481ab035a162c3de81810ce60b646164af58ac21c4a522d4bf01e2012c099480d88fe02cc8a18a451a7e217c12e883f106e33944068c5303061e4c0d590d1114a1d9c4b7904a942b314438d883f149e2bd422d8a1495eb213441f884b108a54c4a42828105062bd2522c28d2286017c69f8d5b0e3a1c6c059883f02ee33944068c51149e29143c287751a6d314622d844718a92036672825d021a39d43a685271206241445288e5135222c40d581ad044a060403e8133019607f46288c5b06ae1dd477393350f7911fe059810d051a017c23f8d711a3e348c38d880d1a9221846ba8c5f20f634b262fd0792085203641f8d4910c2105412d8d7518be118c2418901134223fc47989051162240c472907902c60f1c1e6837d101a2ae469c480d88c61f740e795b5101a07f433d8afea0f71e4c4ea5077ad0a23fa78fc62b19bd348661f9390949f0e2c55c462b8a8e561223fca4f1e3e0a34690871b016620fc2128783051e151c9db862b04ce58f4ac3964508fd18ae0bb8ce5252111fe12e8cdf20ee11fc3159028a0ef44b44a89029a1aa350a315c76d0bda18ac4b789a90f7a1abca4a4a4f851a348438d80b300be20fc81490770166099c2a38a4ea0ef20fc38d9029051e410e3c19491187e151cac393daa0530a3c3c1914310be4c940bb8ce5187e34de948842b0a8e028c36f813329c6192c17983df087d34866a58d791ace105422e89509a3721640b1943e9847090c09b4b47830a40a2527c0b30e3a44cc02f8a4e968b058cb674b39848604d257ad45307dd293e2d8871d0e3621140cd83ef050648b4b2a848f23da54c425b84cd02020e3401780df026529365268a4f0cd502ce0598b3c93ab1054b25876f2d9503ee12e90a72a5a48aa059c1d70b8602cc5a1825d06ca0acc146805f0e22348438f8d1b01f214ac853896f12d626a4497851301f63c7c821922b06ba349a07dd14301f6170a3b2c54d0ec9170e86c8af483af2d1c6a640b396860a3402f80b3168a2cec0eb842483db217c12e8611214e374c721896b03da221a0ebc71f13aa2c2c0eb85c293ab1c7c22d85c3886a39d20ebc44729222ce2059cb4310be09741f8861106ca0acc146805f0e22348438f8d1b01f214ac4ac90a712de25ac45288ed135224bc28989d5208611dc1ae8a3f1482349ca9881830f26308c41383d9197a34dc0d5888712f65a7c09e80b30862170c48c81d6a0870974853896f10be28ec51c8d132a62410c41390769a6f350ca418d2693ab0fc407dcb4320f6525c1468d210e3e346c295805f29220a34690871f10be097441f8711214e25bc4b5894d135224bc07d8c3f29320d7407b8d431a8205a43ba89d512b2144c6a284e70946595487d854d1a6e1622a4ccd15088e345a07dc25d214e)))) (q (q (ReplayFast.packedGroup 6 0x4a141d69360997332e4648504398220d7c5fa5029978e11a4609501da5364a4c94b8623253940464308a3e9e3f307c1af8bea9887310c606835f17e12f867358c8d181a2f8472f4eeb8c8225f2507d455141e3b263209618941f283c551840f13f13976141866b071a564a69ecaa30ede2a92642c44708b611746424c238466308a690c185044102be42f80ae9977109416e83ee98bb0a2c34649bf850209f419e48dd88b6075caf2820291a70cfc22083128cc7052c69e45b791ba16ac3158c5d1ae216dc751835f1bb214a46e045b791ba20dc2d5862b01ae234c62e8d7104d6149c09b8103108a038406d8d63109a212c41f8f1f0d221c9433182432cd626fc37c86af047a34dc2d380e30e2221842db8e5d197654d40a6814b0bba1114205845b1a423816398938e997721841f881d7120626a482987bf0f2238122dbc8dd106e16ac31580d711a631746b8826b0a4e04dc0708d63109a212c41f8f1f0d221c9433182432cd61be436c823d1482038c65d953502961e14222881b0b6e0d7c758c5291b5916de641840b0b6e4e426b8ce3d1c7614a471949bf8832562c1c489bf2a69317631588dd1ac6035c46980e104d6317426e8137106e2134425883f0d221c94331966b04861be436c8a411a4654d40a5878526c5348e06b8cbb85d60cea62ec5ab0c56035c46980e304d6211477589991d620fc46b88d2301ae234c3158d71109a212c78f8127098a23746b18a410b4e20dc2d5883f1df22134135884b108a038c7758999049a3ac40e283f1106e20fc16e8187103601ecb8f8c5d1d9232ec0f0835f1aa6374c8554d719e3e35c471f4f1f91ba09ac09b81031a3e0f0ca17836a9ae320dc2d588dd1482213441f884b024e35c477cc2f30d5235ce39286f9067535c6426826b109621140718eeb1332093475881c507e220dc41f818710365c7c6b88d729dd710640c7958b03963ba60a591c69d93347c13e95929d63072c17b83550042471a691ccb908b6348a65ccc7506be32e272eccb506be31c269ecd3d2cd539368fa93b527264e7c0328e2d8cf230b25ffc45d17fd35de12a845b03ae57940fe4d7590be1c7c41f88370e22211499f881f0ece1e143ab85df0b3a189c251896f12d626a449787bb0f2635fcacb8de89ae33904a3c8c869a7b19941ca4999831a06ec68e48d384d6035c422958f0266090c0818101020a462c26e8d1f04fa0a246b1802f11a61064ac58389137e072a469d58f0206035c099918b04d6266426e8d1f0512040413e81051ac600bc5208527048632cc41f835505ee0fc40e282130b56169c3c28d37246e18342ed88d302b20df462e8e3f1aa6348e6e98d231a7931763068c5d19760d7c6a98dd31b86376c4a78c7099773bac65d8dd298bb18346b88de718ba35ce7268e6b129e323262ecc5d191535c662a8eea98cf116c2238c669907116c2238c829ac7196ca394d5399760d7c6a0c45b08ba31da65dc45b08ba32ea68fc84d107e212c41b8d1e86ab213441f884b106e0d5269ecee91ba639b269bc6f70a013176b0e88ef11d625cc4d2903d03ee095c62e4d2d9dd239a4691c35f1bb134867048ee3219e38b268fc2f905e610641aa4d1d973251ea645ce5d28f2322a672c75929cd318e426884b016f02e405b824c81af02cc631835101ae4562661c0b9244d318e06b8c6299570dfcb0e4c63816633b41a7915886d713942d384ba86ab1aa415840d786aa02cc1b5835101ae36da62ace6f28f2323a1aac3551b39314e3ed904e97331a7435382f686ab035c05983551c7927063c8935e81af314c06b805f1732035c135883700be10644e04b4583122d123b2c20501dd035e059876501ae1d940598c5517a9080612a816b0401317e11895f296770a641a6476598be02cc3b28351167638f262fc0b30eca31541a8834f19d9109e027842701dd31763ba8c8898ab18ac6294be182c6080254dc49309222a6c6558a7e94df4fe453747658eca2cec6db47659b723154629876517c231ac62e8db494a7294c528953097c336743b2871b0e3e02cc41f915918d636bc22c84151cea35ec29385e11b66028c5f090fa98bb1804b3f4765816636743b28861082a117c6da967f0bbe22cc0b28dae8ecb218420a80b30eca36ba62acc53016631543158cdc967308cc59c4c5598a63c7c0598c551b3a096c20a915d120626a46298db50a921cf4357916d0f7931560598d9d082a11844a88dae97d3370c1b4c41513350d4e88e835306d22fa2629c0b318a646a45a88c5381660d441a98b7897cf59443c98b628d73041405186b89383028c36f8547138204ca100c7db0bd607441004be1a96204ca5cec8e307892d263b7885f22fd2d162f281d128512d0e0c1879304ba1dbc77e812120212d0629580fa967732fc059476584ba17bc3b281652a564874195896d044a52cc0ff4b37830a1e44526c40f24a5292eb6787be949309445a24a47863a4b6a3b2d21d044a291a057c25d214e25bc4d4883f108a02bc3b29650948f0594a9d49d383061e4c77c45c38bde4dea21ad0a70f22573a059c4350b5e02ca21ac0b315ea291c2e18435016616a45a1443581662bd452384350b871b74a4a443581662bd452386dd106e21142e18b4104ba274c21a87d70ef62d2442c85ed2ab625dc483964b1a7d10d652380b3083610d40c18b371a4d) (q (ReplayFast.packedGroup 6 0x9440b18e24843f0d7c5898b7d09ea2e2412885f308d2087c1014e679b9a1e443df89ad12e618bc622c52f17e736dc1ae8e3c8ffb2de4131847110be184441b883f0e222fcc5d889ad134a1e444b98c4512f6556c2ef87fd103e2f065ae835f1781396612a91aa9bbb2d3c5868b4b04aa1e4c8d54dd9969e2d6458688651aef058c11082251aed29261af885d162629243df4bb99b9a2ec65d88b54960b2c145dc4dcd9b9a0d841ae8e589a23217c12e94770f2204846884b05960a375e1ba920c9b9b368c1ba8dcc977346a45dc4bb196fe0d7c5d84c11981a2fc61ae8bf097eb37641ae8e68977f30441ae8bf4960b399c1ae8dd695ef2bdc5828e6d06ba3772582d42d26312bde8bc8bbe86072c141818afb06be2bda90dcb8503ae2c7a906c3611b4946f613191bc97e71efc65e879116c52c166078b0506ba2fca8f1d1c706ba35028e3c45b163946ae22d8c44a3532d5c1af8b82a2f350b45c3515da93e450a67accf51b69009e00d802701d145262128837109a212c41f8691108a0a0437c80bb21ea19ac1c591430476452225ac4b500f532e64228eeb07d632e4a98514d884a211487a945b071632ea896c0152d79065e0518196a19f20fc4229178a0f74edc94483bf270d41e607f834ca08721547355029909a212c0a78bfaa03b20fc41b936c9ebf0c140644e0d83ca3d7a704d45b07dd364e17482df07d934b606190f49887218424149ab891e26aa5e5cc8d1c36115c7354b999732328c2268c7e973341742258e2892474de41d193168b6f4bf49b583ab27b50a4e0a68174832f18ac2db80d7062a20fc1498b99032e04cc04b8c2318be038c06d8bcb05f25cfc17b903705160cdc221917f270e4e348f8938f0cde310c69b938522ba248c25f89932dda4e02621c845188619044be83eb09d232e6016839698870d5425a83c309c92f2e1f880d7032e04cc06d80e30c560a4c6c98c5f18462e642db883f108a10943c08d2d1c1a40a414582dd1976110c7049755292629046b88d371d46177465c88611796182480e84bf0b3a310ca788d7aa03b32b480e50298266317c06d84251faf1e0419d4d2d907e20dc4228443067634b465d8ef99036383e3ac8cb89c1b38f46e98e9c97330a4c31585b701ae21140cb8133012e308c07180db1b26383c5cc82f92e7e3c941458a0f28aa383439083eb1ae25d5472e83b11de1364e62f8c23026621341378d930b3e04dc2c992210206139435284ba9c1f383c14994371c1e0a4c0cb8e5c9dc313d47784e5da7b21cbc9eb4e4d86be36e2707c0d70526065c0998c5f01b616dc212878101c6308c315884506760a2c16e8cbb2eaa3bc47048a411972354c27a4e098e461c84082904300f626ac72e4781866e450c1ef82f2832f18ac06b853d032e2e6439286f90f02358e071833e8f0314f4315819717321c9437c829305ee5cfc17c8d630b6e035c3c09455067e049c0968e088f0314f4315819717321c9437c829305ee0be47f88d63148216dc06b82892e7e0cfc093812d257a1e04704c0db0512213442588450c82516c89694488f0320fc1aa8021072a10fc3c08c7b907e20dc3c2881a8f031e0483c41978c5614f46b18a41098a16dc06b8845084a31ec13e828905ba3b840cb8dbf19760cfc702d5e9219e43d265cc83f106e061c40d4c7b8c5614f414980d7109a20fc42588371df12f265e487350e5e483a5e4d20d0e62486a149c0d709ba04cc06d829305c22f2462ad0f506752f2631584dd099626ac14982e504fe317c611813301ae20fc41b884518aa0d540108bc91036499c3ac83949793211406b84dd0266308c149827f05ca18ac26589ab18aa0b8414c80db01c61b6441b884d109620fc34886af0b6e39345e44c558c820fac1c4959297930a6406b813301c651541aa8103026e09bc7028bc91972382462a86b51af631ec2f88e0e9c0b515470293869c9b26ac06b8097108a0cec37c866b1dd639346a9911c9c9b354c814907b1fae38fa4d5c4911ac61596082851e8527035c26e813301c6317c61184cb09ae1b6441b884d109620fc348862b0b6e04341598315108a45448a6827d05d60cdc1f6844328aa15945208293072639344d5873122ba45fe6418e1d08a2323a8aed385033e4e0a4d5d3a3271e4eb49a593650a1210bc4d5456581ae041435c851f04de1244ac984e90aca16c265cccb91cd9453606b8837109a212c41f86910c5645346b951598cfe30b2622c86118894546081807aa29b0bbc06b84dd0266308c26586d9106e2134425883f0d2216dc4228721020a147c03d8491084a39741f75143907e110487a50438d4a123c39084b51cb940de7068f589dc3049c09691429c1b102c8214d2180ca32d601b949a9887310c7708d211969311e7068c4717fa0ffc6074e0d9c1a40da827c731033d3bb603b83549a5b320c8274cb99a5a32e482e8eec9e43098c8a64e099cce3abc7044bc998862f24790514d84ae09745e3514985ca5daa8a1c27d01b60384426884b108a109416e819728b60fbc896cbfb2b2544767378469191d43d637c8312a1c71cbcad150d9802e0a24ac050d584ce038c09750cf804a0e5a6dfc2331b7d065e081819700f5410e2048c47a086311a847d76b05ed41ee6f3835f1b0141e68258d53209e49d41df9051874a4d9a827ce6f191e115c70e504ba722) (ReplayFast.packedGroup 6 0x2ec417d8e6f1eea44745ee85f118a6589a5d8c8452b16035c17c828b17612d2e03789d306ea49649ab8d8510be07f40cb80d7108a029417c828b16e60fe45a591790f661cbcac5907d1cde2ec6b1a923696e7035c0fe935700de029417c828b13a63614422934d1aa645e491b96352b15274e0fe9357032e01bc4f680d713a602944eac0e52e7e03740c5884d10962ec24e9c1971b0a274c0fe9357032e2754a288b9293ab065c8de8d8510be18bc4bb89072436065c03791bd1b0a217c3178977120e07f49ab884516e627545b38b132b162df40b58ee924e94d5e0378d8507e210648309179269b1e4c130885f188a18bc4b789a90f761dd4998d6c723d7393c1ae8dc49aa709846a99318a0c3065cb694bc197822e225b9c79312de25dc4d489071db21eec4ea91eb171129968968d1e93d7217c317964f12e208a4830406f9b0a07f40cb80d7108a0c0c4f6825d00de5cfc532840f16e6039406e8c4501f645e4320945b005e0fac1c4922b13d548c62298e1ca4570dd41ae8d6f088e365a5b9c40f10be032c9154a6583fa01bcb9f819713da0c0c06b884514ca039406e929b269a2dcc3208eeb28b60fac702833b051631ea5b9c1971b0a07f412e885f16ce1e4c0c180fb24a651445d44a65832e0c0c12e8d8510be032c94d933093af0be4178807106a901be06b923103fa065c181825d00de311421289ed13ae27aeb6c8e3c93af037407283f1107e0dd41ae8d6f14ca111c6cb81dd2c8a11043c080932bd101be06b9231032e07f42128b79107e0fc49a689ed106e01bc22381b11af501be06e80e5109a20fc425883713ae27ac0378b7293af0374072884d107e212c41b835f287a275c037c1dd2c8a450c3c095e9103e083c037534d96f22f049a5c28d171948c61f88d85032e0c0c42f80cb269648ae6bb925924622c8c71a4d7786ea0d746bb8c72a2f348ac1ba9178a697065c0658d8507e20c0c12e885f266337645bc8dff86be486c58f890502c6088422d88b11bfd4c6642f925926ee39ba6a9cd531add2ec65d8950b05ee00844e1524d908a1904ac5810b205200ba906c35d1ba6111c6cc51ab8ffa2e52534c71b0a2e20fc41b8a689bc30be41788091056129a6144828b267e207c0749531017237824f7ca6913dd45267758e71909a212c776954b0561383e41f8837103621344258845084a516c126810b00ea01bc8478e0f05e539b60b487770b1137863ab85dd0c09373626f873c9b7314ac73e4d859ae61ff63fe8e3e98eb32441ae8c749ae7065c5ca4d23adc60cea537c47706ba25ec6f987951cb51ff61ae8db8886b37841ae8e7083fb348c3578197108a1b7c4f68af70ffa10d41fc840f08160c0c052922b0c82223414c81fd26322c120fecaf70816035c4f6840f060621141fc8a6f2456063c5d8925901961c4442f82611696369c91880f70b4e2ee43c8862f12de25ac4b689a911aa52cc3db834d07720ecc5ee82fb03fa07340e795031c392d2e20783030b4e2ee4297836104c2217c20587910c5e25bc4d487b70eea368221ac6df0ffa065c57b8b4b086a34462d58b04886b1b7c3578b1904c248c421a85a71b9910d642f84349697035c0cb8d230dbe2bdc3fe8b4b13da1b6435788451a224fe43208d7301ca03741348eeb28b600bc27483eb021640a26b9c30304b22bdc3578ddd1b0a0dd41ae8c7308b6058c9424d118606096457b8d73203a2c6473788552db234426b9c30304b22bdc6b98d85a4b2058c6c28e598b3e37326eed6ef249136163c881850356229c4d687bf0f7a21748d54d7384b20dd41ae88611b0a1e4c0c192531b8934466f887930306494c7274b4b8dbe1abc1818b051a22373436c869d108a2d2c58c92311dfa48aa58cc37506ba36da3fec1970dbe2bdc3fe89d388162de23fec1970dbe2bdc69186af01ae274c2d58b050b4e02944f6884517721ff49fc8641031e2c645d8c0dd2b56542a58cd1a90f221efc4d78907135a25cc73689d5162654ac5be49d583ae0d7c58649d393a6065c36f83030d5e2754524c59f1761275657b91a916f21e4412d89d51cb22cdc5e0901d1631274e0cb86df160a065c36f830315ee274c69180d722921b7c8d486d90d3a1abc4228a490f222ec45a5cfe929020b846b9872109664932524c25d107e20dc3df89d5135a48345e049d3832e1b7c1818b79032e1b7c57b89d3160a1abc5a581830f2646a44ea8bc1203a29246ee49d38dbe46a44e99148a64b138c1775149a43a2e124e9c25d107e20dc5a5879313a627544b7914917814c66422864127f222340c7958b04da0b9c63181cb009e052cad5817aa57b055c2b7529ba5362e1c2078afaa53710242058b06a4e738e42a78e369b0f0d741f98d86a45748ac6f84f6da4e63db45c35273881658da92ccc8f06c231a2737ce6f06c236aa918c52f1c7948be1ae90bd1ce92d9e5b08b4b96962d9a915c3611afd348e36f8d228d1f21643474bab8ede1dd45d54b2188ba116c5904aa386ba097c6218bc508c62fda534caa306ba29a2913c02901d1399e118863893f327e41ae89f69a470fc4357819715ee348c20c85a70b562c1442f87fd04c2399a90ed6d116a148364b991498362556a691c19713da1b648a48d22a3571dd47274a49949239b28d4c86110ba2e128bcc35d1b092d2e1af8b4a9cdb2c7c72c8b849c4b))) (q (ReplayFast.packedGroup 6 0x32c94d8303235237640cd821f1709066e2a88dfe82272ea41af8b52815f02ec19d406f80de1c7c6c2885f03fa032c0cb80d703b2098463b8113015e066c07280dd04ca25c4ad0889c92e320fc4228fd6913b5cfc17c89d700fa493409180f901ee296a0cdc0af03fa035c037871f03b231dc08982610e3a1c6c6c2885f0196065c317897112ee2274483819b024601f417c82f71eea0a2414583370e7a29944f54a0f87f237d24f5c51710be18bc4b58611107e1c44422912d01d20ac405c958b088648b44f585dd08ee39041b387910b4e38da1b3c97b2d0a1f6c70c419b8e3e03e407b8d9f18da102c0eb40af81ae01bc38e81fd0e3e076463b81132e7e02bc0658d8501ca03740cd8971113a0d9c03e82f905ee0a2c62a88450e36283c19b883f2c8a25dc483896f1352274c6458bdd1971322e69e8e408337098485340af83fa035c037871f03b231dc089973f04c21c7438d8d8510be188406581970c5e25c444e836700fa0be417b828905160cdc39e8b7314ca098442f862f12de26a43108271107e44b407482b1005202e4631866b0886066c1f280af1916103c5e388ad1801322e2078c1294cb102c532436784c2048c1b380f901ee367c20a8bec98ef14ac6d681c986ba38ca089c1d900de36140fe819701ae044c0e4826501ba10641f8826110be20fc41b862f12de26a463b881f267e08243b38c8b0f760cdc3c995d71bce0d746b784471af931de130885f0c5e25dc483896f1352072420c83f118ee39043b78ed92ca21e4c2d38dec9a7b379c3c98ed89917106438f871d109a212c73882f3012206dc8e24c6984ca1c7438d96e303ba39c46344c7784ca1c7441f89d303ba5914738833718d3029417949eb98d236ac4568d8a839318840e4841907e22994130885f0c5e25bc4d48e4126ee3b643c98c7887c344b468f8047038e06dc4f5411380de1c6c38f80d70226037407283f103b2098438e8d8510be07f4065883f108a18bc4b8889d06ce01f41f0827d05ba0a2c19b873d084a591463b923718f619943ac8e0898ef098442f862f12ee241c4b789a9108a274c5ee908f245a39043b796511c6e1314b2a4bdd8336516c54c8d3d03ed274e130835d1ade5a1c2238d9a87c3032c6c2806f0e3e07641f8826110be18bc4b8889d06ce01f45ee811283db0d745f5411383b201bc6c281fd032e035c4e9873d084a0a2c144827d01961c7c1f8826110be18bc4b8889d06ce044c4bb890712de26a431082710e3a1c6c0748b730052318c335817f03360f840f680af991602bc0fb876f182507b6238835d154607b4b258c7693a7032c6c2806f0e3e07641f8826110be18bc4b8889d06ce01f4310819704e207f406b884d10960bcc14c8425054a0f8c631810b049a1c7c065826110be18bc4b8889d06ce188438889d3162f1c6c41f88370676207cb7181e90c09274e089826110be18bc4b588d514ca274c42f8c6926ee36aa532c26106ba35046b749eb98c603a21b3c261024627ac07c80f717d9076603781fd14ca2c5c0ec806f0e3e07f40cb80d7107e21141b380e501ba3e847ebc3372c8a029417b89d5005a1994aec94469f430994b9f884b108a0be44eb8091031e562c775810b205259241cb4367962e07f40ec973f00de1c7438d8d850c42065c06b884506ce0a2c39e8b7310be2bcc7b6958b08162c4c4ee8b890cd622b41c58b6c9eeb07f417b806f01ae1cf4b9f8621032e2ec4a238a6886cf07f40ec8367162f2c5c0fe8dcd00dd2c5e0cb80d703fa36140ec8b1725365cfc037871d10be20fc17c82f705160cdcb228c5516ee2de262ac0dd01ca20fc41b8845103e31ec104820f22912c5e0fe81d92e7e01bc38f8d850c42065c06b871125362bcc39e8b73162e0bc20ecc06f03fa0764532c5270e7907660ec841907e201bc6c281fd032e035c41f8a6518aa0cdcb228b790b4e2f9e42f883f04c618bc4b789a9191e4cfc3b38be70f75323e42f8b7784c618bc4bb890716ed315613280dd1096029468f82f3031a01d4b248c5494cb07641f8806f1b0a18840fe819701ae2bcc0e4c73d0392299413e8b738512489c5344af3a37a217c5b98b8926ee2c4a0ecc0d715e6037407283f100de36140fe8197107e1094647827d05d20b7414583372c8a07644e689dd13b609748cc41d98e361c7c38e8197107e2114a2d866b211e0e34a499779267e076457d91b916113ba622e8d6e83b31c4412e90a712d625dc49789071dd2128c0ec8b7796ee35ba774c621108a354e2ce85b096ef5a1c2238b76991f01bc5798bdd18a707f46e64bdd884a035c0fe8b4b81ba2d2c0ee8c54969703747eb4af38c42065c1388f2107e201bc6c2885f03fa035c3178977120e2f745a5807d008e03a4631817f2c9e2bec0eb8af297bb009c3108f2107e2032c144873d01d200a45348b7316262bec8448b8896e72c846b74b4b832e035c0fe806f1b0a0fc438f871105e62c5e14c8f2110be2de43178977120e25ac46a81d7161a2c5c07f89d3ad860d320eccb4f2b2e2dea037cd8510be07f4065819701ae2134425806f13da4d5cb9f89d31696039406e826513aa062c622807d012200bc7d081d92b052d2e4e98c4513a609849ab806f1b0a217c31081fd01961c44422862f169625ac4b888d5113a2dcc20583f9191e369c8bc80f7111a048c14c807d069a) (q (ReplayFast.packedGroup 6 0xd0a138c40f04b2429c4b789a911ca217c1ba96c70eea05a43de83c7079226cc23688fb03e50886830819706062bdc1108271043e215412c89ea84e309644d78af68443065c181906115ee2c14110821f206e09c41f0895123d50f8622e923084e3065c06b80cd060641845828af7004e088410f9037168601bc41f81dd08820e24138821b02f20d36144834284e3065c06b80cd060641845828af7004e088410f9037107e0774220837d0ede217c12c85df2ab62d244b7845d11ca0d0c14283c902d2393a110c25906ea14bc73790a712de25b44d489a1081e4d4cb6341ff9a5a05e41448338819b08840668e3c833709642f281d10b1e25bc4b688a5296606b408c81fe819b08840cb830315ee066c207886106ba31cc066811916a50886b6d819a83fb17ccab641d990aa52820cdc19706062bdc06b831505661c448d4929b03b2486c5c28b1f16b2240c47f845b11ca26a446a8ba90eea3b9c11080cd03361ef4142822900fa1abc33a82f315fe2cea0ecc1972439075e1be81cd088101be8bc8b66804f009c2d5806e824723a41e2406f80de38ec0cb806f106e009c101886101ae07f4091856b03b21c7c05289d507e2039413882650a2e20fc38881d7066e59141a6881b0ece169c7479651134a23ac1f083e306ba42acb0e43e196ca32ac5b8434d840621845c883e306ba097c3c98dbd1b2a376cb43861720ed075e634833a8247009c0fe819707c2063c091826d18d9048e0378e3b03b207f439e8527032e1c7c01383e108325cfc422864112e201bc2b585170462093c06b82032b16032c430834d09ea0d742058c7103ae241444f812300fa1e045d88ce517fe376a1a6c19700de009c101886103b207f439e80d70ad621141f0888d05321064b9f958b0e3e1c4458e8b57173e03fc20581d711fe23541a682fb067629a46728bff1779145e0c7841918c649321f0c0d7032e07f4013899904da07640378271040608c4127871b0e7a145c38f871110460f8c23a879307f20f842a889bb191a391c735861708d21dbc4f396e31c360cec1bf9685050a2e724f3c197004e26640fe8231107e110c05d8b18937720fc388835d23c6120c6de8ddb11fe185c4dd897a87c30f8439e49bb8fba1f6c6ca95b31ba1208e06b819703fa009c4cc826d03b201bc1388203049e2e0c8e38b651eda310c4308793104623fa4ccc1fd004e065c4cc48dd88a2114c64948b188b6111c58848238e222e0c238871f173e185c4bd871b0e7a145c4118bbd07c32dcc1f089d6904720fc38896850fb62dc45da974103d2177405d915c8c872fdc1ae8c12804f322c01344b788ba114c70f402780de065c0138c0d17e22c0a013c1fd03b21cf426f802684e3190c4f34027832e076438f80d7004e07f407280dd00de20dc2b58271107e211425b881b103e208c107820904fa0a2c3c28e0f1dd512de0cb806f01ae009c2b5827101ba039441f81d9040607f45c8864328b62114411828b066e54c4b228eeb1976524c1c6802f116212dc2ce48b19c7622be1ae8ddb1492372a411cb4b05f1190e54e835d14c109c61388c5303b115ae4f48a6306ba2a7a138c0d703fa009c2b5827f03b21c741388425115e0a2c62a456b884a0bda138c19703b2035c01381fd00de080c072884d107e212c422827104b20f8c3c98183080a10944578d112e7e0bdc14583370046008403a82991dda01e441195312c8a0e44b2b88ef11d6255c45389a50aa215ac747859d0eae06ac3dd83bf209515aeb3196510a9a1d9c321455190c2410a27ac0f901ee36f21f1cdef06ba360a138cb83177a2d9457c842505ee117414c8eae84072fd45dd402783b207f439e84df01ae07641018a150e3e07f40cb80270e7a2dcc4578271225a0f8c58b8d3c89df058c46e42039a3a300c68e806f03b2080c50a8c8c8407347403781d90e3e065cb7792490e3652c441f88370406177c71d85430c72167c11884f50bb615ac71c8e3509de38da101c06f03b21c7c2a887fd1a3a096438d94b1019620fc50a8e6b08d2058c5f08203116226ecac894ff03d21f7470d4d1d80de07642a8835d142a36d22a8c19703fa076439e929b00de032c68e854317062c0c58e8551238e310c4818905114a22c471243e385f20f8c1794d3d909a212c63191c49a3b065c0ec806f142a2eea3c0c2f9067602ec3c04d11884a3472645ca1503b131b66318b1893332c6463181b9831e06e44cc4b19a25a25c40744a498ede215412f840b2d0e3ebcb28497180a2026c68f41d9832e07640378d1083b301bc0cb81d9160a40740cb830312e201bc5828a4904b22bdc10f885513d72c644f58e4e9493065c1818af712e209640378b05135f21745244971832e0c0c94d8b9315ee2f043b789710e5e1e0c4d74a5b87764afa4d7d3eb08ba2de24b8c76f0f7a26bc483964b16f122be21289d683b3065c0378af703b225c418180cb16a649640b18a5b160a0964065883f106e207c40d85df0bf61d9c7278e6103a2579c457894d0b12167ca934b53881e21846bb4a5b832e01bc57b830312e22c1442e825914935b1c4f5cb371cb125c60cb806f15ee2c1494d80cb23520c0c6ec819b12e22df459b8a4892e3096c1288b12913b269476c41d9832e2bdc0ec80cb06065b6c10f8855081e35dc71e421f9cde0d746ef411382262df20ecc19715ee) (ReplayFast.packedGroup 6 0x35cc5de876f16ae2e7c7b6802701ae20fc1a1833f050a075c1278255163a54040ee8441293e22b6387971d0c05075e22e968712062414472890903ae0f123fec1971ae63db43fe958701211ff613187fd17662d8c7808ba48ffb098c5d5889e8f5b1ff43d695308373033404886df0371227e42f8c3703ed06de0c7818d05161b4c4eb81b71a3d1dae1ae81ff2626373a379c6170c5b1f743794557814a0bda0d4c2031b72080c63a843508da588cb1687f8812303342d58197106e033457b802701ae20fc582885f20c2098404881a90aae099440d881f067e31143b385df017e18b40c8818f12de2ee403789a907f207da2abc19715ee41840488b05113e49642ab81cf08a23ddc3b5489f86ba0dd46418d9718e6073c7bb8dc48f5b0a2c19e41a9960a098410f81a90aae114c3ee81c90ed75b1c72740bf909a212c37c83131a5a02fc12646f388e61e4c1fc837f106223c447c86a587b210de1128436835309841ae837508ba365c3ee81c91b890246066819713da035c01389bf0de61dac1a1833f05120a2c18281a918f620fc41b881b109a212c3ac8441046208f40f08699005e0244a8c41a981ae009c4df8197106e03344f686f30ed60cfc18283430512062c37c828b107e206ca1582e90f5a110411e81e1005e01ec35281a88f5b20dc41f8ef88de720fc425884504ca0774b22821308820c140b8816f2b56062c37996488ed7065c066906113da035c01388450f5a1dacac58641067e1ff61c589bf069a38123b5c19715ee2c1410f876b04c201bc1fc93188f5b065c57b8b0520c2087c3b5826107e24c623b5c35d06ea102ca3c8c72843f087c1ba8e6e8de701d4084888d14820e52321c83f106e206cb1d875918f5145e3ee861110b618b44b5896d12ee5a144d08907101e1eb43a641c98eda03ee2f69626819b033450a80fa8337114c70840fb81ae066c066871f004e065c41f8845039213d499f8343067e31ec14487592c7634b487a802502f2084c1198cbb07d607b4a2a80fb0ffa145c1ae8e3b1c662d046f34517a17a33d207dd29b2b0e2e5428b8b8301f62d8228bcb911cea03ec2238b5e8a271dbc379964a8393065c0f68517039238ec1ae8db48393145c066871f0a2642f429581c88a27145c3fe840f0a26145c3fe86431c82384422989511c69190e12c90a712ee241c20a89d28a2f144c0668197172a561c5bc929b191e2e42289c0d70336009c4df80cd0e3e1c7438d8197107e0774b22844109ea1c3c91680b12e3a145c3b58643177e27e42898bff18051dae584929b15f62c045818b070ede5d6a28bc0cd2b0e1dac3fe889f1c76103c12c883f0336033406b96450e361c7401384f503ba1104916834305120c144df8845214e3bf44b789a91c82379c3b7851717ba07dc247859d1531227e20780d7004e066c27a81dd107e110405889bf032e0d7444f8bff08ba144c73a856a913f035c01389bf22e629b428b476b819a561c0cb80d70336009c41f81dd08822e5494d837d137e2e4412e90a712de23b48268b791cea11744f8851716d5066e0cb819b03db2bf40f68c028353208c335419b819a06a436f873d0a4e285438f876b03361ff444f8c8706ba31c4633922e913f227c71d8163081e096441f883710be26cc08c881f0bbe271a44fc35d08b639d46da419b8ed6033406b81a9142a009c4df883f106e10b427a933f103e177c3fe88232a621e0420781630f7a2a7c54d885f0335208e41b883f103e1d64af686048f7b103c808476b819a1b7c39e8527142a065c5ca876b0f7a2c7458988b11ce91ef65bc845b1cea2e423b5c19701ae009c0668a150dbe1cf4293929b172a26fc3b58b1d139e3bf428b8b0e8ed706a40668a15032e2e5441b883f103e177c3b589e9022227723b5c0d7032e009c94d89bf0a2605dc3b5478194320d7450b476b82c64a1422d8b788de73ebc3de458f9f5e3b6228bc0cd0e3a1c6c01380d7108a0d0c19f851305120a2c1828ec88a27033438e871b004e035c1a1833f05120a2c182914d0cd51446a7a923f023247d227ac28b068506a60668a15035111b65d08dc106ba392221ac43517850f2638888450b3a128c3dd89332b2d0f1e42f8a4f12d624bc289896f135225643088793197a25ec3dd86950de61dac3b9911a84e314ac73f41d9a92659520d4c19703b206a4608819703b206a45fa82211c760d745f48c70835320fc0cb80cd0e3e076438881a910be09c432183c7180a2f1c07c852b0ede22b43fc9675180225ac605892f03d21444273959080d701ac15143c788160d745518bc517da241429589730ff109c60cb80cd0e3e07640d48271190e033438f819703b206a42078197019a1c7c0ec81a91e4209c41e3885f26ed0f1e7258c930a562c8c729427198ee29920d4cf21177e31d421a82712c8206a484442718be221642348163081213bc08e8cca83b307645c18bbb16062ef458e8369174d076694d8f2103b22c4c5c49479170d07665908867090624144b98b95172e076458a42219cd60d746ed41ff9bea0d746c440cd804e065c06b884d1096033457b830320c208841388b0504d2533c300821b288a0864a3781fe84e30964622840f04e248ac71e840f04b2311491596d884e3096462290a712de23943fb81eb062a20fc21681dd08820df413891eb081e1dd40b483c9050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11342318c80816338bc2258cb6813758fc75140918512026c17c402781222854048871b01ae009c4df80cd107e211405880f70832063cac5864101f643640918cb9004a5de499f41238ca626fc328828b1c0a0cf207bc1a901ee0f8c07d81971c760fe43c9835d04be21846ca84470906240c4d4902f1b8503de0d480910e3e31dc07d81a9032e03dc1fc80d7004e033404881b11bcd03de06b80cd004e26fc04880fb0352065c09180b1036203dc0c88d7481ef217c13082b30c5e25bc0dc847701ee379c42f82610c5e25bc4b586110e3e1c9c38881c7031206dc44341c7952e2a541e38e44836f23b4388879307b225ec2188a7f036e385a0dcca571b4635fc0dbc8272a6106c613081230e3e0d7420590b5036206446e9820118cd06c642f8d6f0c5e111c4b78d911afa209c5294123836e048a0cbc1a901f602c4048871f106e03340cb82031b7211b4b1182610372387c6d48df308e60dfc0e381b11cb61e540c488ab12120fc447783dd05321b7c2ab41b1819a36a40cb80910e3e11b44f780d7004e26fc0c881232a62075c4b58629107e20dc0d841d7907e1c44422892f2b2e128c2ce8757267d071e0e781d5192252b473141b99b0e48320d4c0fb032e3db46b981a917062d5c5b28b7110c21e4c1bf8447174e1dd43dd879310c226941ed88eb11e60d141ec8225086506a60cb8b791ae6065c0668f6d01f6024401380d72b0e06a46e98201116106a60c88be682471c7438d828b0da60cf46f08313017e007c0e38d1e81f7009c04880d7016213d4321883f267e208c3c240b181221c6c06b8027137e03340cb8711108a06e405881a921b20d0c142828b02461064446958b1b2632e4170837d2926339439e85a70a4e03ec0eb855104421dbc73b81fb08161ebc70d8e5708e6114c3ee861512f620c447188f9079621ec0ad950b1919075e38f883f0e221844130885f03ae39043b78e7703f61ebc317896b125e5a146c58e1308ee59ec1b384e703ce17720ebc35d0816075c3b781fba3fa046492241d78816075a07dc203086a12dc13080fb06ba387c3ee8e510bda1ddcb1340fb84c212dc6cc87dd1b8e45b407d4123835202c4048871f032e1c4409182030aa208841f1879307f2181c70d8e4708a61bca091c1a9016202443888261024607ec0ff876f04e20fe41e442718ede09c41e4cde31bd6114c3ee80fa84e3217c3088f0107ae38520ffc85f04c21c7c0ff8271141e1e4c7838e5283f71c7c1ae840b18ee46e40ebd1af1b35048e13080910e3e065c6dc8435096e21640918e1f1ca21f742f687772c42203a0d4c0b101221c7c0668027032e035c422842d03521064ac5864103ae27bc2d3856b107e1c44308885f07922a645498a9b154a295c3c887db03f611dca6c43c986ba29b45248a5e83af0e2c4df87ac835302c40dc80910352075c11083e308ea1e4c1fc84370c0e3694ac3871f1c8e1dbc2a883c9293e1c7c72386170aa220fc3888ed9134a25ec3ed95ed1cbd181e12f858f8b1e5a1a21bc1d71c7602c40eb88af0351075e06685a7035202c4048871f01ae009c4df81d7086e31dc13086071bda1e4c1fc885f1799181e3b78261113e145e1fc8de6886f02c4048871f18ee02c40d4840b06ba035c01389bf0122075c130876f113e36c20ebce410e3e09c41ae876b14da13d4a9841a9816206e4048871f032e080c6dc843508da588c13081a90246075ca4f81b9032e080c06b80910e3e02c46dc843508da588c13081d713de1c7438d8027137e213441f884b09ea0d0c220866b051208c411e81dd03d21d5c63a86990c0e253c72841d78e2221142ce84a31ca217b434741a98162024438f9623032e10d41018db9107e048c6d48e5b1be611dc0c481d72b6202c40cb8203086a024438f8db90246396cb118da908ee37cc0c481d70352033413280910e3e035c013883f067e22b4a8041a99b52065c101843510b2184438f8db9107e1c4463a81a90ff2139c4b585dd2c5e29ba0ebc2610c2207340ee88b518ea25dc3fc41239b0e46e2058c0910e3e0334013819701ae1c4442280b103ae1064ac5837d0b4e35cc1a18285086e2e7c2a88bbd17062dc45d7861708e2102c22e876f0fba1e4409144378122033442281d7111a035c01380b106860b8439e85271ae61064ac585a706fa065c21b871f16f220fc38882630ede102c22e975b113e1d345d68b5517362dbc47f80ff0fba145c2ef960a886f217c5c4840b2b0e2dda100c265017e0cfa0ebc0b1032e1c440eb820117122e0c5b68b6110aa18441ebc4530c5908060cb80b103ae024438f871110c208045cf8bbd16ca2dc430b845d0c5908060cb80b103ae3db40489587191d075e7b68203086a2d6c5c384b716ea2da43a687dd06fe23fc479843707ad02c6048871d0e36035c01389bf019a065c4228d7303ae1064ac5838b09ea02c44ee866a816313d433580b117fe27c20ebcd73037202440cb8f6d03ae08045c18b4f2b0e2d843c9871f16f62e243b788550792527c41f87fc8403075c0cb8f6d1ae606e404888d5177a2d5cac38b650f261dbc38f8b9f10c20f24a4f845d107e11040ee81e9163a2ed41008ba691ab065c04881b91ae63db40eb871f2b0e098c4308ee9107e2d745b58ba30f262eac1e4949f0ffb2cbc57941d7832e2de40cb87fd175e2d940c480910e3e) (ReplayFast.packedGroup 6 0x1a4c24b890b122221e448b894312ce12b42788559018a450489d91452dfa0302349c37300e6017434280a90c2e18542bf85850af21dac4858879095a285c34991408ed717e4a6b90231f62407c01f81c303ae3dba1b9c373018201240e186d9014d030605486850c2e18440608fb128fe19264868939037b1cc429840c58c26184453f40c181521cc43b540a986e619b43248045152a17e44858915122e231c43c9189152e02a41e08fec81533c2c32a86530c2e184c3078049029a00bc05484f322d602f406280c701823e9484681b3037a0acc0534a978c2e185402e8073152d2a562bc8a9a8c932a548d34373821a0dcc02e80730c912a5e256914e8c93185c30a86110c9214cc49b8879095a285e8a5868520250dce08686510c2e18543088a9d0b0a15e41b986490a6624dc49c8879121a535c0008a17095a1a148098fb124d2407a1b9c10d0cda185c3088a9706e6126a54ec10d0cda2a4a54dc49d2a6e156254cd19b1f4a45ac82f91888ab3184c30a87470ab12a5e0228a17152b1a148164a938c2e184429989af092d285e021803f0caa194c3078f091f3e3f9c0948125234e1bcca52946f0e62421cac9831d1ab517d63a38efb0caa194c30986150abe04ec09f8fcb009e084401780e902ea06340df85928a0b184c30a87470aea17d428285588beb184c30888030aea17d224fc6130c2a15e43a38a17093d1a4e1e08fd1029a1a4a53fc8030be929be2bf8585228a3f44524c1c303ad285ea9b855893df046c4f7436d86da285a278c6170c261bac2784a179492285c8d6436d949246b449b887914ca45541b684bf226d293e0428891128129265278f630c2e1844524891b127629b609085329493293c7b1836d226e185c30a8a48949f0db489b8a4f09b646b2527ca4f126e21e41b6913714ca130c8aa4a658c2e18548314a4f942e138c8d64a178c22185c532436d86da3fcc0218a170c2e1854308890b121a21e449c85310e6a46b426584e3149d29a605684f2949313045244a658e6a14c21b6c36d226e015c30b86112366550c34191ad0e5a14c449b88790c2a136425f8f632d3e455252bc14d005d294e20a90d0949f3d8c524d1551433019425649c7918e07ca324c6170c2217e41b9c9af0a650db632490330cfe185c30885f90ed6243449c853306da0dcc61448c38a6e24ec461476b8c2e18444e346498c2e184c30a861104fa015450c8fab0c9246b43398a491ec61cd42988937127221e448b8943121a126c001800528d613cc8aa916f091e01cc05e802f029a052c8c890bf0ea2157a324ca191f561dac3248a491ec51dae30b8611062a0cdc84991b30dda1cc433c87090ed614c250cc11d007e2862524c0390242286630b86110a6624e44868a17a9ae46ca27bc6eb09ed283e33f970093df00cc042405980b21a2ca3049ebaad21934abd49e988f61e6c42849e7818e5c9a4eec0192d29275ea1882b093ab27541e083ab2501275693183ad25c5274e4e98ad70eea2bc24e9c7770ede2b523adc75f0eb621424e4ce8b0ede3a22464c6971191271e2fc89af0a6126ee46d8894855f1a8c15749af9276243a4ccc7550ea621424b8c6890f0d25463ed85e71015251e42c85ed0eee1f74b128626883b1074abf46d58d961b543f1493390d22062484c70b2b9a034a47fc1050e2e1504abc48fb819640c2478c5670bb923be4778cdb16660d746794113a662044a477c8ef06ea0d7c59248ef99aa0d8459445b588aa4ffc2da48ed8eee179c9f248e98bce153ca1148d5831e072a22ac455281522ce2f3876d280d22c641f88330e7522be36386d10fc522b6065833e8da7063c21546c98d921b4c3f14009801203d2455c0650e5e19bc16c8abc910f312c67b845719d102c60588bca90f717844e442c58df20b1212fc67f04bd075e10881d68aa3217c2a848318fce40e2413c7192b2d208e33d89468ffb1f9c87d47f98f4a3fa23d7c6172eed100e21687af080638fa3d7c3fb082637f2201c4031bcd1eb602195a286e30dc41af8cd68ed724e44c7472984de18e2379c12b0e791a3e271873c8c8704ac1a1462d9aa235642948d5a8c0f3134675844b19d9155e56e8ae30a9e2b4a27ec6f709f913d66288d3e896f0d5c6db4483907e21142ce823b0bb111b66c78da1089631ba22ad4250af64b321f1c3e319fd10de2a38132879724e44c7870a85770aec1e582d305724d0221ac6f9067d10ceb2a85b088630594459442d9a0233b41ff8ce287c733f42948cf887bb097459a43db816a5b721ebc57f0ae6484a15dd1e523b60aec90a43cba6360b1c96a43c9850209f419d43c78db61cf21b3c34504010c7e0c59532858b1a9c39242938faa1392138d287252215e494542618826100c693420384c2080c8ee91d5058a475a101c20305a20adc8f34203840647e2130c26105b60b0c16792d684c3098496882c725e1098616982b9265d097e33c8673263d088633a867b0cfe5022101c2bb23c10806163872883ff07fc2c2857b277507fe9ce857d272907ee0fd91cb239a15e48e941fb83f616142bd921283f748242be920483af013c14941c780325c1a0dcc35119b102264c28039011106de3b192bc8363179474141a9880a06020cbc4551c21064696085792551048e33f8c2881f709fc13e82f481ef0c7c57f40cd8466090c09840b18162)) (q (ReplayFast.packedGroup 6 0x1362cf80c106da000c018804d00ba172406285850af23f748c281d7037909ce0829232837b3e542488611156206f429382fd0966138c13942fd8c2253542718f4a83af08442d38176818b1844742405d8b3e0db402e81d706da000c01885c9018a0f2c026849109f60bf21e5d55d09ae46142be8fe685fb12cc2d2803100060db430b86130c2a149c89591212226138c3a3857d1e6e3f2c03284ad1242247444888810abe05148508283037a167412181950a46013c9ac8f87056627ba139c0cd0b39075e062804d0062000c1b685a70b4a01742e685cb0b92124441486150c2212ccb2a887f048616743ce87a12a3a19ac00d827305062ba44e58a0914c229dc25084450ee21da43e2907522262a1414f949d05fa3fea062c5c90b3e03120dec69f0f3a19aa062c5a50c2e1844756803106da088c11688291daa169c2598c2f2caa380439b8405135a269445388eb03560eb41ec404d809a13e4060c05d06d901ce20a8e4680bb185c3088e790bf616847398e7f0eda39f2026c59f0c26184474b403181820174039836d009a00c43098615018a3e1c0de91190c9224dc4a181d722421d1c2ac855f0afa04ecb528fca83af166429941bd8e5a13c2062c0c100e60db402680310e5a19c430b86110a6224e449f898f1312133479b89650c7e1a4c38440c1897e01ca02ec073097e0db40268031224a0db402680310a0a4484401872d0ce2000c30b861100ba14c43b1893d127224fc8508967131e26241d580c50e161c148068583062a18fc7e586bf00aa0acc078407386da01340188671000603048898073078606f480940c1809a1cb430b861114ca246c49d853080e7557491083c3018100c639686710c9213c449b893910f22434532947f092e535c4c2857f0af200c401f85f50796125c2bc898503ae127c05e8491092e15fc4c2947f0b3214cc2798fe11ea209f40a68073005d14ce30986150b923a320ebc579228229bc79e41bf8c26185476141b589d2147429180bd021200ba060cf6907823dba026c0c100060f0c910804d205a14cc7d2811b1eb903061b686710c26185489881b5007e030454a849b22d64624485862510f2466c53285c9229e166474641b5a2620db433881b50af22a542ac8039128a3d7448c8a65099a453a0dacfa51e1619c430791890c4a466c3b585851fda013c10881d7033a07140e181bf036a439c7ae80b705b603a408680888c4b19c42ef857f0d1a125a060c03f0de203022facf8d099a3c3a1e5cf9122be456c7a18a491fa9003e30b86130c2a184476d84b31d75000e001868b06da003c1e585f489e3185c30884f10a6214de49c892487971cb430b861109b2189478d8121079614da312c72d065218941de8f308c4b185c3088121118607ca2fac68b205a0ef488445338c2a136425f8f5d229e00dc1698624879724dc43c8a65097e404a0dec6170c221cb41998531127224fc4c789890e121c2c31f876f0d75003e0018683234e149c39e86110e621854748859f1d39000e1e5800306da185c3089131001e14cc49b81bc8a67193c48b894309e2446405e905f2962140c89085cd0be9003e0018f8700060db40078685201a0ef4878400f800644c41b686110c2e04742998937122e13c488c89411136250c43c83cb0c9e184c30a912b14ca444c2668f3712d200cc83a80c70d6644843a3855f001e0344349c33521e10f2e001836d0d2644ac8988685201a449440186170c221cc419483cb0a611a4e001869306d91dae30883730b3e3a12349c651224a44c402ec6170c221cb42828531224224dc49e887912ce299406291130b0649a47e5400386da19b402e80030d26010c3b5857f092e242c34689430ab11dae328866d23363f843248937127221e44868a65092e45142bc926923011a4e3368a9509361a36485890d10f224e45328649233646248a7857f0b320dca324c6170c221cb429844f38bf2125c2bf902286e71854740400380ba0db4328866d0c2e1844001803f152a126c485890d10f2245c49c8a65018214c43969189229e45ac2e485990ad1000e1b6866d000615e42ac88811222125a001c36d00ba0dcc2ef86170c2a18440018a650c921614a3f890d127214c43969189229e166474040038c9e19b430b86130c22246c43c893b124e242c298849b0e5a000c2798a988c93194430b86110c9214c439691891fda49a48a746498ca2193c33686170c2624dc49c8917121a1bbc24d800309e61a4c324915b24d244ea324c64f20be450424fc4cd1e950dce328866d0c2e18447d2872d0a6224dc49c8879121a2994a3f84970af21a32060c6170c2629a202ec36d0ca2017406086850c92242c1b989170ed63d7478d84f1008a127c7a18f4b0b92544c1e08f148ed7243449c86170c2229b2349cfd520be3f72346cf951ed249a47c646498cda26147ae8f1b008a535a1b9c91112ce0dcc7ae8f510afe03121b9c90b10f2194433686170c2a00e454a83730afe16148c08fe124d228648a243738cda0dca060c66d1eae03048cb857f06e7048454940c18cda00e454a91850ca202a4a898fe70b0a0302054c5c922ca2614485891709e2469a02ec36d0cda02a402e868d00960dcc2c285791fce46140e1969a86e7185c3088649092d030630986150c223b0c2cf8ecc80bb02a4328866d0c2e18541b9805d00e6) (q (ReplayFast.packedGroup 6 0x184429384831db612cc2d38523187604147fe81211769120e1b9800510da125a1b9c00506e6184c30a86111db621c476e43738b3e001400186130c221f247724181800a20dc41a80030ece149c3ac875703020dcc438886d018a20d44178613044620a430a8edf1caa3b7424196f90c2a184c72a83f1095a0ffcac58e028907184c30a8463089a32c4a1a8e2a86e718440c086130a4e001441a883700061d5c30a80c51db5060617e80050a4e20cc41b80030eae06042ec823d0a46185430884b31d1d0bf6002800310e221b43c14181800a000c40b818105fa1f2443a42fd90de1e0a0c0c6330009031625980318062148a002c181000a03120c0c59f06e60016293800505fa127caba8483093e0bf40c08005094212ac2fd85ab095912ae293800505fa18e413684aa895b184c30a8e55082a30d2255c22d1052185471b92bb1831128624f82fd2b760bf40c08005105e184c111822d105218542d592531869127e0c0849780061ea43c144838c2a326220bc7550eae191217ec6110c2a0bf21ecc1e90fe611020c0c6150302184417ec0051d1d06060028180837b102427741818c2a16a474940a988c607f2002c0050152167c30986110b4a3b92054c5270c2220a411682230c2620bc00180a9000a167c2598181020a2ed42d380030ece20bc3098223045a20a43088c3b037a381c20281211ff906f63d487c12ca906063b386870d0213942d3807d030230ea002c59f037a149c05483d9000a147427c84910f421e643d282490c1e000c4cc81050c22169c17e8ab10cd50bf60018767105e088c11688290c22149c34386810e721394b1c807d1bf20bf460e4005907a166c00243d98492090c307852710a212cc2ce85d10a390f2e4c69702837b169442280a90486146c2ce856300061d5c2498109020e04142cf871f0e421c8c001882f044608b441486110a4e58e409cc5a70ece2ac460e866b005e1a1c34084e500fa02747fe841719f902a60018767105e20b4111822d1052184429381bd0152167c2d385a50966147c43f8523092213e427d8ab1183a3a7c09c87570cd61a1c34084e500fa06062078ffc82732ac442284912caa120c2ce8df90bbe17341198195080a06043dd815b02ca269c64e89a10e263a84405813901ca084a1b6c23304250bf62028ffc83fb17ccb0881fc837f059452941bd8e4612e429140a98c261844293859f0b4a12cc43f85231ba23b8c1ad80271a1d003e0f1802e800b08f428c85dc8007185c30986150c22149c00281bf00063b6c75d8dd1001e166428e871f1dc60d7c72f400f8a4e00140df86170c2618440018ebb0c2a3b6c007804d8a3a147c422803184861672001c00500620db4293804d00060bf428e851f107e08f42ee4003809a001429380a90a3a013424981bf000618441e58561156213a2054c1bd00620db426584bf099a44ac7ab867d0afe02a48cb43cb8c2a184474741d78a3a147c41f960c809b06f40df836d0c2e18543088eb5009a3afc3b685a51d7901ce0f49594809b06fc0188005037a184430b87fd194e185475a85a70c2a184430b8eb5185605942d28ebd00e601320dec1bf000a000c29381d70c2e184c3088ead159e3b3456884b3037a433c2b084e883af06fc30a86111d8906fe2d4859f00620db430986150a4e16ac0eb8edd037e30d43b68edf2aea32c40b2804d082a39520ebc59f000a0db430a8527079621b40eb43cb9d263a543b68e8083af17ec7338830837b14742908599097208f42ee81b58fd61fbc3354005837a167c00240c19c9a3a8a002c00500620db430880c1232e06d4895857f1d0906d600280310182465c001836d0c223a14aa1858300ae3f9a060c4d7000612440de8611000a0db429381d7036a0f2c30b86111cf2184c74b84fb156206f4002849100060db430785270b32158c2e985611d0a13a4060857f0a463f847828f99046a0414a6a95f91ea106d630b86111cf2184c74b8ab107b216642b185611d0a06d4060857f009e3f821ecc61107973a142bc857f2301075e1b68005224a1844878880710423a820dec6150c223a3c002803106da18542d485ab1c6e0dcc7498c19082a01342c180c109ae465a09dc6150c22185c2d48eb4818316142c19124809b20bc111822d1052292a006c1050a450016026803100060db429381bd000a17241e586df05fa003438b86150c2203046e58baf06b23432060c5fb0181003630b86150c223ad42d485fb1d523adc3b68eb8800b149c1b68003006206f42e483cb09c6135c17e86170c2a00148908f4b228200e403284ad10f2242ca6b9188800b149c1b68031037a172417e80030796138c26b85cb009a184c30786150e8e075c1ec8921123a224444085590abe15e42be8005001a04ec77d8f371f9604840418085033a125c36586910c6616c224bc2b309c63cdc37184970faa412416190c8892f1b8c15685af2d41075e88981d71e790f6630b8615095612b431d800100ca2a5479b43cb85fa185c30a914b230a0f2c26c912b0cfa15e454a855900020f621e5d18505fa452c30b861509ca3d5c1e580650ab20f66b6684ac85fb12fc26684cb1eae44ac8c281d7807219f454a41bd809a0db430986150c223b6c0df85a90eea3b72060c6151d021ddc74a404d86da013430986110b3e169476687751dc9017620294811c0d) (ReplayFast.packedGroup 6 0xaa413b8237047e11ec7e48213007604f40fa97211126226c43b8995053a1c241af8c78844744bc33b866f226a44a4b55909f0e56051623c96e7222e44bc10a8f85070212240f38315055209dc79a8f0d00c65c84449891710ee13dc0a2813d0b66447cb488fc8842b079c19b900b21de032c81f41e788f244bc0f38fb51f0a0854113822321dd089e89781e71f6a3e14197847b1a4e11e4698830d0cbe0c2c012839906fe427a111c32f06be0d74699844b089a242210ad12f03ce3ed47c2832f1a31079e897907302da0c7487784791a2a345c421883b089a10bc692909f2d56206a0dfc2a905d20bac79a8215225106ce1e890c68347133c888419f88fa431a0b6d439055104eea3780490d3205e410381b2821f325c74585f11d09029e0df816d1ea604ec07a810f0a4e212c41c86190c3e1d0439a80a701463bfc5db8b04814f068c087813b01ea1cd442588390a4e1d040df816d1ea6029c812861f297e19343278bef0b8e451c0cf9160837f043c09d80f50e6a212c41c85270e82029c8128287108208e412081a3066e4404221821722fd068e087813b01ea1cd442588390a4e1d0412582391f3604d4b6f416d814e409409d8011006a088c07a807f021e0b6409080851122262c4b2919c827704ec2718f528277068c087816d1f36047409d9127007e06fc48a889b092e0cac88041bf8276449c0b68f9b007e029c8128685130a126433e91a32e9a53340df41a38496043c293816d047204d47cd811d0276449c0539025048e211c15982e105d60bb41f690df1ea6088c616867d23461f2c7b6416da33a043c05390250276449c2718f530242088c342867902da1cc4716890f0566233ca5f80a7204a0c5419b9703210505b609d91270cf2029c81289850e563d4a09dc10f0a4e212c1258839047204ec2528f9b233a04d439f811d0e622e4a09dd161233a13048a3810f0a4e212c41c861f0e7e413a087d1770276029c81284dd00221344893822d0af6043c8d1413ba2ee2b348bb84d1224e137407a8673014e409400880430936242c09d8485044605b48b0977d094a420c7cd818184f202ac43b416d844645dc268912709ba03d433980a7204a0044021849b121a21f4485946300fe05b400482c705424cf4616416d8446243443e8911132e2454450890b128621e42689127014e409426e8011008604ec07a807f0ce63c0c30c861d234606040f383ad02da42c40ce81a32eda460c2ae855b0b7a16fc2d884c50f52451c35d8779095e215c3d741e789ba03d405390250022088c48a889109a2449c02181631f9d07061fb806e837f3f8c2bd9182821f5d348c140f7823222aa053c1c101ea19d424080f7014e1cd48bb40a78382120407a810f014e449c0df86190c3e13542a58f53021a088c99a41c1814e135c893410f814e449c087867509ae03d2087c727014e449c0df810f01ee03d4269917703823d4c01b822325be231444781210109070605391270e4e043c1b980f781ee029c89384a522c206fc03f86bf1306262c43c88c725be07cc0008f530986451c4b0850909a245da087c481014e449c26d82cb1ea5029e0df867f014e3d4c1658c28814f19fc02281bf014e12046f240a789c2133c8a3867f008a06fc8bb80a7021a07048b08509093630a448682b305920ad449c90df20b214d403886a30e4e5c44a57810e8383129407b40a78c3e03dc30d80a7297a4582053d177099e451c07b80470cfe01140df8509093630a448582b310f2267c82c80710d46029c16490df03825c440f38fe281ef3e6c01e81bf044e120407b8f5309c245dc24191270cfe0bf424e89151136047424bc0d10e9602b4841977d22c1120e07b8f53044e136c240422781ee3d4c7cd8227224e130c8a3919d1046230443e84db01ea24b426a917686e7136c07a422781ee3d4c7cd803d037e19fc96f88c51226089c17ec22d23465d348c1857b09c6001a116c5850af237247f142278fbe467208fd605130903de7cd803d037e0b2c08c80f722c202b40688223023d03debbe908301ee19ec8ce42238c3a187c0318065094d079e1d490b0837f0c94880413b827e04f409d41818e921d1c09dd0b12eda460a09cc3f906fe1e4c3ee889d11d623cc35240c58bce26da054d63b03ba540410b804f2ed101764ae8952806305a412e81aa800b099c07182188007185c00180050c2600c430a859f1d65000e05480c500620014001852700ba55d440081df082e20cc2ed877f0c9e52c43ff405d815203142938031000a000c3b3882f0c2e088c116882900ba21b431c826d192a30547398e33037e39f202ec031000a000c3b3882d0c2e089c11188290c2a0172062c031000a168409d40a9806200140018767105a185c1138223105218542fe85fb00bb167c2d58eb9194a3aa461380a91c89003e0f3800e8063001430b86111cf1001600180050f920bf40c088370c2a18442938e8f00ba1664291810500621dfc4358b048063001441b85270c2a184417e8e8f00ba166429181090062147427d84f90ac6000c3e48e9f156606044178223045a20a4326813880bb184417e85270006001441a88370f92185474785a7018a16c2018c4830a4e00141b984970c26184430a8edb07e220dc41a84b30b4e00c461d81b700b9125e1b98005106e000c3b3882f0c26088c11688290c2a)))) (q (q (ReplayFast.packedGroup 6 0x2732382c5e3155d1bc608285248d9711dc53146c595c201cc54346c3805a008c014801d06c11aee3cd83e887971eaca3683ca86eb0dd41b846b380e6182a33dc0370cf65b9496f46a5823202b433c811e8d371c5452c406b8d3601aa349c83d10351a36357873a8d0729f4b2a8ade8bcb123c24885e486e300b40118029003a0dc2334c48f0922173232ec313067d179629e85648a7f123c248871f0a7e14722e9c5d30bca289232ac0a309c919262fd85ea895b435426f9232875312b41d44645916e579a31dca792caa2b6a242caad090a189eb2a8a708c4b217c313460f84ba2d222fec5fd15d6218c57745fd90ba217c57345e595da179457245eb8922124cb9745d38ba617ac2f88ae08ba7288c2f18a208b6b16d42f985f115a116d650f85ed144512de92b811924310dbe2fe81de8367123424784e50b5e06ca127c02d003a05e43d481df0e4e00a4246801d091e124c10d824f05661b741b785d32422501c2da86710d86260c4c59463118e183c1f887c70b3a13942a380eb15220c540f98e2705ba0cdc93888210ec21a5c0318f3f054620fc1ae964513ca27c44f184b713b5183e36e85f590de1f5c42287608ba721bc33286530ec220fc40f878686df08ec119821685770aec1b7835713b10aee4e8835d1451093e43786650ca60aec10b824f0ba61e1c3e5881f107e1cea2e9c493091a194c00e82951c4e21bc332802d091e4844a0385d3072a1e6c36d84e50b6a1f5c29382d307e22a4451b83bd1add0aee332802d03ba0e5c15d85d28b8f151c36d84e485770774329801d052a00b43e787cb0b8e19a415d8a2f145628dc51689f307fa111c6bd45d389261234329801d052a389c25694068ba350842bd92c68b9b1c7c28e45cb8f02273a0efc1df2c3d172624784930306061453a96551591171e11d81dd2ef2067a147c8690e7a0a3c39d416d8c9a1964362816c8b7f1f6c46888550eda256c9ad458b8b1633f22dec2652c9116ee22681c88b374edc98b83af27b5165e2cb83bd0751165e2cb926d074e49722cbc3a5077e4ba227dc9af0a690d6627d8d9d06b22de22afc55f1655162e626905d1a0507960f28f5e842b275410a456388120fdc670456183061014b29455f99da0d7466b4559816e471221dc3e5087505ae656816b179d146eaed8267049a04d406c945a84bf146c1fb85588443088412f930b0cde4c222aec77b0efa19aa2adc55b0e6a3bd22add3f70e6250222acc3f3181d14ce2348e208a6350dc72e451b97fa10246f8451997e62e4a180c31d0601141601f849a86030d14376859700160c0227cc2e92d1d07060e0830289ef268c27c84f689f70dbc1ab8b5089f30d641ab8b8489ef2d641b78da689e70414080850089e319cc34b8c1a815f02bc1a144ef866e192a0dfc673023a06fa17ec32b05f91386264873c89b7041438f85410a41133e1928c0684eb1e9413a44c38b761bba10ac215261912e6259853d0019111618387f1088912de229837f294623dcb0e40f7806603da256c3ab077a0f0493f43a9895a0ea41dd936e895b4a8c1d1928289574f942c293c6883b1e6c20e44a783b25202250c2d320290c8e1a28322893f321446e8c7c8933018c08c8c2c892f51a4818448984ce085a024c04914ad121623a81831169120e7ed82a88903556c2c5894b12d90e6621583ec8703217c5a242718a8e1cfa09cc453027107fe0ff827086ef27243bb8ea686e706dcb2a437195222a34017436193fa27ec017435b88161024610432f8a9e598a14ecc0307ee379a116c35f1bf5089e1138ced1b3a0d6c71e422786e212dc67f4215850a27549b883a92559079e33c86730cfa509a0dfcc0901a506ce32d86530dc5068e32e86550dc5064e23d819317f6067e3cd83ea82db54c439d4145855211e423d814520e605b40cf8f67213e06fc0d18f35057e06cc877842f1afa334c1e882eb218d06fe0cf8f67213e05140b69073225e11e4426883b22521cec3978d97085e43ba0d1c1a30367079c0a2833a8347068c0cf8f67213e05140b6907308f20bb4877842f19a5068e15482b5058208b20cfc145115a079a0a2c2151f0a067c08c8f35028a402c8778227213e0a741b04145842a3e140cf81191e6a0cbc0a284792dce445c89786eb03ce0c541548823044622fc397946322523e4c0d1419fa1de0cbc0a2821503ce0aa423d8343044e427c1b0819f19a210840d9419f83ce08541a18f85044e427c1b08381062a067c068829d1e19067e0f3821506860cbc0a2831511262254a3188db037e067c1bb4361874a3f22197c2a9057e0ad41608f35045b402c3959128828b0aa423d814506ae0a6c6f3414588f25b9c88b912f042a3e141c086eb03ce0c540a2836106ba046479a8223201643bc113909f045a264c44c82fd053a3f2217ec03b03ea0352116d12f042a3e140f3831508f25b9c88b86eb0446402c8778227213e08dc11f94d32d721c2c89a91290fee08b41768213110d088e33d96e51045051610a8f8508f25b9c88b81e7062a44bc0a2900b104600f461988c4828b11e4b739117225e08547c286eb03ce0c548778227213e088c78681452e4244d444d899529a5089eb5596b3226a0efc7e44223844643bc113829d845a0e9c89a422daaae0ba41cd90c6844f43bc23c96e7222e44bc10a8f8507021bac24481e7062a) (ReplayFast.packedGroup 6 0x26a42428682839f03142488493150201cc557404d839e013429d85e513d9073e0ea8aab0006031455b849109262b1c5418ac500e617b43128ac312de25ac4aa89a912b6073c3a587910a9e16541129528839f1e4c0e792ca83ab09b4026c48f0922124c0e4804d154d07265558ab708ae2aac00186650ca61dfc249941f036710e4a2040039556000c1a38ab708ae000c1b786650ca61dfc0e481d5092606cca1141d5818a124424985d30b6a1c8a0d9c52706de000c0ea86650ca61dfc13485090392031455b802d091a007424884930ae6501c0ba81b3150601cc12a41b3891e1234249940703861244334851d004e06ca0e4c6650ca61dfc016848d003a124c25b853f0ae60724a03453f805a007424994230b02072496244b7805a0074249857f0af216140e492c084d3123c24982690afe15e4a074269891e124c2ab400386de075429386650ca61dfc24784910926000c25b853f04d218e441b851d154e14242abd4110ae6504a29fcab300062aec25b81df03aa149c33286530efe2adc2478491092617b4a0994230a1209543348565009a155c285c52f13bd095612a854f1585000e21c800284ab2b1c562874b158209542d389fe8007075400185270cca194c3bf8ab7091e12442498abb0c062abc42a876d0fb614fc2a78aad2caa01342d18a71154e1b0c23a8793080a142c598453f8006149c55b848f0922124ca08918d0a122a9c29f804d0b562ad455686c30fe2255cb31436f818a1244249836f156e115c29386650ca61dfc246848f0922124c9f79401155e153c553804d15590d1e062849109261acc54041d58cca194c3bf8ab7091a12440ea845727e50756062849109260dbc33286530efe124c24884b728320d1c557854f03a90d1e33286530efe124425b8493283215cc301834684ab1e4c12a44b7956e115e3b68aba88730314248849306df01cc5404347891a124424993f1282e15e4a0d41fd89225054318941a839f0ffc1b841c98b5605d20a1d3c70af24f72074c1870685031655b81fd10aa1f74332865302861dfc239848f0926073c074836f15562abc3b6861303925954556879111d203144af88fd0c6218cc4d487f112fe1edc55a87110d5e1ce20e4caab03fa073c0748ab706de2abc538879303922ab42d185e710aa1b0c20292cb134e26848f4837081d303a450d41cf956e07f45558ab3039e0dc212ac40512e9073e3ee82630b75072632a805d018903a60f586650ca6050c3bf8ab7005a123400e8493039e03a430581fd0fba115c5578aab039222cc2df81750b462ab20fec143157503a607487dd06e210e41a3814315ae073c55b82550b5628420e7cabb0be62aaa074c439091e124424981cf01d21e2c41e88450bba175411e85df0a4a18c439f8143156e2aec5558aa7156a21543b686170d364d7a0e7c491092620cc31985d481d310e40a18473156e123c248849301d2587c2ee85df107e073c378834715762aac55388550eda185c40789a114b21c643ec89812caa1f220e7c1cf02862adc01680230052007455d8aab13be215422b876d04a607f42d5836081d310e40f586650ca6050c3bf8ab700520074118861101d2173c31c8abb1556277c2f9876d09be12da2e7c611047e186c2e7885106e2009c15d4611847e10e430d86110b9e1a3442847d982862adc55d8aab155a21543b6861513811a36346863113551a362a4868f18bd184611895630873050c3e087d9068e072655b8ab315762aac12b81c8828710e424981430e26286a242c40b06e110e60a185eb0bbe192455b8aab1566217c12b952b12da52cca2e44318c22123c24981a709090d1e225837083ab167c556414383aa2abc3f0814308e62adc5558543065f184c01680230052007455a87f10b56167c4ab8361065e2ab2136c539154d0756557814310da55d40ea863906e209b41a3425590c209521a3cab710c200b40118029003a2aac50d83610bd2112c12ac415086107560a19575155e2adc2ef868d15562ad450d853f154e296438c80ff06e207543f0861308e600b40118029003a123c249886104aa112c1a38aad2caa168c5388ed706c10d1e43081d50fc2184c2398791136e258c47e88f912fe0d1c21c47f190ba123c249869b12fe189e3c887930c4e2ab2346c7272865050e557814315660dc43f787e10c2621ac2398ab7091e124c555887b155a59543468a708fdf1784555468d8f261a323e2c71914c51a3642f944312de25ac4d4897b20a61c4434646558a9e41fa2fec48d091e19520a1c5fd08e62adc24784930f8a2aac5598ab50d362abc4ef887b0c2217843f094db02862ab23e4c79314e11f162f28aa70c2e17f42398ab7091e124c5558ab3156a1a6c557887b0bc214a43f08aad2076050eb2a896b028629c23e0c49109261774b8f85d48f5f123424993f50b0a507a3d5d2bf0af24a923d0c48f0922124c95992b70a124aba3cec25d1c851e6633989310d2a53e23c0c2630816227a378c48f09221bc23a4c74913991de61af89f68e9b1174205874c8d8b1244249897b2d0a1f6c3624771813e54ca209c41320b91dae51a8cb309be1c1a31dc48f09261e443c9863a8ed318543098ad88ec721cc2a4873e8e97123c2498a732caa2b023a4c5e513fd1c8e0398a888d07217c24784930f7607dc3c986828e43510c1b8471793f2)) (q (ReplayFast.packedGroup 6 0x5c4ad5966b01b204c2045c00304d6075c04580952b2657ba0ebc00302665524081959283ab204c41288108393000c04f831e835f110421e86fd0c9506a60828ff683130c741bc417b8f2e1ab20b2c0432a99020622e8ca2805b13dc47740298bba175c3f3860c8047117422d8cae803b34246278cf120ba342a001c189000600b400e81c90046177c2d485af02f206bc0408adb159200a40b481d4810306bc00e800302ca16bc01681790b52124c2488073031206a4246848f030a05ec5438ad102d207540eb81ff0faa139403e8371010206a4432832e83af02040d480030f9e1f2c946872d251d07560d48003091a124c95b92890f9e1eaa0bdc1af0006072401185af0bbe0624040802902f6554481d41af800616bc361417b803a000c0e480230b5e00b40bc85df031206a4246848f0052594c0bd95e282cb000c2d481c9031202040d48003005a0074249816515b62b842d78ad102f2282c0b4854f25164adc3ea87352585059601185df0392062404081a90006199401686530cc2123432d801d091e124c2d78179005205ec272807d02ca0dd45008555140e1d242a787a1275e1f3c3d7417b831206a40018653003a1f2c37087d5052a5a02014c081091e1244294852f0e9205ec01489e10aca2afa0bdcac10bca278a014c08110c606a412e818502d207e2011c1c90046062424984910baa20ccb0f82310c7217ac0ef848f03ae01cc0408665005a194c00e817b0f0e00a40d78529157e28744a78ac6835f19943298787003a00b40bd8ad115da253c51140298cca194c3c381a906e232146e993db15a21ddc57640238312000c332802d0ca6198432d801d004616a42d78179035e00a456d8ac90aaa2b642f08169257106be040850b156500a600e802d000616bc0bc85a9031206a4246848f00522b445008acb0fde05949d8807d052500a604081a90052153c5708a0710c605d2014c48d09264fd4a0e8581256d008e00185af091e06240d48003005a123400e849302f22aac01184e50f961f540ff40238312123c2488565000616a403e8081005a008c014801d15660d84553852902c9062600185a91566149c001802d004600a400e85af06c2020443181a903121e740b48aaa8313020412e903d12ee218c1148225045610c20bac185035d059604088630352569c4d981690b910206040818900061b840ba80230cb60ac40b2834705e505960ba800301020624011865b05620dc40b281d50f9e16a42d786e1091a123c17484e50a4e07f441f876083fb15ac0d48dd300064cfc3e08abb0c06118c38285cb049e2aaa0eac003068e06ca0c4c0030b5e16a45698ae713da28340ba8a7b03922b740c4800301021b840d485fd06e2149c43381af82d21e72040c1750352000c0408a33057629ec0e481fd0b522b745068ae7031209740d788a311d6599414d8a668103000c2d7807d146602040ea8ab4810300b40118029003a0d8404089de865f111c7aa4175956a05d415dc3710576073c001416582ca000a0bac37103fa123c24996550352000c1978a0d15ba096c0c2836f02ea2b9c43386e106ae17f21b7c32f13d90d5e2938e3115a50cbe1978003068f1b746e6432f80061b741b881fd091e124cb2a81d5065e0d5c52f818504b606a4001848d091e16a4272856b0a4e0d1c52e435780061b7424784932caa0d744f1818504b606a4001848d091e16a4272856b0a4e27841a3c8671c610cbe4fb835d139909b63ca865484d317bca2e41a9835209a41368371014607f40ea8779141909b600185af03521c5a134c371035207f44f9835713ed07f62d7800283ab000c246848f0b8d073e36d94948393169400141b38dc20bda0d4c40906e105d62d4800282cb1b742a385fc818b1e6c1f6404d90b2556a001c16514360314001963b036606740268665005a123c2498433072903160628a8082cb0314540802d0366067400e81eb02ea072412e8ab710be0134246848f0922124c0398aab0c0a05942f792c1255216c42bc9655035229c20e4c04d156506ce011801d005a00a41b085a703662ab40268ab3039e1fbc0e4896f0e41072655b8791009a2acc0e787ef10be2aac3328653092625344d487850eea4f7c3dd83b10b1101362cf8003009a55d40d981c9154e16ac50d8aab005a008c014801d06c205d40b287a08393000c02681cf2aea286c0e881b3155a19243b48ab7005a008c014801d091e12442b2851f14b2277c079847704a616ac1b081852149013602681b383662aaa026c00310da031454087e9009a4db450d404d8c622aac0e785e903d600b40118029003a124c2d5836102ea059496040039576073c13681c915562adc3b68855009a185c00186650ca61dfc24784930bce1f6c4a881fd065e0d1c4da850d06dd07260e48aab0bce073a0e4c1c904d21994329877f00062aac55b876d03aa0d1c0fe804d065e143442a8617091e124c40789b506df189c4bd4347a33e18c48be432f891e504c318940c83ab2aac55b876d10aa07540268617018a12442498a870d9618ec0398ae10fb6203c4da87c50d8907260ea8ab30ff60dc42cf847115562adc0e48543065e073a136c1d5156509a63ed81ce83ab2adc0018aab03aa17b43128977120e1d341b842558f260fe496541d593a62aac00180c5156e12442498a8900e62b942f0862512de) (q (ReplayFast.packedGroup 6 0xfb41ca8019289e0e4c34494611f8603d44258841107208e412090c508860cdc8748f7f2a8e1cec0fa872f193d04f6340807b0236191c84c411b827a0e941d1807b074e074c08d900500221cac7968fc30d4e410403187cb09ae5444865819d09ba43a486b8679024227120e9cff5206a074c143411b82f61f3434084e3019e132ca888f171f663f4c0ce84d709ba0bac7f780651f9a3f6414a867900a2271408d8f6a82f7178c05386190c3600440b38007126a3dc209ec37d04f601ec420824102f604f41d690c506621104887974d09f243f47998751006a15c407a800909f23ccc03182c700fe5d3487e848b0f9e54440c3819d0cbe442c043888900ce09b483845718bc6029c344815b0c3208e4120861b05d60a54028974a88ff178c08a80a6870f0c0c0b4811282f70df40bd41d3a1da165481a41a180f6179c0bb417b80f643147e3817b0ae240242ca801082f73f1c03d80cf218901ee03d847f02f61a144278841107206842e482e103a60a520d0c07b047211fc0bd872b0342091c1f881cb108e0fb41c341a184720fc403d847f02f61a1439585e31082092c123861d0482211c30d80552b8e0fb420e84410d360e6c23e8f29034204bc7bd811916fa2d845b68b8100ba2dfa0d0c5e30342029a34dc0550d0a571c2f180a7083a0fc4423824707da555c39586190c36411484e83d1126a3ccc11c824b025e3e0c03781190dba3db203dc47f02f61acc14c86c50d361b0c1d083b307e20154423824707da1cac13e8841048201ec84e46c387e211fc0bd869b00aa1b1442382470d660a641f6872b04fa2104120910f0736430403dc14b2c52110c182802f099601ea34dc3f1108e091c359829907da11fc0bd872b0472072c36186c91eca1a6c16186cb97ae0fcc5ec46c987720ecc7e346c38472091c23f817b0e560fc40e588470d660a641f686c28d8b0fc442382470d660a641f6847f02f61a14395823902fa570c0e586c38dc25152359c47f02f61acc1dc83b31f8e1a9c82246b388fe05ec83286a70d663fd20bdc47f00220ee41d8817b0012443a0bdc47f00220ee40bd86b38762443a0bdc47f00220e7c1d8868905320fc4333909d0d12211c12383ed04fa212c42082410eb225c41ca83930032110ca308295060e155c17b84cd02f5199e3c287592139191e3e5963488ff1acc36183f1048e211c00486810f96199c23f86468d871b0c1f8815c8d870fc4423824705320fb432386b38d6640d41d990088d670edc1d7910e8c8f0fc4a27864720020e6c804469ba1da1a6c7fa46a78d0a0b84a66469b834a3d92346c68d008600e478b468d9f9a00d479c415d82ba1a347e183af1f8d1a361da83bb21890576802815d1f6512ee30e861f0d4212ea33dc329059619ea2b8c571221e0e8c86046838b2a0a1a335c7d5208d15c61d583bd2139010630d861d00825d1c2b88fde879745c484a872f063a0d141e54669a27246d43d691708ccf091c11c87cb2a22138c0e5422f84b608ba28dc2630f22146a332c1c50cc71f54215466186ba2e422f3c5e71f650d6e1ad8e3f081e300a2f1c5e30bbe5d7a2f3c1c52009178e30c861b0bc63a5c75085e71d09178e2f185ed0bc23a6a2f1ce8b0bc63a0a32dc1850f3919563c08d3e8ae3464c1e09020808301047fa8fb307563efa020c0410ae106c632a85ef0361195664d85e1192d194e1af8c6680d3018c03280688c930054b7a463b872e0fba319c7770be6203a289c40f0a2518be435873e8c4f17ec3944617808e57d220ed6350296513c20e81788b2b1a142ca46118d16570a2fec1e90fe65d04220830f0bd7527c03945e58da60fba2eac28304fe28f4a9789f4845f0614117427584ea10922e9c7cd2d4d173e3608ef7010d01ee123824b00f50c3e06386ff061d172e28186fb103d172614c86a90d4600220fcc1f926050426084802e8b8f036406f818a8b7f039406e81948b770b3433a803700ca04846b090cc8b6b0ca4091459585d653322c7c7e7103515ae38c9078817302e43b24565908a20dc3eb455d85ba281414a41d782de075a035c91f00d509b68c7887680bb0174136451b8816163a001c0030a35155e001855c82db000c0b64049800601220dac0030369003e001800e8aab000caed453f80061b22297c0030da9143600195988a17000c457431f80060c7a27bc0032bd113a60018e0c896f000caee44b5800613a2148c0030521025600180948927000cb354491800656aa247c003294912360019592890b000ca9844838006270a238c00329750876001821c88c7000c3f14461800651c222bc00328b5062e001818a832b000c0ca443980061e22017c003005d10ce001866a83ab118c7c795ad03a907f643781fc84d3095c1344431808a283a208c0bb22850d5e333835687935bac241437985be27aa0f1c1e311e106f612d81bc86eb0a0c3314371881228fa1b7c4691a350d8613c841086af1e7c4be4351888e23721a3c6a71ce10cbe08484b485770ff47574281881e3bf20efc1df05020d44546428184fa0a0419d8a4285271374aba424f89960032115c03f2d6d08a642c862e844b09f413f84df2451017602e89b683bf077c1e48a3905023eec13e828103ff291c98041df879228e452a844908c229440ef8a6a83fb1b6ca6041f9875a4b820efc28305024c120ebc00304d6) (ReplayFast.packedGroup 6 0x5ce00389e882cf001c34c4165800e17020b0c0070d21057e003875c82bb001cb244151800e123a09fc00702a104f600394668237001c4d84117800e1aa208ac007090503d60038460819f001ca3740a7800e2142043c007049901fe003820502e501ee2848065149e14d2034c7310cf5019e03882e72aed0106460887d204d004e32886e2802319643c240098666048a003c13d008205840208011027a046c2f180a700123ccc78e8f2907761d6478b814b2d4a3c442e980068013019c020800901ea04f40348013019e059a009c0410022004c09e811b0c3218741dd90fd0f9e16c4333819d0d0e01ec03f90f280d303d40208009058e01a40088013027a046c30c861d200240840bd80350f9e16c4b1a819d0d0e021c807807f912215ec48a87b080cf0104008813d02361f3434080672c6a4002033c0410d0204f43e6811b0cce58d41dd80cf1f7d01060088041206a443c1dd811b21823fd40a5813d0bc6029c0e296a52a223eb43ea80068083004409e86190c3a010480483c11f8e019c3ea95f680f700dc03182b9010d019e008900907823f1c09e85e3014e001c7c182112c25010600885e3014e0ef41df8fb30082001c7b882110341010600883bd077e04f403d86190c3a179c3ea85b080271534ba697490081004608d801300225d34bb690c08023004c09e811b0bc6029c00890c1215a427427c86891e52019c07a800900fe045485140ab8e5e45fa03fc2c700fe04f4341811b1f7e00d413b4067827a1a0c08d8fbf006a0baca74817d052a428c18a80510af63dec0fa806720d25df485486a52171019e25490b88023004c09e8683108209040e9815f0886004439582eb0d0a53a40be82950d1a0c5400a801900a212ecbbc91571fea464c7d690951eca44e42438065027e07d40c0889304550046420824102be110c0e9801300ce032c008833f00b10046008803b03ea045c07a813d0d0605748c990951eca44e4a90848b027e09e405580692aca1ec208bc13d0d060ba427c94e9296e425489c9521062a12a48da406781ea2104120815f0886004c09e861f00ce0ba427c804b2ad23eb42ae866d0c9e46d408b94b10795019e420824102be110c009806700b2059482d833e82cb178c05388a91f59019e07a807f027a1a0c0ae91931f5a42547b291392a42122c02887b10aba46d4485906528c6019c16396330e8a0f3c1c9415d827a1d64344815c82bf074c009813d0d0608e4120826d0426091c07a801100fe057c27c800902ca0acc1258f111f2e00d423f8f8904ef19cc2bd8b1b0f61092e125813d047213e4136812f002203d4bbe85e3014e09dc7a68f45015a0bf444d891504f619cc4bc427b822a3ce213bc01103ea212c41c8119161a2c4c1af873b163d0596425824b107208e439d812f0059057e136977d05f604f4341815f1f5a05947b282e929d252dca908315236a1cbc334416583ea00ec0569193027e122c09e868300d2059416e906504ee0cac3a7416580d200ec0569193027e122ca7491392a4219cc3d8890b122a059443b889b110a284a123c26d05f6004c09e86830e560baca74817d0d1a0c54123815f1f5a3d9489c86a52369091e09e87590ba5074e009813d0d0643f47e3910f091604fc3ac85d303a609b47c1977d21f202b409e86831f8e004c88784f91e6600d408d807b050a0f1447188eb1096092c41c861d047203d4004807f00d20b1c13b8883119a58ccb0e873b025e2ee20e9c013221e1a243ac813d10820904221815daef20e4c00c8295083658d2009c13d0d06187430d81d32e8e057400883bf048e3e0c136907104f2004a136c051066e518432784ee8027186c30e813d0d06074cba3815d00220efc1238f8321fa04fc3a3848b01ea19c403f826d117609ec799803500d2004c05a84a521f109ee30d861d027a1a0c0e9974702ba00441df90fd0afa1d1c24580f505d253a4ab490f30c9a1e645f790f6848f186c30e813d0d06074cba3815d00220efc87e857d027e1d1c24580f50ce201fc01d824720e209e4055826d117a22e4485888300d23ccc17494e921e61f7c885426d8dda442a123c61b0c3a04f434181d32e8e0574008803b077e43f409f8747091603d4338807f2efa43e4056824721e653a459682e9022e442c799827700c6532a123c61b0c3a04f434181d32e8e057400883bf2efa43e4056803b21fa03d43388979121e233c1238f3305d252dc18a910b0e5e5232123c61b0c3a04f434181d32e8e057407a8069121a21f448a88911216186c30e813d0d06074cba3815d00220efc87e813f091603d4338807f10ee09dc08b83df05b2173a0e9c11b213a0efc7df415d8d0a04f41758295002a12ec028817d062a1cac34194e90d1a05741df90fd1e6643cc7c190f7091604fc2be867d00ca1274485891511360604838977d2e4643e20aec13d05d605f418a872b0d0653a43468fc71f9a3f7c33e8579093a243c4678fef0cfa20144948fff0aa504f608d807b1082092c12388390c3a08e412088470c364264ba390db091604f48768747218a0ef41df90051f86004439586852b861a9c796831507da4104b14827708865df419b90d321d2206c7bf812f0cee1bac4028119291e2dac14f8b5c827b01ec08d9099048e211c09e800905320fb4a27815d00f6046c84c8759108e091c09e80090532))))) (q (q (q (ReplayFast.packedGroup 6 0xf049424099871e10ca049c3cb27b502162768631008f14942a54003808e02140018315012602640d086df0db6151c0998c5f034a0c6419691df25ba4c54187864b01760c2c98884db0cbe06bc0948509261e064c96c82bf02a1069604c81a1008e1b7c2a38315010a4c0497e831d25b60c3c26d8129099607fa0a8d1df25b2018c98a815109ae4c2a0d0ccbf137102660238315013105460908c2d0cfa5a9c99141358996147204cc3650dbe1cca049c4e3008f02146038315026a0c6419692dd0c96195c05d830b2056024c0238003027a0bcc04c812d0342049c196902b06324b7415283df02a24b9c1d2926a83430ac40bd81dd2c9904d60428c07062a4c0418e92db25fe1cbc0238093000604f417980990a8e26e204cc64b0cae02ec18593e90e661cec07681a11a0d024e0238085180e000c18a873d026a317c0498319065a4b7432580bb0616195c0d7809905e630f204cd02b07be05ec15882672cb5024e023813518be0214760873d180e000c18a92ff23b24c0404982d9063a4b6c05d830b035e064c1798cfe8127021418a92ff23b24c0497e92f902420c7445592db12920692023c085180e011c001831504e21bcc39e83650e4e341c04983190131024e97f809325b509c677f80a3187907fe97d850925f106e63398c1a834b0c3c97d4129869e04a20aec64d0561039ea84807281270acc26a82e309924bdc96992f90ce60d147fc408581ce1374073813d05660ca419280030126137c179815d021a480c9f380370cea13149e78065010a22444c58cbf204d057618a873301da05749f4864b0176341c39d86570616068600a9733286904f618a848306c9039e194832500060c5407384e3027a0acc17286df1dfe04340ae830f27a6480c9ec9339006e018c0428889112221e448a8591279e13042fc93ca827b039c2718329064a0c541b28c3d02ba0c3c9e984db27b2598409e812882bb0ca418b832526a9039e1948317064a000c18a809301ce0574179813518be4d5490193d927ce02ec2dd830b279e06bc0c9c3df2d8104d618a813482bb1cf461e40e781260c5407380a3026b1cf439940e7862a0d943798c3c81270c9c1948325249501ee3f68440800705740c982f909ba04d400180e70126064c0ae82f92602476418a830f25f6043423f92fd0e62132c26b92f925ee00e403d4193862a039c1878003026a4bec049847f187a151c26d92fd0252142439e84cb25f1057618a80e7061e000c09a92fb012611fc0518c3d099a151c26d92f925fa142409441358126039c001847f026a057417c83292406043426584d7279e4f2c032915882bb000c23f80e701260ca418a830f187a151c26d812927a61cf49ec813d8a12132c9e7413586520c5418780a3187a13342a384db02524f4c9e7850927b104a60dc8cee812704d40498192813b0ee49814093826a04a418a80e7027a04d404e809305e20574603413d826a04f40c9c12905f104f609a8129026a024c04e80e7062a0bc409e815d8c9602ec32b81a1061504f619383290006492a094c6df1dfd039e073800303fd03ae4ce844281cf000c7dd4099865a4b72001c32506320cb400192dc80f302dc07540778ce61424a35849a80070c541968325099e40ac9f4864b0dfa000c18a84cf01760c2c32586fd0cae4fa404c8325065a0c3c09480e7027a0bbc03b804f032501de19683252622133c23e83150342040c152807900ee149498781a502ba03ba0d2c12d04d64c542848e491bd2101460241a183be00bc15881e1071206ba09ec0bb0616192c0ef8047013e0234274813d035d039e18a84cf01762aa4073413d86125152073c315099e02ec185864b0cae0cb4192902b0132077c17791df027a039c1a981a524d6583c0278205035e0a1c184817a81cf0684073818b03ba542c14384908343005402788d5056104f618a84cf01760cb4192902b046608d409e8193876249aa094c7611dfe1d8419683252056133c04c81a103be0be4094812b024a027c21c8ec10326097a001c099064a0cb41388135187a000c43781a10e7509c615e82d52cbe4b6403391de826b0c541b24003813211f40018c3d08d621ac138409988c20c9419692f2800730f421684870a8e077c66e847b04ce026406f80d908ae0f9c09a8137011e000a09ac1250926052c46a840f17a9026613381df167204cc383813507ce023c04c82130202122e0a5802e890f099c61e848322661a8c39e44838a8e30f223fc46105920af416a82d725a6476403392fe88c34bac194938e86130e24184802e87f30fe46f7443b906a211439f43638cae0c4a1a7c363069e367a1e5c3c12531057e0af8394878b11f46fa43ab836a176a1d4c1e1005d0e8e16585b486fb069416a808886630594b26432b8a821f42098c49302610bf611a959c85cf11ec0c7808683f30ea40fc9260853f05a4204886708b6170a143c07700ea021a13dc337188109e616c8697163509de012817884db059c1028086849b44341d5909a8323064412692c50afe4a9a126c5730aea4ab20c8c1912591092e42f873728ea1582123c7311ab5090628084ff0df617620a8c12d02a1001e00386168473001c2ac422b800e16f20e9c0070875000e00380028343001c3a1413b800e04ea0c9c007032502de00380b68303001c3ad417d800e26620bdc00713ad) (ReplayFast.packedGroup 6 0x10ec1f786a304950dbe058801f086e038406d801d0a8e10ec315842b02ad0b9e72085f1190d055e1f593f908ad04960ef849105c5019e7428c17192e0dbc745401d8a8e0f1c2a380b100ce09ac0c782830c56007c21d873d01160064010838d0296054c0ab82e72aee0fb41f8918b01c6049426b94dd0da25a9c242862f0c1a14d400e8377099e06441c5c577071e5002033c0b100ce525400f828301c218ac36386d1052a110c1c5843308d70c1c19d44438162110ca4a84cb094e16c2033c547088602c459c813308761cf403383ec888718ac21543719ca611a46444353899a04ca195c55106e1073e6bd846a81d74fe428640d78816145a058c62b01d6007c21b94950162135ca8280e101b6038c435832b01ae151c363913d09c6132c317899d18461c6c69b829522a206a45188433005e078c3028537272e4bbc9df83a323ed02c605880eb839e100a058c0b1039e007c21b80e306a502660ef8099088502c62a3801f086e52542b883372a0a038c06b84e318be156407580b08ae35254a8280d70ae116060a980868ae3138c0d4455d85520afc7954559a3e20afc9954437882610da29fce3f0ede3902299c2bd0551146e67e8dd319d9144e0ef8492885321bc3eb418980c61a5c0c4429b9d3e32846e98e3e816302c45cc829a86a7100c29a43518faa108a164cea1193a266c74242b98b1e181206bc62b01ad0266183809908810ade1a88532856b17b472042af84ba300a061c0c30625035e06b8422853723747084261a80e0d4c9fe81908167188405940d78b5e073c21440b3821e17b42f78ca280e323ec230401f80e2151c05980d704d6007c04f88d5031e11ec406954902660404081804f04c101c62a380d7003e02cc04f829b04d6000c732886f0dba01c417b401f8006007c660829b0aba102c666429ba92a1b7c2a3801f0aba000c66680d7144e525435780b304d602842d5957d09b6023c66481d7189215646624261892211fa038c74100e20d520b6c53f014d02ce2a380030166098208dc6dd2e7e21ac0d0967902da17d408d855684c3525435781cf003e000c36f8cc117a6333c2898ccc80e30a64154807118be0a1a06bc54701ae000c059c0b30c5d035e2a3873d0dbe035c130801f0006333c6608ccd0006007c2d58cc90a36169c66342618b5e035ea4a86df0cc6525204ac2b924b6353a00fc2b301ae09ac2b89495012a0b2415b82610d46007c46a829b017232ca14dc26b0ac909862b880950566035ca4a82c9056e073c0ce8003035209841e785d504d6151c8c5957d09b6308c04780b7009e122c1f341a9856a475c15f92d0812b525406b82b303521a8c04a424b84d644ca04ac26b0a8e44ca00fc27f292a035c15982af002a007c0108547012906a600180b30b0211ec06b818f04d6462c05b85710a8e317ca4a85ab05660fc40d4800308761cfc1f7886b0b4e19942b6824b0a8e26742b88c5f01ae16ac0e780030bba180c244829a84970c3c12080eb0bbe30fc1258d3e8b03073c15984228afb1d5c0ac42c9899253146df857c856b0ad416582c923c115f602a95328ae3028406b4565850e0ab206bc54701ad0e6606c80df005d035e21d94950d8e104c611813301ae11ec62f8331056615741568398899f133c8f282b523b5104e2719494853735746ac8d3f1abe104c62c424b9af644fa06bc55d01ae1d8ca4a86af0aba0a6c0018be31a4e35346a486b5057e092a2b0c00301650a6e2a3855d053621ac06b873e85370a6c159845d19bd15762a3886f00061b6c05987408537073c001829a8ab3217c3ba93b32a550fee2238d38858705f4b5342b988ba116c63242b785520ae416182b71e3109861308d4d07f634ba15cc2a91e560ae4801429b9a3234fc6ae8d2905362f92066c1cb0b8e0332243d66d0ada121a155c2990556045e154811688bf003c2eb40c98476032422b44498892117c63f4553a3ee4ef416992ee8a8313941b5810323d906c60d88e971d0a17a464e453799fa31342f78cfa88d711ac72045358b1633b200ece8b003a38d464b8e8908263a12280c479010d0aee4358739107e5dc20b3c04f02cd0a6e14d82ba89f713eca6b43db8a1214d429b83da89ff1bd405a85091e8e1642232c45908ca119c64944e9980638fcb3b8e3689b7138c17e44a5846e09140e542ef894a0bba267c2cb057e4b52047c08f1379132634294be812b02542499548897721743df44a98d0a570a252c6a302f5127620280b9809e02e2247c83d0e020ca2243c7f31115120e435873a88ff02dc077446b9806183c71f4461846e0924097430d86160c3400b864f28c110e6326817a885b01541ba41dd80aa517c0ee43f9ad7e08d41fc4405825a049c04343f9a2f6195c0bd43cb8652029a0b9c86902e50e3e2c0819086a706442c29406869f0fe4734432d8a5638ca194c7a30f3e10ca193c18b010d0c9637d80a6863b1e9c053431982d206b218bc7c70fa6029a0dcc2d903710c2611b8249026d0b8e1328212834320ec426873a827b41bc1b391028007068400182e30d0a0c541b2813d14890b8e0d08c3d027a1cf2152ccb3146909c626e8132834309c431581a0817702ec0d7830a80bf21ac39d805f01ae12143bd856484e3441489141ffa2a605ea0eec0290c090696a818608832721a440d4151841e08240434129a722)) (q (ReplayFast.packedGroup 6 0x3a7c71d832b1839160e40d858307e5179601f91b68a9315240c8405d9a8a349c6a3805d1a610ad615a8e3483f749c41dc88c903f50ad615a8e3a82bf27742f240ed8c36057a03cc0ed009e01e2319c2410bad04e66958d691ad604e469a461f9a86374c6b2400f82ae20f4007404180824b7a2f2c04f02f1172e9d893930ae64eba04cc02501320c4a2cdc5af0f05166639a8c468a07138c2de42798ce609e21d4c43d11960ea227ac35d19a10b2605982c91c750b4685e835d06590b3e167921505a2476a1c4c3890c3d122e9778123272d0fe60bb802283130afc0c443318662192203fc23f00fd09e601c827886030b04180409d954202721dec3bd187d08f611e83f888cf1be48bd426d8506122a0e7c35b039d062639781888463013c136407f846201fa05ec0bd0b9511662cc8e34837300e40dc444f8d9e139435582f287d7179417943bd88b2113c2338e20875f140c2d843958bca0bda0cbc19709e9032606483ea82a70e541c981532a05092e0fc809d08320e5208ac29905520452094c299264a0bc204ec129075e092c04e926084970ecc1d8926c825304a412592f5077e497a1dbc3bd0b360ecc1db92fc8a4b131c29243bd8b360ef497643b589ae136417c43af876a0ebc1db92a287af0f5c908462f810215d21d0c3a1209518ae0c292ba8c4f137cb2c4621829e0e421aac41b06aa0bca30fd33b005d187626c82f286530ca4211445388a610ca0ecc4250ba607642d8461b88f20e4209dc13b0425028e05184428c3321b439445f18be238ea30bcc9f06be31aa10fc21f178117ae2f583928a8f05ec1794503acaa140c2a345f590be1eea13cc2790f6116de10c9501018505262db9402828f49246ee814702921012236c46d06be17d2307c51f0f0917562d882750baa1092304d27925264a7c8e4836724dd17d670a8451191117c66da835f1d39179e329917e8b6f4fb4250920686530ca42db45e5ad8213922e9c419083609d2011c023022e174c0c8427584ea16c211ac23d046a084a2f1d33724024f1c9a8836727c11776249958c8297005c0bc845702960fba2edc479022d127e1af8dba856f20d4bb54117893e321415b4109822e029a083c1070211176664384511c2116de2f284228a2f0714171424d849a401a13bc5170b6d07ee0fd83b9112e49c200bc01704ed17562e79654822f045c39245999c76178471c457586ee15d20c0c599030115d698181232799050e0a193e487af0f5c90285752411174eba081b7087e10f43af901a895712ac94e45cf836e5d04a49459189be18e22a4d49f03f1145e28b89228a0314041ca40938126152498b83bf24c9124671d86611b691156248950a80f3082c03c4239841e082411c44498b221c2216dcc971d163a0cb3a8e84859f0b3c16d931a877311549ff92c30af24aaa0dac1b50bb9065e2248197190d0e862e783b9074249fa2e7d2a3073e4dba1f9c46310350d3e1a783f30816382a06bc0d71c7d172600e8a1506b1170e1ec86028b830d14163457d8afa409a2dec5bb05ee165a2ddc6df0b2f00741ac45919322126a064c2430191163632894608b170e9c1df927c8b0720f4356458199da111c675457d938e262a2bbc0e501ba03aa27fd347270a4cac9c384ff270515a664b8e350896388a0c0c1810ad1103602894dc87eb0fd42064571829e0e522b1c775113d157e0ef85c6808f131c023455d82c210ca041c03901051566339867927810ef61de9386881b1034365412982524baa1cbc14f072d066e0cd8e4086e3111c22e8e288047008c1b845518b1a0d022a4c3bd14b5024e04992fc85930b2460e41f98b2e07e2040c0811c8211a4643408188b602021b6c23b06d90c5e3fa8ff1062d003e00785dc891f2114247454786e616c21c5c01d0e050986017814f829e16020c8c2610322160c1c54537909220ec3eb4535807e438a206c40d0ac5140eab794928a03054c0a785010725101e192850287eb103420383f517f114ce6568c3085730ae4306452d90d21f5a295c40d080e300a28fca4102f90c9637b8324899f133c5c58b930a5639ea28bc3a7077a4b920d6c1ad04ba515a286c6752b8102fe28f851d046a090c05f43cb88f60f2a27bc70f067d136e2ff821a899f2e4473c852d1d39129e4f383d92dcd004e32c801288eb08dc10944659b5e3a1c1af8e3488a720f441f86ac888710dc113443b865203aa21bc4df0d1d10c66af8d5918b23dcc6994413831e18ea207c4690c65025623280948633103c18c41bf807e06fa1e3c0032d710dee001837a871f14cc2ae438d90da189a199c0030861078e3f581e2822f0a6408b411f8072047a0dfc003037d074e23d81d284470ccc111438188a6251a163c2c71e7d0dbe14184f6865b2de41968e3a86b30d642af424b87760ef494841a989b6052cac5409983c20262058c4751d0a3a0464b8e8307023a2200fd3db278a161494c401d803e007413785492cfe02c4300873d0c5e10ec34e8413026e04cc62f8c23020603842d485ab0c5644f40bb842b226653741f68401035228c4246848504961d642be424b803a02c42a4899d267d02c600e85490e7a00742a4826f2cfe007c36f86c70da223fc27181370266317c08080e301c2182c3b1899d0e3634dc2ee922d0822537419d401da92a1b6c2a3836f0162063c00e862b0e7a) (q (ReplayFast.packedGroup 6 0x517c62f8133056616bc2d5819d003a043419b82e10752020c2cd96a70c1e197c40b84f30bae06c42fe80990bce35c204cd37507364ec2041c0a118460f9c2d785ab033a007408693631ae202642f3932b0106018c8f840999ae2026c1a74089872a0dac15382f6805309ac007803b011e55f435c80a10132125401480890e1e13cc19d865705d60daa044c1df092a106400780a118be0acc2d58315033a043404483eb089e1b641d581230362476c2b1931c8113071400780a104d604cc04786b9056616bc2d5819d003a0434175833706d6004441080230bfa02cc2f840298132071400780a10076317c13586b90b4e16bc2d585df0c0a077c045808905d61b6419d870f0052078c2b6878503f1022624a841907e2003c050826b0266023c35c82b30b5e16ac0ce801d021a0dac1f58011066e079cba085f101122f248bf8d7b1c7902660e2800f014200ec62f826b0d720acc2d5819d021a026426b82eb0db21b3c09f81df06761c3c1d581b10bfa4aa41dd9306827f00ec04c86d905d6135c20c81c5001e09ac35c85af0b5618140ef833b01161c3c0f185eb0f0a085204cc419001e0284135808f012e02641e1815d2a85026620c81c5001e02841358133011e55f435c85af0b560434272836b07d65b0432b865900220cdc27980991042008c2b840998c0a17ac1ec805b803a04342ad917f0ae100ee007826b09ba089401d809100b6036c09381670391016e00784dd00760244050958f0202567c0a0945f291236fc659826b05ee189c26884c50d720acc2d785ab062a0674086809900b6090401481b1027e166c00895d1289104fe0f380892382485490b920b07ae14d204cc00f2b1e040405080912b3e517c659826b0d7216ac02d8241005206c40c7405b8142003cacf8cb304d61ae42d584f703b900ee00784d109ba06ec0e280a1044a131415985af0b560c540ce810d0076036c070840500b612348a882dd04425a8c04c831303d218140d8813f024602248ed413f82924c1a04cc64f0cbe1e14125405b837600ec2028127003a134426e81c507e20284293826b0566169c2d785ab033a04340f08321027e18140d885f1032e45fc2b4805b0ba219cc3978089242d016ea01872f280900ee0e2800f044a1344050803b0bba0a2402d403b801e00741f885270b4e16bc2d58343051606442f8819701020cfc04c88210076181204cc1870022197c3aa80988077003c13586b9003a13742d585af0b4e149c05083f1083217c40cb833f0e1e02043fb82dd0516563c0808cb3038a13141598315033a043401485670bd61f9c0c3844111a6079c8bf86e501120efc39796b5239e00ec8e141979ba638d471f8e3704ae321a0c8c00f06860b74007828b014232cc00e84d109ba10640e283f1098a149c13586b90b5e16ac19f870f0be206442ef86050052159c2f5854d030e110414d862512de253419585690eea161a0c8c18f0362559c059418fa40e4fb4928940301ee50120bdd10d0b0a3f12061c23f0f06183c40f864f0fd2030a00ad68d030e1a2400880150cbe1d64156832882bb0574179400f8142003a05bc373290102c617782f8801f16bc1c5800f04d602c405b81372e160bf2097d34318c102c6135801d083202dc09b81050b56000c31680b081df18b404940b789ba003c05b82f905ee01441358299055211fc0c7823b03fd02de007826b0376106405b805100b23104a71864d0c9e19442d585a70d72150413581270a02071c23f80ef2962542411f883b108600a430281b11036142c87f40e78c3e350c22d8c5a816f0bcc13581bb001e0a6415480b70832071407383eb024e59341588659002214040fc40e79e92003a058cd591a52316480c8d3e801f16bc1c5826b025e1184099800f22f6119c32b864f0cbe1bf426e80e7083202c42d186350639039e1358dbf09d502c6135812f001e45ec099864f09ba197c080830f061603cc0e28419047a1e14179805928c200642d380e72a121814058400f8b56003a0a9c51f030d050e9938d66801f169c135812f0206040409985271b7e32cc23084d109ba08940a981cb0c4e0bdc02a8c392b8609b4a2f864d0c9e51240bd84f3106a20f400781dd103206c404a814305b5054e09984dd09a209ac0978105020203cc0e2841902a60fc409984d11966118400e80030322061c3c187570a3e53b440b8450832332cc0cb856d03220e441c980190b1906460d28190832f000c0998527196610f40cb8003104210c20cbc5df1ab234fc0cb8d7a88a309042eb84508323121c058c191016237da0a9c419056609ac097810305e60ac432c8011063607e40a9862e8107020c9c493910af24e022fed3e3278e48042b1c6790111154e326954284af095c2b1445385320aa446a951902f50b3e167855285b70ddc16d40118c9a00420d2c5fd0349053e0a784528ae315c49e54083a3e24e049c8867d01050efe90f83bf23a1186e41d95fc8ae34f248ff933303124d3a1c2cd551ab219546ae4083810600e41c244538ae2290407644519ab234646ad8c591aba34a46998d570e2a218c3c9845111e9111613e85dc8817077c2ee427f85e609fc2ee409b8816026a220c1df08821114229450b822e232c04a41078486056408343718a1622c2195d3cd26d20eb4949429580a20a520cdc3710335073e04081cf193a) (ReplayFast.packedGroup 6 0xcc413380d9042209b41cc85930176053412086d9084a123c1f7408780ce077c00f804f001e01fc21380b904ce03641088c23026e0cc42c9849304da05340d78633104200740018c3f104214c46b38d6d11da35e203fc01f00f7003c038c0e302ed019e0ef801f009e003c093812d028e01fc04380d908ae109202dc0c11c7d007e00f87d5003e09c40388067003e0bac02d801d0ac2093c0774071803e019c06d81df01c2003c212845705d60cec17284cb22a201c2033c01f02061b3c36c82eb0566003c21280e10a8a317c137808f00f6038c19d96e30dfa022c08b831500cd01ee19d81df08d60dbc03d843280cf135c2ba405b89ba007a01dcbdf12665daa00fc05b026600ec06f826700b6007c03380cd0c9a026a033c01f05e60f7c0fc403b812a019c00f964d038e00ec20d87d306aa03b204ac01f05e6019c1ef805b012e025404dd54307d5025632686511a09019e00f81f880bb08b46c0405b80761f4c20d805b025a049c00f801d0a7a053c0fc403b803e00ea02dc545003e0bcca1580030076106c6598a350a4e0fc43e984d100ce1524073403b85e6003ca1d81f88047000c0978c56803f00ec02882dd0046317c02d88210912017402c94610c9e007a02ecc5f09122084007833707860fe402e405b804600ec16e805b0136040a00fc0950c96007a04dc0e3066e182c1e19741022e0176007801d021a14c4304816b0135016e02d8102803f003c00e810d0222007ca1b816b0c11016e16e92370046317c01d827d0566003c071828b066e540c1e1805d10da17ec2c181810b5210941e7809f003a45fc086805b08da2f247789271077216142bd836726b9027e086805b0a6218240f381fb013501762ef8c2307e2003c00e82b9106a21a421283cf07de173c02e917f0ca63b8202ec01d00b614c40f381fb1da5008e01d805d020620841e182dd07e2003c08680e3066e008c2f185450591017601d82dd00ba0284318805119861014a308651078604b4093827d0c1a180c06c84570a020f64186801d021a000c04f80fb187e05a430440a181c65aba02ec6310076014409294610ca2049c0968cc305ba193c2779503072e10140bf85df0786149c13e83f1001e007408680a10ba6064c43487e700ce03640ca8003013e03ec02e81690c120f741fd41258c6200ec19b80e305ba003c30282b92e8221a40504111803a027a081c01d016103ee001800f003a3eda058c00315e900ee6598a350075028631884c503b1027e00181428137003c00e853281030c9427940678c620ae201dc13307860b741f8800f0a8a14f4262806701021f4c15c8821012a0b249f0803b0956480413c93368103003c16e801d04ea10942ea870f075e177c00185f11a7e35740888c5880cf04cc2a283c307e2003c04d87d30572208416480810956019a04dc133067e0a246df82dd098a45442a2800f00e309d4212836f03b100566b086c0801f01c40e18015001e026c0584015813e005412282a90532003c038816f03be02841cc915101f6131c18440fb813e0054154829905ee071403840a1813e02c2038c015001e08fc17180e30716003c00a823f05c6038c0658245049209ac04f8771083e01c4755903080e3210c23c883b08f60f0c62081451036000c61f817b0271005600a801d00e216bc09281a280e301c4050800f01f6036406f826b0b8e1154081831e824b01c4050800f01f6036406f826b03be171c22a81c90207040c118407180e2003c04d80fa80e307142d785ab002a1374050800f01f6038c135801d05d6317c35c848901de01c42cd40ef800603ba07dc0fb230d043e00996a681f7137400ac0a10029033662f8546816758ec2e140158b5e003c13580b3002a05c40b781330abe0332059c00f04d60054058855f0165033628982308167049c11840b1801e2f4465981010206049200ac0b1001e038c00a838a8137038c1c54015801e09ac00a809b01f602cc0b8816f03ae04c40c6816501c602e2059c00f04d6033204dc015001e203417c829100aa05bc059810f031a0e6200ac4190136003c135813318be023c35c80df01c604fc1e180152a8504fe1b5915307d502ce007816f02e202cc24e810f888a09fa059c00f01c6102a04dc5450b4e026c0dd81c5098a149c11280b30ece000c1c240b3801e106413580b101be049c20285550456454431082dd03f102c6152800e8137071400780e30549022e436881a8113077c1ec83630369020e0ef926706c60fca038d6a7102e147a014c4d30786557400ac43905e5003e0508029061200a415482990142007426e800f05ee089a007c4d1038a003c0148145108620ec2d785ab103e176c3c190ff02f6043a007c02901420aa414c853d09ba11e423d85af0b56007400782f7071e100c041400f8b561834302802909a220ec2d780a1001e071404481df0b1e0054038408989a213740e280a1048a0aa414c84c522a2212442686ad049220ec11f958f05e60894065848d05163d9c0ac8567030e0fca041c60707c6146a014c01d0052089a01dd24727924f2c9e180f723fd00a6014803b07860ed201dc00f007655f408080a104d6023c014880d012e022c62f86b9056616bc18a80890d9e1b6404180b103520d5c41a878507e618ba041c0a1001e09ac35c803b011e00a404486d92afa203404b82fd0282)))) (q (q (ReplayFast.packedGroup 6 0x19e009802f1042011c1088067003252a403c809503be01d40fc409589ba004c0178821008e08440718067003216ec17082eb0aee515483d83872b5e4c840894075836e01d2023c013005e011c033c1df10d21b3436b83f2808f00bc410833f09da48dc2dd807900ce08d42568047005e019c00985bb06da00641a182e105d60bb41f6950b28aa1444b694067805e2084009833f09da48dc2dd807903d6025403384dd0269019e12180190fee1374b4b831506860b8417582ed07da04cc0334095802600bc410820d040e5a5c19f84ed003248dc2dd81df00f21fdc0f586cf0db20fcc41d813b019e025486a831506860b84175828900ce22340bc40958a4a1482017c02f012a513410d95d100260cfc37080bf05c20bac1f6944f2c7657ac05040bf805e0d0a04ac013005e0cfc2ff89e7069a24ac00986e10d021e143ac963b005e16ec18a80790fee07ac1a182e105d60bb419f86e10d021e143a986cf2bd6025405f40678a96019a05fc4dd099604cc05f8067899e037c0708067278a03649c9406780ce5ad4927803f237d038692a93b5241e04647b640678c7a1bac033925481bf4e949e880d988fa035a04cd3b31d9d00be01780130dc201e42d8801301b257440ef86e10b7e1a043c287570996167203ac4cb0b6216fc2ce402f8d02077c00986cf01b2186cae880dd01ca1b842dd807904ca02940c580c30f0a57ac20b87570eb258ec04c802f05ca0454229402f81ba077c072818b013200bc07194ab014a1b84446832f2dc6152c267833b05d601d4265845901be11f42e5846481bf13fc57b83ff00dd02660b78a0280eb02940ef818b04ca545422a823109ba01d419784cf01324f5206cc0130dc257ac10880cb20b6037c818833b00260824367868103be10cc06c87590821037e00982110412205c06e80e501c61b3c37086810b76077c03c82e105d60bb43c295eb043a02543ab875901be03d408381510b7e062c2d840df894a51541c38fc0803320d434940138026038c2dd802c8027004c342834280270d0c27194f706da08d42dd801904ca542c11581550faa1b8ca9280130d3e104c2114019a9ee16ec0ef94dd0032038406f86a10dc6118c0c940e181c208fc23a40e18b76043c3e1821b102a205c0ef80a702c210d42ab40df81be21a40ef852f1035037e1b684db0b7601e437180130d3e15bc6a940d9902e20540be855c81870394aa140af87860d0a036c47b2d520aac2de405785d601b2003c1df018621347d3871f0e3a02bc1a1801d041e082407280dd0aca16f40038057064d02be0ef92370e361c742ab8fa70e3e007419d8343015e0c4c10782092c761d64b5382f905e2015c0e98346818721acae484830da2120c43581df0d8e118c06c83cb0185036643581df09061b1c1f987cb2bd5030e43581df07e6155c161840305fe140a05ec21b068202862db831304ca005a03cd5750a86013e03c804e8023208440f80110d12118a027d5750b5221b402786370c02028414c82a9017a085c41080c30c1e1a2419d40c19c6a111c71140bdaaea151439940b98c2a184c74640a18b5655d443686010b520a4c82a854501421094215847b05e6054c41040a185ee00b203cc5392ae9013e43680b9009e52b4b48404f809e21b43008713017a1c4c02795750c6e21b430082190c3657440ed8406809f55d403c80d909a20374102804f0b5203040ef87fd0c6e21b4300901d0c36208440f95d12d220044161817d0fd2118c287868902ae4154050828711cd028617a82030806028206cc5a900f2077c43686011042207c00884630d120d0a050c5810141033602a83408183180406087cf10410306aba863710da18040608219203a186c410881f2bd605f43f481871a4503064368601047e081480e882102fa03a203cd5750a8a01e205dc461000901e603c823b01820714aba86370c02057c10c40798182071400b807901721f3caf583110ffa02ecaba859f0a7207140af807907e2056c31b860104320c6c0e68be51a66355c59e8d511aaa11cc309825901f22d1a03cc47900f2533a060c0bb2aea150c2a28627073902ee61c80b98c022082033c0ad195100f601e968b00cd02ceb5b95cd1ffd02869c293892716188c9c04023804628ea018c18307ee00c2011c01d0045027eac484430265026e293879c8057110c09b401b803600ac0bc40979b6e3ac46da4095a7f20fa43ac8432811f11ec20040898a5633b42048bda810f36041fe8bea8107020c71d825b1839020e13182ae81031db49d9906c80db0b8417685bc80cf00f496f405780da042a014cc6b162a0d74643401fa90e16c2002c0670faa007c00280830052208410881328053001409980670f8e1f4c00f8083040a0844071804f000a099c0ef80290836007461181370662164c2498375010205340d7845f07d60c5ca304029800a04cc00f80670106015c00280e30c22099c20d855301990016081808304ce019c20d801f001e038c86a8cb302020414043802918ba0cfc00283430e1e0154216969b0166022418986030fca064a043c5a900cd020e00f807f801e05da033c0670266040c0338dbf1966007c007834328560cfc02a828b02ee005cb4d976904ce0864253808900fe180c15b808280ff099c65986310431019e04380671846317c172801f03be013c007807f084e) (q (ReplayFast.packedGroup 6 0x31c1304085aa8209a203bc5d908b6111c63f4075801e358c0bb405f80060b2c65a40478006143414b403389c647bc019800125d20b2c001867f09ba132c9bc93730242348201ac67505a615f2019c4d726e10006000936f006a4d9c13e800308fa0ec494184a92b864df49bf864f0e5e352c458805f157230fa000c001246a00cc9be840d066e4d141709329068a4dbc01a936708fa3672019c001246a00d49b386af26de11f419b8051006659e4458933f085210fc08b80dd02ae035a019d37f0e5e00d49b3847d1c790006000803323de011c16f9329056604749bc872b26fa01d426a937080eb00fc03a84f0808f1cac9be94e92ad24dfc9b8866d007e011c24d890d10fa1334397902726e5011e395937d006a0b5c9b34001806647bc395937d006a4d9c16b803323de1cac9be831526de00d49b390bf2176000404282df00ee4ca446c88df11c21a5ca3188991316265415082a306920d2c1e983d526fe19bc39783c701a61af437481ef008d021601991ef26de00d49b380a308fa2ca203bc72b26fa00d49b3847d06f601d6397937e80030004005803323de1cac9be831526de00d49b3847d26fe1cbc06889bb06f5011e0f887b5298d00ce019803526ce4dfc08c83c326e219e4023937d00ea4ca4353837d250501d69bf83c326e200d49b382d50232018c7164035808647bc9bf80350b2a4df4337807526e253a4596805905664ca4397869700c60b1c4b2834513124d1444783371e7648d203ad37f006a16549be804323de012601c8046806b4dbc02191ef26fe0124028807526fa19bc01a9371165a016499483370e5e17049a2407585d6537201ad37f008647bc9418035008d0126941804323de4dfc91a833503ea0f0c9b88679130a245444d811901a5011e397866f000606e431f844880870ba4221402f8cde1afcad2948a800b0ba4002402187160d9200fc49b130a179200bc043007e4892003c0170ece00840178013062a01e4003939b2782156400f80e30106011c463804923f61bbc0f9890b121a4bcc43c887d0d120a5415980750a4e13149d1869500ca5c342589027185a227c6eb4075a76a1cf4792805582422e4a024c4df0e7a3c9428c4047922a262c37785f923f64bcc26f84cd2d1e4ed49d182b32199007e0178021000e4e6c921803f002615646048007004207ac9218013278200bc9cd81bf276a0c5406981191849001e00f8021005e001c91c8013273219bc00b83150fee07ac1a1872f0e16264c4c7889910fa034c086811923e65a3c67382b31baa4cb2003c013004200bc00f9399000e005a00fc017003e011c003c00701c61cbc28c4007805e004c43580070d120a5439d811b004d011e00f80e50042004c3fb938d008e4a3402183152d6a1bb49a483bb066e4bc2023c21104165a6c9de80a9277215cc060401f8042004c2ac8017062a1fdc0f5801f248200fc00c93ab01664d24276821b0a0a242c48a8911121e21e444d8967119e0354069870d001618fc37389e700264ef43fb81eb0b661c4ca5684170bee49a44298959095e4e8200fc33f0042004c2ac83150fee07ac023870d131a264c43c89130dde007c00c91bb09be48fc03b84cd2475011e375801f8042005c02480550436007c2b9807513ce1c4c023969a80eb1ff4b4893a680ab008418a87f709da48f402a89930e5e1c2a02ac03f0042004c2ac838280931cbc033801d1d0d007e010802f0026077c18a821b2752031c4f3846f0e265a6c0248055003d019e71a8b8d06ba36ba023c0550685007e167848a803302b449495cd2b79005e00b80e30ed6005c07194a900f2004c00c852d0b62099c033808900ea20ec4108047003e527cb4d95132c7602ba00fc0e30b62167400f8352808f090c04a90d4802f01e400980190a5a16c403a886b1076214c4109237004200bc0ef80930142005c00f8233048616fc0cc804700ce02140668470802f0084044949f2c76005c1d0858b20a24a4200bd4a91042005c108969b2a2602be02a85508143177c272807d06062c141c381ac812b077c11d8233048616fc09d4093898a12cc26783b720f63b449b1408980f2004c00c852d0b6201d443594a90042520405b84c50966133404484cf076e3b4483d408981c604ca03ac81b0fca1fa4009882100ea022410892370e7600642968af708ca14647778302811348dc40d87e90fca01d4009873b003214b419f831315ee119428c8303002e3bba03ac26701c61974033c0172a450086010945507ea046c12f829d06be021a010c35b0026077c434879b0fae1df43bd80210fd21f9440a846300ea0a9c03380170a1e555c0ab80e5017901d63cd8577289a0312033c21b2dc60a5419d4021802621a43cd87d70ef61df4a56847b03be207c0538485096a13f403382c52bae01d40cf977900420cfc071823880eb0f9403a80e501ba055a03ac1df01920d0402a836c80cf1e6c23d8577018a1aec11d823304860db420e813b00aa0bd4044404783be16fc1b6402f805e02bc34380c2805f0f0c1a184d12952030c32794ab078648dc00982bb005e208410880e300f2133c049402f897e1472009c4dd005e208402380e3246e004c2dd807900ce0bac19d84ed00ea04d42674075805e208402382110026019c17584dd0125019e033802f1042011c10881df01ca03740c584e32a15) (ReplayFast.packedGroup 6 0x11e415483451a2a345c33c803f0012022c803844d0165008e17d8145046e08fc03f833b2062000c06582130046022e1548479068a0c8c68b8d1528da112c45f8333200d01fe17d82a9011600e48818fe5068a01fc0658f67074a42ca045c2fb05520d1403f80cb1ece021c7e290c3073e426a043c2a9068a021c7e083a5212d021e154847b08fa0ec46bf83d11f7901fe0018479046e08fc19f82131a2e3454011844b0067440c00f803280f700e4833805720d501d6a469016806700cc0104057855211ec15e83d100de015c67084f5164d00e61758074802b018c01c86730d2e005203ac47b06a101c68d883c11fd501960f5807680bf1cbcb8195a512c9015609e82a880a714a4767405182c6116c1e6404f8cf2523201ac5ed0069013629d81fc8037006c0a54045896e32ca020c6dd02361f3c147403584ba013200fc0a308c1005e00b801f09964b3200fd2cf006a4ab400b84cd0092474a00bc04525624b3c01a92ad257e007c2718017259a49b43968040803f013c96792bf003e474c3988054809f4ac495f810d00a2138c027813280a300d405184e4809f4b3c01a92ad0cf2138c8e98065185a0acc027805f24d9013e27191d3259e00d495684c90e6201c2022c4df23a600d495692cf09ba0124966400b8ce6002a01ac4d7006a13648e94035806a04840224035a59a00d49128053000612fc95884a10a2a49b201ad2cd006a4b3a022c4d1257d00d607b92b10e5e0464065807d003e12f40998b92803f01148e992cf006a489400f92cd0e7a03dc9588049009d002e616800b023d007e26b92ad254600d491292cf0cf201148e9811900061c9c00f8915121e226c46780d308d21c2a01ac003008a474c00e8727006a49b403d92b500ea014426992bf024201fc95885cd0a120f6c59f833724f501fe03a84c100a101d6967804523a64b34b94807480f700d493680510d165562028d2cf00a24b3402291d300eb01249564051806a49b4342805109ae015c07892cf255a01148e9872700e100d603a92ad09ae000c02291d30e4e4b3439e8035097a4ac203ad2cf008a0e8c8e9406d80762e5a022c4e300ea4ac4036804480eb138c2704045802e49b495684e3259a1c9c020c0450cea000c166804080e319e418a803908921bb493d8337074649b200bc017014610dc3994017802e1364956406d89aa1cf200bc00309c64b34339806d257e4b3c3978071002e04ac19b927b2e062634a369463060249dc16f835880e3138c96692cf0e5e19cc001849b0892243431f887d0d7e0b041bc927680db4b3c27192cd0e6a19cc0018071244a005c08e844909f61bb4375850700d901c629384e30e7a4b3439a867300060cdc93d9703131a51b4a31830124ee0b7c051802c80db4ad4387927a809f12f4956403b9b760d74720403380ae1cca008d6d32db61462000c01100da00cc000803b108611e4045821f0226045c3bb910c807701fc000c237006620ec108859100da004410880cb007601d47d48f6700f6021c0279469055211e4000909100060d14217807101c63452043c0cb00763d9c0088086809f01ec0368033009e032c01d80751f5251a47b382a9100e0e9c8338003043e0d140718d2480f70844065803b00ea3ea4a348f67028a01b400882a908f6443484d8f2f21fe41bc001857f068a09e4881859521860f4403780e31a2501d603a847b1d8e00ca03ac01108f211ec142809c806700cc108801110760ae2019c03b028a01d406580331f52000c0914033819600ec7b3806d0022210c41d881d0066087c043807b2da5021e8d090af074e43fa03dc4792db60f848868803220d00cea3480cb00763d9c00882a905320434007807b0066021c1f8853727f6023a043c1450552021c859909720ce0d9c21082e91e4d021e0a288431076207404a8087100e20248d84095855241bc88190c306ce10841748f2e810f021c1d39090810f0aa423c8086806701eca3480cb00763d9c00882a9108611e441d8595103a00cc87590c320d6425c4038087868a10bc6cd4033a8d20aa423d803307a2021c1a2909120de201c1e2403380660ecc84d4087801e11ec0438d7e80f7032c01d8f67028a01b400890af00f6165486e839b21fd01ee154946921020d14007810d08f646541008f4f088604ac174917521ba14dc2cc4075856601642108443071d01661598443079100ee01d806d005a134401d8249046e00aa01dc07b08f600ec0e28424807701ec20f96b300220aa414c8245108605dc108803b012a038c02c8074812b213412484d100da01ec20f81772d6612fc29182371076084431c80110786133c13b407b89b20aa414c84d705ed01d623c83bd049901b6426883b0e76004e36f82a9053211ec271866b0b790046426883b00da555c00880570e7500460368c3904f601d4036807b187209f441d87cb0f06004400996ef2d4901ee0368c3904f6025427c807b038611eca2782a908f20284054909721c243942dc906a815311ec0e040a188f60704861409580da555c15482992d520bda049c2a908f211ec0378093068a422c83390850e5e0dfc70e835d1f15024e23d806f055201c41bf8f27216e42cc337872f058d01c623c8d97169a362a036c09300e200b404a8093108620ec03640718126003c0388020812b110c049d6a902520aa2044c2832dd2))) (q (ReplayFast.packedGroup 6 0x124400c8b79002a077c00b803b0012077c00b86dd003a38d415a81690eee00d44b7896b129a24bc2c4854d0b4a38dc2a7804d1c7222c41968e3322ce5c7200cc005003a0054004835d00322e442d6804115fa2e5c5c6885b08ba05a411785a1171d006600e801303be005c204801d26962e5a00bc37102361f3c0c94005801200540588011001e005c1af81df183e102400c85a51d220614002807901c6099c02285f10146084c433813302b6026a002c011001e002400b835f183e327c0b1845b02ee001200cc011001e002400b835f183e3a94b25890512e6006474885a10be200d47434019802e00241af8011001e307c752964b1206229412d8409030a06ac0b48e86802f004400780091c7a300c2d485f110c6005c6b88e331c6a3b2c4b7896b114a253449780312cf6209c6f384e70946006472082b5070239b4708854d2caa01cc93940198b5217c471a8011001e300c71e8863002e35c4765896f114a00c46f3879b002a106c719800912d624bc41384a3016221a40038c87010a38443f48173003238dc3fc80b7058a5d0200cc00101fe11dc0d381cd014606ccafd8108802f0044082800f180638f405880151c6a05a437080a30a7a435477940138b5e2bf2004cd9d002a0024008800f17d6000c68c85a9002e102400940178b5236dc432800f17d6149c04b82730b4a31ac3158db0802700540048011001e2fac6da8867002500562cb8226802716946d781751b61002600e8b51142a013424882d10b5e219c6d78beb02d2102432d85a51b610016002926100124a4c95080132392110c15985b480270024949800524c20e8c950400580124a4c950801f253e0084000801f253e4a843978019002e00249498679002a0c54007801d03be012c22182b318ba001416f928524de1ecc12f86970d7a260c4c3946d28c6233c180804f24f24a5c00996e6803f007c00e86e1044d007e05191c90d0a008a00cc6890032007c94f80a32392008e00e802324de018c15f80a323920024949810d1c5a4a82011c2e12a49007e00492932542007c010c0492391007e00c800f003a043495084f92d1e4a143978d3b1eb1006600a800f003a4a8400f82890f964a7c3978019239213e407e808d250a097c3cd80eb0d76031401280db02025de4119833f0112079200fc6892ad24724a2c8019a542002402492928013002426b929e8013006400f929900fa04cc950872d05b200249308069006e18fc0234009803a005416c8cff01c6327c0078c1f254219bc18a810d066e49e40c4970324de265416e88e100120dea00fd2a10cde005418a801f097a4a5434a84d523920084911833700be49e2010c4bd252a13548e480f72541007e00a8315021a498432191c9094212f494a4015802a006605191c8802b007c949801925324a840248014803f000c00c9299003a4a842698d5b0e5e4a7a00cc01d2542000c123401589ba4a7a004c1630011004e183830508750026204928480030004268801300020aa414c80150012187200ac84d049220ec11b802b0e7e00b2009c3c30001002626b800180121abc426883b0032032c00080331ece40c400980430e76024c00c80cb000240c400f884d1076002435780130e76010c15482c1028a11e423d810d001e038c21287a9002a3d6c0558f2e803f213441d80090d5e006406580012062004c39d80431ece0aa4160814508f61ccc620810d001e10943d480151e4e3c4c1d68f608027007c00c80cb00023d9c01980090d5e213441d847b0e7601bc00982a921860f4484d401f8032032c0008f670066002400e800f0026007a00cc0190046028c010401f88f6430c883872f04bd006623c80192dce002415482c100060514339847b003e010c011800f084a1ea43e7802f1f4640ac8b4803d00e207ac0bb402f80120aa416080030d2e0514339872f0d7a262c4c388c7119e0ccc03a402380121abc426883b0e76004200fc00905520b040a28673003e3e8c24c8f5a803f051423c80090d5e11ec00f884d10761cec212823f0e5e0124797851722fd007e23c80192dce002415482c100061a5c0a286730f52130c7ad8f410e5e013cad286bc80330064011833d003e1cca011c0090d5e068200cc0190042028c00c80230072008400482a905821a5c23d80a5038243948358f7d0e5e00ba01cc0190042002435796c480470024357884d10761cec016402180121abc154829905ee16f4230802c803300240a2804300323c8c024908a80330aa41a28019067e0024357814500423e041748f2f0232015200cc00308f20cfca4c4013810e3ee41d29066801305140048013210a00cc7ce84792dce458c8818003234a008c3fb80650031008e004801308f2066c88140138026008c019c0cb0002125a011c01f06b21b7c0084013802641bc19f8479019600047b3903100f6038c03b401382064452004c0330046004c00491a500723fac1d890e480670024883402380260bec15490310006032c19c8b0a80270bec000801300060ce458582a880270004b5980132206426c01c801f00ae430a009c2a9068a5acc23c8013216610bc6c640138002007c009801080130bec421883b0046000419f8003001230e440d82a908f20d1468b8d151a4a1134019400985f6008c0008003067e0514154847900b20d1468a80091ece3e042178f788013) (q (ReplayFast.packedGroup 5 0xc0048015000a009c3d2800d0bde17a42f8886d014e1f9c00e400b8006002c004849f1d490036002800900b6000c3de801880070024008800f1806002c720800300f2321c128826f1b3a11dc05185450c320e34099813708ca167c2ef8e390172032c0798e3703a206143224003801200440078c031c7a3674005800500b6005401380030be20d6c00689ad002e1cd401082811bcd00866ce80091c7a004400780050be2020c0018015004e016c005835b001a26b400b8735207a25ac497802103ee38dc25c8e33104e128cb3d80ff28ca1e34415895b0d621adc46b8715151e2a2c15983cf00d659542b5854d016a0d8437a84652b7e17842e240218012001402d877508c9005e71e8017097500360078c0312e6255c0298ecf1c66149c25c800d094613a200bc00f010638f438a8c03151e2a2c3c7878d0f2238dc25c8d711c6640f482b809912d61dcc497948f0dd659ea005c0090022003c00287f7002e17c4010800b05ce073a005c7f7000a008400480b1002a004429f800f06b6099c0718017180638f42f8805b0d7235c404c872f0f06002a010c009002e17c4008800500b602c400c841520ba185c071845d1ba6149c04f4017801200442a28016803f3a441af8db0802f0024008800500b602c4051813301c6005c00c861706d2119200ece9906be36ca00cc0090022003c78f4017801202c400880a30266038c002805b10aa003c6018c8704a2167c71b8013966e1192005c0091c7a367438a8011001e043400a82b3000617c404180a30d7204cc05d91fd1ae2491403084d100164e72004c01d002607b400a86df03be00540028027002e59e40044017800a00740368067002e44540ef8015004e285400c873b0e7a124429385ed0c4a0e044b789771352241c12a874d1bce384420c958b0c8202441c44017800a46aa009c01304b2005c01d80150dbe007439e8527000a067450a8491045225dc483896f13522294013873b10a61c9c1ad83772c9638fc71a82b50bea020418c816909021e3c0dc40198dbe59e200bc015000a009cae54013802a00140138013106a5722009c005003a2e545c68b79082a077c00a80270b922e44004828d172d0026000886b02da1cea002c015056600240028727003a005c014801906ba004c5c885ad00822bf45cb840910b6592c481890111ca26845c685f30eee103c0de81d500a21ba41114013800a007400c800906ba2e3400c8005003a005c014800906ba0a7c0094019800a007400b8029002a2de4129804d142a0cb471a85af092217bc60187b90c5239044b7811b114a106c0188de6802f006400b85af1805005e002801d0b52) (ReplayFast.packedGroup 2 0x14004805b0006218400c825b0002004c00f400180121194001801904b60014004805b10c20004006879303062932000c00b00060024008800f016200543d280010c2e038c00389bf008a28d4a1583430512006a006c00300120172000c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38306 : (runProg 6 (evenMask 217) (s38306,get4 s38306 0) p38306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h87 h88 h90 h94 h96 h100 h102 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3191,Z6184,(R u1 Z3 1)⟩,⟨Z694,(R Z4096 u106 106),(R Z6835 u94 94),Z694⟩,⟨Z1402,(R Z4991 u96 96),Z7758,Z1402⟩,⟨Z2390,(R Z5634 u106 106),Z2390,Z2390⟩⟩,⟨⟨Z158,Z3324,Z6334,Z158⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4480 u38 38) u102 102),Z7097,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u24 Z1621 24),Z5134,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2569 113),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3615,(R Z6520 u94 94),(R u79 Z328 79)⟩,⟨Z1046,Z4746,(R (R Z7246 u94 94) u118 118),Z1046⟩,⟨(R Z1920 u102 102),(R (R Z5283 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2750 u118 118),Z5930,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z517 15),Z3774,Z6659,(R u15 Z517 15)⟩,⟨(R u26 Z1239 26),(R Z4854 u96 96),(R Z7633 u94 94),(R u26 Z1239 26)⟩,⟨Z2154,(R (R (R Z5434 u38 38) u87 87) u102 102),Z2154,Z2154⟩,⟨(R Z3013 u90 90),(R Z6058 u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3228 u94 94) u118 118),Z6212,(R u65 Z25 65)⟩,⟨(R u15 Z728 15),Z4172,Z6884,(R u15 Z728 15)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5027 u38 38) u102 102),Z7837,(R (R Z1441 u90 90) u96 96)⟩,⟨Z2454,(R Z5662 u96 96),Z2454,Z2454⟩⟩,⟨⟨(R u100 Z185 100),Z3420,Z6411,(R u100 Z185 100)⟩,⟨Z940,(R Z4544 u96 96),(R (R Z7126 u94 94) u118 118),Z940⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5163 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3651,Z6547,(R u24 Z372 24)⟩,⟨Z1083,Z4767,Z7291,Z1083⟩,⟨Z2027,(R Z5324 u87 87),Z2027,Z2027⟩,⟨(R u127 Z2846 127),Z5968,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z573,Z3847,Z6698,Z573⟩,⟨(R u26 Z1292 26),Z4881,Z7657,(R u26 Z1292 26)⟩,⟨(R u108 Z2274 108),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3061 127),Z6092,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z6248,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R Z4272 u96 96),Z6979,(R u79 Z750 79)⟩,⟨(R Z1496 u94 94),Z5050,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3489,Z6448,(R u65 Z233 65)⟩,⟨(R u24 Z977 24),Z4628,Z7159,(R u24 Z977 24)⟩,⟨(R u100 Z1847 100),(R Z5197 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2671 u36 36),Z5835,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z421 1),Z3696,Z6579,(R u1 Z421 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4792 u106 106),Z7392,(R (R Z1127 u94 94) u118 118)⟩,⟨Z2066,(R Z5365 u96 96),Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z5998,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z605,Z3881,Z6727,Z605⟩,⟨(R u26 Z1308 26),Z4902,(R Z7685 u118 118),(R u26 Z1308 26)⟩,⟨Z2314,(R Z5486 u87 87),Z2314,Z2314⟩,⟨(R Z3097 u44 44),Z6122,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3271 63),(R Z6288 u118 118),(R u1 Z90 1)⟩,⟨(R u15 Z767 15),(R Z4354 u87 87),(R Z7042 u94 94),(R u15 Z767 15)⟩,⟨Z1515,Z5085,Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z5744 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z285,Z3551,Z6482,Z285⟩,⟨Z1000,Z4696,(R Z7216 u94 94),Z1000⟩,⟨(R u100 Z1863 100),(R Z5236 u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2693 100),Z5857,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u26 Z469 26),Z3739,Z6616,(R u26 Z469 26)⟩,⟨(R u24 Z1192 24),(R Z4827 u96 96),(R Z7567 u94 94),(R u24 Z1192 24)⟩,⟨Z2121,Z5394,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6026,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4024 u106 106),Z6767,(R u79 Z656 79)⟩,⟨Z1370,(R Z4937 u87 87),(R Z7727 u94 94),Z1370⟩,⟨Z2349,(R Z5508 u87 87),Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6155,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3197,(R Z6192 u94 94),(R u1 Z7 1)⟩,⟨Z706,Z4106,Z6847,Z706⟩,⟨(R u26 Z1406 26),(R Z5006 u96 96),(R Z7766 u118 118),(R u26 Z1406 26)⟩,⟨(R Z2398 u102 102),Z5647,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R Z167 u36 36),Z3351,Z6340,(R Z167 u36 36)⟩,⟨Z902,Z4512,Z7111,Z902⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5141 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3620,(R (R Z6527 u94 94) u118 118),(R u79 Z344 79)⟩,⟨Z1069,Z4750,Z7254,Z1069⟩,⟨Z1978,(R Z5294 u106 106),Z1978,Z1978⟩,⟨(R Z2776 u38 38),Z5943,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3799,(R Z6667 u118 118),(R u15 Z531 15)⟩,⟨Z1273,(R Z4858 u96 96),(R Z7637 u94 94),Z1273⟩,⟨(R Z2159 u44 44),(R Z5442 u87 87),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6064,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3235 63),Z6224,(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4196 u87 87),(R Z6906 u94 94),(R u15 Z735 15)⟩,⟨(R Z1445 u96 96),Z5031,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2476 u44 44),(R (R Z5679 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z194,Z3443,Z6420,Z194⟩,⟨(R Z964 u87 87),(R (R (R Z4593 u38 38) u102 102) u106 106),Z7133,(R Z964 u87 87)⟩,⟨Z1785,(R Z5172 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2635 113),(R Z5817 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z390,Z3666,Z6558,Z390⟩,⟨(R u24 Z1089 24),(R Z4773 u96 96),Z7331,(R u24 Z1089 24)⟩,⟨Z2038,(R (R Z5343 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2860,Z5980,Z2860,Z2860⟩⟩,⟨⟨(R Z587 u44 44),Z3860,(R Z6704 u118 118),(R Z587 u44 44)⟩,⟨(R u26 Z1296 26),(R Z4886 u106 106),Z7663,(R u26 Z1296 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5462 u87 87) u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3071,Z6098,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3259 127),Z6255,(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4306,(R Z6989 u94 94),(R u79 Z754 79)⟩,⟨Z1502,Z5057,Z1502,Z1502⟩,⟨(R u49 Z2520 49),(R Z5730 u96 96),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z244,Z3498,Z6455,Z244⟩,⟨(R u24 Z981 24),(R Z4652 u106 106),Z7169,(R u24 Z981 24)⟩,⟨(R u100 Z1851 100),Z5204,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2680,(R Z5841 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z437 65),Z3703,Z6590,(R u65 Z437 65)⟩,⟨(R u24 Z1135 24),Z4798,Z7431,(R u24 Z1135 24)⟩,⟨Z2076,(R Z5369 u96 96),Z2076,Z2076⟩,⟨(R u49 Z2921 49),Z6004,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z611 108),Z3886,(R Z6737 u94 94),(R u108 Z611 108)⟩,⟨(R u26 Z1312 26),(R (R Z4912 u38 38) u102 102),(R Z7694 u94 94),(R u26 Z1312 26)⟩,⟨Z2326,(R (R Z5493 u87 87) u106 106),Z2326,Z2326⟩,⟨(R u108 Z3109 108),Z6130,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3291 127),Z6300,(R u1 Z103 1)⟩,⟨(R u79 Z788 79),(R Z4364 u87 87),Z7049,(R u79 Z788 79)⟩,⟨(R u26 Z1519 26),(R (R Z5091 u87 87) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2539 113),(R Z5748 u96 96),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3570,(R Z6488 u118 118),(R Z295 u102 102)⟩,⟨Z1010,Z4714,Z7226,Z1010⟩,⟨Z1885,(R Z5247 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2705 49),Z5869,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3756,(R Z6622 u118 118),(R u26 Z475 26)⟩,⟨(R u24 Z1196 24),Z4836,(R Z7578 u94 94),(R u24 Z1196 24)⟩,⟨(R Z2130 u106 106),(R Z5401 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2968,Z6031,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z660 79),Z4036,(R Z6777 u118 118),(R u79 Z660 79)⟩,⟨Z1389,(R (R Z4955 u87 87) u96 96),(R Z7731 u94 94),Z1389⟩,⟨Z2355,(R Z5600 u96 96),Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6160,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3202,Z6198,(R u1 Z15 1)⟩,⟨Z715,Z4120,Z6870,Z715⟩,⟨Z1411,(R Z5010 u96 96),Z7786,Z1411⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z175,Z3359,Z6346,Z175⟩,⟨(R Z912 u90 90),(R (R (R Z4520 u38 38) u96 96) u102 102),Z7117,(R Z912 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3637,Z6534,(R u24 Z356 24)⟩,⟨Z1074,Z4756,(R Z7270 u118 118),Z1074⟩,⟨Z2001,Z5310,Z2001,Z2001⟩,⟨Z2806,Z5956,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z545 79),Z3813,Z6671,(R u79 Z545 79)⟩,⟨(R Z1282 u90 90),(R (R Z4872 u38 38) u102 102),(R Z7642 u94 94),(R Z1282 u90 90)⟩,⟨Z2204,(R Z5448 u87 87),Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6071,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z6230,Z35⟩,⟨(R u79 Z742 79),(R (R Z4218 u38 38) u102 102),(R Z6935 u94 94),(R u79 Z742 79)⟩,⟨Z1466,(R Z5039 u106 106),Z1466,Z1466⟩,⟨(R u108 Z2491 108),Z5706,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3456,Z6436,(R u1 Z207 1)⟩,⟨(R Z969 u87 87),(R (R Z4606 u38 38) u102 102),Z7144,(R Z969 u87 87)⟩,⟨(R Z1789 u36 36),Z5178,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,(R Z5822 u106 106),Z2652,Z2652⟩⟩,⟨⟨Z401,Z3684,(R Z6563 u118 118),Z401⟩,⟨Z1093,Z4779,Z7342,Z1093⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5352 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),(R Z5987 u94 94),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z591 u44 44),Z3866,(R Z6710 u118 118),(R Z591 u44 44)⟩,⟨(R u26 Z1300 26),Z4891,Z7669,(R u26 Z1300 26)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3082,Z6103,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3263 127),Z6264,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R Z4322 u87 87),Z6997,(R u15 Z759 15)⟩,⟨(R u26 Z1506 26),(R Z5073 u87 87),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2527 113),(R (R Z5736 u96 96) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3524,Z6462,(R Z270 u38 38)⟩,⟨Z985,(R Z4660 u106 106),Z7176,Z985⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5209 u87 87),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u100 Z2685 100),(R Z5846 u106 106),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R Z6596 u118 118),(R u65 Z447 65)⟩,⟨(R u24 Z1184 24),(R (R (R Z4804 u38 38) u87 87) u102 102),(R Z7440 u94 94),(R u24 Z1184 24)⟩,⟨Z2086,(R (R Z5382 u38 38) u102 102),Z2086,Z2086⟩,⟨(R u49 Z2932 49),Z6015,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3984,(R Z6746 u118 118),(R u15 Z622 15)⟩,⟨Z1343,Z4920,(R Z7705 u94 94),Z1343⟩,⟨Z2338,(R Z5499 u87 87),Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6135,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3296 127),(R Z6308 u94 94),(R u65 Z117 65)⟩,⟨(R Z810 u96 96),(R (R Z4436 u38 38) u102 102),Z7058,(R Z810 u96 96)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5098 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5752 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3579,(R Z6495 u94 94),(R Z299 u102 102)⟩,⟨(R Z1018 u88 88),Z4732,Z7235,(R Z1018 u88 88)⟩,⟨(R Z1892 u38 38),(R (R Z5261 u96 96) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2713 49),Z5878,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z496,Z3761,Z6628,Z496⟩,⟨(R u24 Z1200 24),Z4845,Z7596,(R u24 Z1200 24)⟩,⟨Z2135,Z5412,Z2135,Z2135⟩,⟨Z2979,Z6036,Z2979,Z2979⟩⟩,⟨⟨Z685,Z4048,(R Z6818 u94 94),Z685⟩,⟨Z1394,(R Z4962 u87 87),Z7744,Z1394⟩,⟨Z2364,(R Z5605 u96 96),Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z6166,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3224 u118 118),Z6204,(R u65 Z21 65)⟩,⟨(R Z721 u94 94),(R Z4148 u96 96),Z6880,(R Z721 u94 94)⟩,⟨Z1428,(R (R Z5023 u38 38) u102 102),Z7807,Z1428⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5658 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3378,Z6404,(R u100 Z180 100)⟩,⟨Z917,(R Z4532 u96 96),(R Z7121 u94 94),Z917⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5159 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2606 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3644,Z6539,(R u24 Z365 24)⟩,⟨(R u24 Z1078 24),(R Z4761 u106 106),Z7279,(R u24 Z1078 24)⟩,⟨Z2016,(R (R (R Z5318 u38 38) u87 87) u102 102),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z5962,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3829,Z6692,(R u79 Z556 79)⟩,⟨Z1287,(R Z4876 u106 106),Z7649,Z1287⟩,⟨(R u108 Z2217 108),(R Z5452 u87 87),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z6087,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3251 127),Z6236,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),(R Z4254 u87 87),Z6972,(R u79 Z746 79)⟩,⟨Z1471,Z5044,Z1471,Z1471⟩,⟨Z2504,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2504,Z2504⟩⟩,⟨⟨(R u65 Z225 65),Z3463,(R Z6444 u118 118),(R u65 Z225 65)⟩,⟨Z973,(R (R Z4617 u38 38) u102 102),Z7154,Z973⟩,⟨Z1808,Z5190,Z1808,Z1808⟩,⟨Z2665,Z5827,Z2665,Z2665⟩⟩,⟨⟨(R Z405 u88 88),Z3690,Z6568,(R Z405 u88 88)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4787,(R (R Z7351 u94 94) u118 118),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),Z5359,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2906 u118 118),Z5992,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u108 Z600 108),Z3875,Z6714,(R u108 Z600 108)⟩,⟨(R u26 Z1304 26),Z4898,Z7675,(R u26 Z1304 26)⟩,⟨Z2303,(R (R (R Z5479 u38 38) u87 87) u102 102),Z2303,Z2303⟩,⟨Z3093,Z6110,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3267 63),Z6280,(R u65 Z71 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4336 u38 38) u87 87) u102 102),(R Z7034 u118 118),(R u15 Z763 15)⟩,⟨(R u26 Z1511 26),(R (R Z5079 u38 38) u102 102),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2531 113),(R Z5740 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z275,Z3545,Z6470,Z275⟩,⟨(R u24 Z989 24),Z4676,(R Z7186 u118 118),(R u24 Z989 24)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5214 u87 87),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2689 100),(R Z5851 u106 106),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z455,Z3724,Z6604,Z455⟩,⟨(R u24 Z1188 24),(R Z4810 u87 87),(R Z7451 u118 118),(R u24 Z1188 24)⟩,⟨Z2104,(R (R Z5386 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6020,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3992 u87 87),(R Z6753 u94 94),(R u79 Z645 79)⟩,⟨Z1364,(R Z4926 u96 96),(R (R Z7716 u94 94) u118 118),Z1364⟩,⟨Z2344,(R Z5504 u87 87),Z2344,Z2344⟩,⟨Z3124,Z6144,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,Z6314,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4456,(R Z7071 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5116 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3596,(R Z6504 u94 94),(R u15 Z309 15)⟩,⟨(R Z1022 u88 88),Z4738,(R Z7239 u94 94),(R Z1022 u88 88)⟩,⟨Z1911,(R (R Z5277 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z5890,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3765,Z6644,(R (R Z509 u90 90) u106 106)⟩,⟨(R u24 Z1205 24),(R (R (R Z4850 u38 38) u96 96) u102 102),Z7617,(R u24 Z1205 24)⟩,⟨Z2144,Z5416,Z2144,Z2144⟩,⟨Z2986,Z6050,Z2986,Z2986⟩⟩,⟨⟨Z690,(R Z4080 u96 96),Z6826,Z690⟩,⟨(R u26 Z1398 26),(R Z4980 u96 96),(R Z7752 u118 118),(R u26 Z1398 26)⟩,⟨(R Z2373 u38 38),(R (R Z5621 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3185,Z6172,Z3185,Z3185⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3194,Z6186,(R u1 Z4 1)⟩,⟨Z697,Z4098,(R (R Z6837 u94 94) u118 118),Z697⟩,⟨Z1403,(R (R (R Z5003 u38 38) u96 96) u102 102),Z7763,Z1403⟩,⟨(R (R Z2395 u102 102) u106 106),Z5638,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩⟩,⟨⟨(R Z163 u36 36),Z3325,Z6336,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4484,Z7106,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1629,Z5135,Z1629,Z1629⟩,⟨(R u113 Z2570 113),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3616,(R Z6522 u94 94),(R u79 Z331 79)⟩,⟨Z1048,Z4747,(R Z7247 u94 94),Z1048⟩,⟨(R Z1922 u102 102),(R (R Z5284 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z5938,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z518 15),Z3793,Z6660,(R u15 Z518 15)⟩,⟨(R u26 Z1242 26),(R Z4855 u96 96),(R Z7634 u94 94),(R u26 Z1242 26)⟩,⟨Z2155,(R Z5439 u87 87),Z2155,Z2155⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6060 u94 94),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3229 u94 94) u118 118),Z6219,(R u65 Z27 65)⟩,⟨(R u15 Z730 15),Z4176,(R Z6890 u94 94),(R u15 Z730 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5028 u38 38) u102 102),Z7839,(R (R Z1442 u90 90) u96 96)⟩,⟨Z2468,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2468,Z2468⟩⟩,⟨⟨(R u100 Z186 100),Z3432,Z6412,(R u100 Z186 100)⟩,⟨Z941,(R Z4548 u96 96),(R Z7127 u94 94),Z941⟩,⟨Z1765,(R (R Z5164 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z375,Z3661,Z6548,Z375⟩,⟨Z1086,Z4768,(R Z7292 u118 118),Z1086⟩,⟨Z2028,(R Z5325 u87 87),Z2028,Z2028⟩,⟨(R u127 Z2849 127),Z5970,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z576,Z3854,Z6700,Z576⟩,⟨(R u26 Z1293 26),Z4882,(R Z7658 u118 118),(R u26 Z1293 26)⟩,⟨(R u108 Z2275 108),(R (R Z5458 u87 87) u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3062 127),(R Z6094 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),(R Z6250 u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),(R (R Z4278 u38 38) u102 102),(R Z6980 u118 118),(R u79 Z751 79)⟩,⟨(R Z1497 u94 94),Z5051,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2516 49),(R (R Z5725 u96 96) u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3491,(R Z6450 u94 94),(R u65 Z237 65)⟩,⟨Z978,Z4632,Z7160,Z978⟩,⟨(R u100 Z1848 100),(R (R Z5199 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2673 u36 36),(R Z5838 u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z424 1),Z3697,Z6580,(R u1 Z424 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4795,(R Z7397 u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2073 100),(R (R Z5366 u96 96) u106 106),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2911 u88 88) u118 118),Z5999,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u108 Z606 108),Z3882,Z6728,(R u108 Z606 108)⟩,⟨(R u26 Z1309 26),Z4903,(R Z7688 u94 94),(R u26 Z1309 26)⟩,⟨Z2315,(R (R Z5490 u87 87) u106 106),Z2315,Z2315⟩,⟨Z3099,Z6124,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3272 63),Z6290,(R u1 Z91 1)⟩,⟨(R u15 Z768 15),(R Z4356 u87 87),Z7043,(R u15 Z768 15)⟩,⟨Z1516,Z5086,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z5745 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z287,Z3563,Z6484,Z287⟩,⟨Z1004,Z4700,Z7217,Z1004⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5238 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2695,Z5863,Z2695,Z2695⟩⟩,⟨⟨(R u26 Z471 26),Z3741,Z6618,(R u26 Z471 26)⟩,⟨(R u24 Z1193 24),Z4832,Z7571,(R u24 Z1193 24)⟩,⟨Z2122,(R Z5398 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6027,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4028,(R Z6768 u94 94),(R u79 Z657 79)⟩,⟨Z1375,(R Z4941 u96 96),(R (R Z7728 u94 94) u118 118),Z1375⟩,⟨Z2351,(R Z5587 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6156,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3198,Z6194,(R u1 Z8 1)⟩,⟨Z708,Z4108,Z6859,Z708⟩,⟨(R u26 Z1407 26),(R Z5007 u96 96),Z7767,(R u26 Z1407 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5648,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩⟩,⟨⟨Z172,Z3352,(R Z6342 u118 118),Z172⟩,⟨Z903,(R (R (R Z4517 u38 38) u96 96) u102 102),Z7112,Z903⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3632,(R (R Z6528 u94 94) u118 118),(R Z349 u87 87)⟩,⟨(R Z1070 u87 87),Z4752,(R Z7255 u118 118),(R Z1070 u87 87)⟩,⟨Z1980,(R Z5297 u106 106),Z1980,Z1980⟩,⟨(R Z2777 u38 38),(R Z5947 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z539 79),Z3800,(R Z6668 u118 118),(R u79 Z539 79)⟩,⟨Z1274,(R (R Z4868 u38 38) u102 102),(R Z7639 u94 94),Z1274⟩,⟨(R Z2162 u44 44),(R (R Z5443 u87 87) u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3018,Z6066,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3237 63),(R Z6226 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z736 15),Z4204,(R Z6915 u118 118),(R u15 Z736 15)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5032,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z5693,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,Z6426,(R u1 Z200 1)⟩,⟨(R Z965 u87 87),(R (R (R Z4596 u38 38) u102 102) u106 106),Z7134,(R Z965 u87 87)⟩,⟨(R Z1786 u36 36),(R Z5173 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R Z5818 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z392,Z3668,Z6559,Z392⟩,⟨(R u24 Z1090 24),(R (R Z4775 u38 38) u102 102),(R Z7332 u94 94),(R u24 Z1090 24)⟩,⟨Z2039,(R Z5345 u106 106),Z2039,Z2039⟩,⟨Z2870,Z5982,Z2870,Z2870⟩⟩,⟨⟨(R Z588 u44 44),Z3861,Z6706,(R Z588 u44 44)⟩,⟨(R u26 Z1297 26),(R Z4888 u106 106),Z7664,(R u26 Z1297 26)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5463 u87 87) u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3073,Z6099,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3260 127),Z6256,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4308,(R (R Z6990 u94 94) u118 118),(R u79 Z755 79)⟩,⟨Z1503,(R Z5062 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z5731 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3501,Z6456,Z247⟩,⟨(R u24 Z982 24),(R Z4656 u106 106),(R Z7170 u118 118),(R u24 Z982 24)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5205,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2681 100),(R Z5842 u106 106),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3708,Z6591,(R u65 Z440 65)⟩,⟨(R u24 Z1136 24),(R Z4800 u87 87),(R Z7432 u118 118),(R u24 Z1136 24)⟩,⟨(R Z2080 u102 102),(R Z5370 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2927 49),Z6007,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z612,Z3959,Z6738,Z612⟩,⟨(R u26 Z1313 26),Z4916,(R (R Z7695 u94 94) u118 118),(R u26 Z1313 26)⟩,⟨Z2329,(R Z5495 u87 87),Z2329,Z2329⟩,⟨(R u108 Z3111 108),Z6131,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3292 127),Z6302,(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z4366 u87 87),(R Z7051 u118 118),(R u79 Z789 79)⟩,⟨Z1520,(R (R (R Z5093 u38 38) u87 87) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2540 113),(R Z5749 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3572,Z6490,(R Z296 u102 102)⟩,⟨Z1011,Z4716,(R Z7227 u94 94),Z1011⟩,⟨Z1886,(R (R Z5249 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z5870,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u26 Z478 26),Z3758,(R Z6623 u118 118),(R u26 Z478 26)⟩,⟨(R u24 Z1197 24),Z4837,(R Z7581 u94 94),(R u24 Z1197 24)⟩,⟨(R Z2131 u106 106),(R Z5402 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2969 26),Z6032,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z671,Z4038,(R Z6782 u94 94),Z671⟩,⟨Z1390,(R (R (R Z4957 u38 38) u87 87) u102 102),(R (R Z7732 u94 94) u118 118),Z1390⟩,⟨Z2358,(R (R Z5601 u96 96) u106 106),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6162 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3203,Z6199,(R u1 Z18 1)⟩,⟨(R Z718 u94 94),Z4121,Z6873,(R Z718 u94 94)⟩,⟨Z1412,(R Z5011 u96 96),Z7793,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u100 Z177 100),Z3372,Z6347,(R u100 Z177 100)⟩,⟨Z913,(R Z4524 u96 96),(R Z7118 u94 94),Z913⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3639,Z6535,(R u24 Z359 24)⟩,⟨(R Z1075 u87 87),(R Z4757 u96 96),Z7275,(R Z1075 u87 87)⟩,⟨Z2002,(R Z5314 u87 87),Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z5958,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3816,Z6672,(R u79 Z550 79)⟩,⟨(R Z1283 u90 90),(R (R Z4873 u38 38) u102 102),Z7645,(R Z1283 u90 90)⟩,⟨(R Z2210 u44 44),(R Z5449 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3025 63),Z6072,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6231,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R (R Z4220 u38 38) u102 102),(R Z6944 u118 118),(R u79 Z743 79)⟩,⟨Z1468,(R Z5041 u106 106),Z1468,Z1468⟩,⟨(R u108 Z2492 108),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R u1 Z212 1),Z3458,Z6438,(R u1 Z212 1)⟩,⟨Z970,(R (R Z4608 u38 38) u102 102),Z7146,Z970⟩,⟨(R u100 Z1796 100),Z5186,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2654,Z5823,Z2654,Z2654⟩⟩,⟨⟨(R Z402 u88 88),Z3686,(R Z6564 u118 118),(R Z402 u88 88)⟩,⟨Z1095,Z4781,(R Z7343 u94 94),Z1095⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5354 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2877 24),(R Z5988 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z593,Z3868,(R Z6711 u118 118),Z593⟩,⟨(R u26 Z1301 26),Z4893,Z7670,(R u26 Z1301 26)⟩,⟨Z2295,(R (R (R Z5476 u38 38) u87 87) u102 102),Z2295,Z2295⟩,⟨Z3086,Z6104,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3264,Z6268,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R Z4324 u87 87),(R Z6999 u118 118),(R u15 Z760 15)⟩,⟨(R u26 Z1507 26),Z5075,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2528 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3525,Z6464,(R Z271 u38 38)⟩,⟨Z986,(R Z4664 u106 106),(R Z7177 u94 94),Z986⟩,⟨(R u100 Z1856 100),(R Z5210 u87 87),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2686,(R Z5847 u106 106),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z449 65),Z3718,Z6598,(R u65 Z449 65)⟩,⟨(R u24 Z1185 24),(R (R Z4806 u87 87) u106 106),(R Z7441 u94 94),(R u24 Z1185 24)⟩,⟨Z2089,(R (R (R Z5383 u38 38) u102 102) u106 106),Z2089,Z2089⟩,⟨(R u113 Z2940 113),Z6016,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z633 15),Z3986,Z6747,(R u15 Z633 15)⟩,⟨Z1349,Z4921,(R (R Z7710 u94 94) u118 118),Z1349⟩,⟨Z2339,(R Z5500 u87 87),Z2339,Z2339⟩,⟨(R u108 Z3116 108),Z6136,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3298 127),Z6310,(R u65 Z118 65)⟩,⟨Z811,Z4440,Z7062,Z811⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5099 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z300,Z3589,(R Z6496 u94 94),Z300⟩,⟨(R Z1019 u88 88),Z4733,(R Z7236 u118 118),(R Z1019 u88 88)⟩,⟨(R Z1893 u38 38),(R Z5265 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2717 49),Z5882,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z506 u90 90),Z3762,Z6632,(R Z506 u90 90)⟩,⟨(R u24 Z1201 24),Z4846,Z7604,(R u24 Z1201 24)⟩,⟨Z2141,Z5413,Z2141,Z2141⟩,⟨(R u26 Z2980 26),Z6038,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z686,Z4056,Z6819,Z686⟩,⟨(R u26 Z1395 26),(R Z4963 u87 87),Z7747,(R u26 Z1395 26)⟩,⟨Z2367,(R Z5606 u96 96),Z2367,Z2367⟩,⟨(R u127 Z3166 127),Z6167,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3225 u94 94) u118 118),Z6206,(R u65 Z22 65)⟩,⟨(R Z722 u94 94),(R (R Z4156 u38 38) u102 102),(R Z6881 u118 118),(R Z722 u94 94)⟩,⟨Z1429,(R (R Z5024 u38 38) u102 102),Z7814,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5659 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z181,Z3380,(R Z6406 u94 94),Z181⟩,⟨Z922,(R Z4536 u96 96),(R Z7122 u94 94),Z922⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5160 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z366,Z3645,Z6540,Z366⟩,⟨(R u24 Z1079 24),Z4763,Z7287,(R u24 Z1079 24)⟩,⟨Z2022,(R Z5319 u87 87),Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z5963,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3830,(R Z6695 u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1289 26),Z4877,(R Z7650 u118 118),(R u26 Z1289 26)⟩,⟨Z2229,(R Z5453 u87 87),Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6088,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),Z6242,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),(R Z4256 u87 87),Z6973,(R u79 Z747 79)⟩,⟨Z1490,Z5047,Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,Z6445,(R u65 Z226 65)⟩,⟨Z974,(R (R Z4620 u38 38) u102 102),Z7155,Z974⟩,⟨Z1817,Z5191,Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z5828,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z406,Z3691,Z6571,Z406⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4788 u96 96),Z7356,(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2062 100),Z5360,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2907 u88 88) u118 118),Z5994,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u108 Z601 108),Z3878,Z6719,(R u108 Z601 108)⟩,⟨(R u26 Z1305 26),Z4899,Z7677,(R u26 Z1305 26)⟩,⟨Z2304,(R (R (R Z5480 u38 38) u87 87) u102 102),Z2304,Z2304⟩,⟨(R Z3094 u44 44),Z6112,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3268 63),Z6282,Z87⟩,⟨(R u15 Z764 15),(R Z4340 u87 87),Z7035,(R u15 Z764 15)⟩,⟨(R u26 Z1512 26),(R Z5081 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2532 113),(R Z5741 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z276,Z3546,Z6472,Z276⟩,⟨Z990,Z4680,(R Z7191 u94 94),Z990⟩,⟨(R u100 Z1860 100),(R Z5219 u87 87),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2690 100),Z5853,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z459,Z3733,Z6607,Z459⟩,⟨(R u24 Z1189 24),(R Z4811 u87 87),(R Z7472 u118 118),(R u24 Z1189 24)⟩,⟨Z2107,(R (R Z5387 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6022 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4004,Z6760,(R u79 Z646 79)⟩,⟨Z1366,(R (R Z4928 u38 38) u102 102),(R Z7717 u94 94),Z1366⟩,⟨Z2345,(R Z5505 u87 87),Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6146,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z139,Z3319,Z6316,Z139⟩,⟨(R u49 (R u1 Z831 1) 49),Z4460,Z7081,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5124,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3601,(R Z6508 u94 94),(R u15 Z315 15)⟩,⟨Z1023,(R Z4740 u96 96),(R Z7240 u94 94),Z1023⟩,⟨Z1912,(R (R (R Z5278 u38 38) u102 102) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z5915,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3767,(R Z6648 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R u24 Z1208 24),(R Z4851 u96 96),(R Z7630 u118 118),(R u24 Z1208 24)⟩,⟨Z2145,Z5417,Z2145,Z2145⟩,⟨Z2992,Z6052,Z2992,Z2992⟩⟩,⟨⟨Z691,(R (R Z4086 u38 38) u102 102),(R Z6827 u118 118),Z691⟩,⟨Z1399,(R Z4984 u106 106),Z7753,Z1399⟩,⟨Z2377,(R (R Z5622 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3186,Z6174,Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,Z6188,(R u1 Z5 1)⟩,⟨Z702,Z4100,Z6842,Z702⟩,⟨Z1404,(R Z5004 u96 96),(R Z7764 u118 118),Z1404⟩,⟨(R (R Z2396 u102 102) u106 106),Z5639,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩⟩,⟨⟨(R Z164 u36 36),Z3326,Z6338,(R Z164 u36 36)⟩,⟨Z864,Z4498,(R Z7107 u94 94),Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3618,(R Z6524 u94 94),(R u79 Z335 79)⟩,⟨Z1057,Z4748,Z7251,Z1057⟩,⟨Z1923,(R Z5285 u106 106),Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z5939,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z519 15),Z3794,Z6663,(R u15 Z519 15)⟩,⟨Z1251,(R Z4856 u96 96),(R Z7635 u94 94),Z1251⟩,⟨Z2156,(R Z5440 u87 87),Z2156,Z2156⟩,⟨(R (R Z3015 u90 90) u106 106),Z6062,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3232 63),Z6220,(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4188,Z6900,(R u15 Z731 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5029 u106 106),Z7841,(R (R Z1443 u90 90) u96 96)⟩,⟨Z2469,(R (R Z5677 u38 38) u102 102),Z2469,Z2469⟩⟩,⟨⟨(R u100 Z187 100),Z3434,Z6414,(R u100 Z187 100)⟩,⟨Z951,(R Z4552 u96 96),Z7130,Z951⟩,⟨Z1782,Z5166,Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z380,Z3663,Z6555,Z380⟩,⟨(R u24 Z1087 24),(R Z4769 u87 87),(R Z7296 u94 94),(R u24 Z1087 24)⟩,⟨Z2029,(R Z5326 u87 87),Z2029,Z2029⟩,⟨(R Z2855 u87 87),Z5972,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z579,Z3858,(R Z6702 u118 118),Z579⟩,⟨(R u26 Z1294 26),(R Z4883 u106 106),Z7660,(R u26 Z1294 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5460 u87 87) u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6095 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),(R Z6252 u94 94),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),(R Z4286 u106 106),Z6981,(R u79 Z752 79)⟩,⟨Z1499,Z5053,Z1499,Z1499⟩,⟨(R u49 Z2517 49),(R Z5726 u96 96),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3495,(R Z6452 u94 94),(R u65 Z238 65)⟩,⟨Z979,Z4636,Z7162,Z979⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5201 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2678,(R Z5839 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z426 1),Z3699,Z6587,(R u1 Z426 1)⟩,⟨(R u24 Z1130 24),Z4796,Z7422,(R u24 Z1130 24)⟩,⟨(R u100 Z2074 100),(R Z5367 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2912,Z6000,Z2912,Z2912⟩⟩,⟨⟨(R u108 Z607 108),Z3883,(R Z6729 u118 118),(R u108 Z607 108)⟩,⟨(R u26 Z1310 26),(R Z4906 u87 87),(R Z7690 u94 94),(R u26 Z1310 26)⟩,⟨Z2318,(R (R Z5491 u87 87) u106 106),Z2318,Z2318⟩,⟨(R u108 Z3105 108),(R Z6126 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3273 63),Z6292,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),(R Z4358 u87 87),Z7046,(R u79 Z785 79)⟩,⟨(R u26 Z1517 26),Z5087,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2537 113),(R Z5746 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z290,Z3566,(R Z6486 u118 118),Z290⟩,⟨Z1005,Z4708,Z7220,Z1005⟩,⟨(R u100 Z1867 100),Z5244,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2700,Z5864,Z2700,Z2700⟩⟩,⟨⟨Z472,Z3745,Z6619,Z472⟩,⟨(R u24 Z1194 24),Z4834,(R Z7576 u118 118),(R u24 Z1194 24)⟩,⟨Z2125,(R Z5399 u106 106),Z2125,Z2125⟩,⟨Z2961,Z6028,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z658 79),Z4032,Z6775,(R u79 Z658 79)⟩,⟨Z1381,(R (R Z4943 u38 38) u102 102),(R Z7729 u94 94),Z1381⟩,⟨Z2352,(R (R Z5589 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6158,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3199,Z6195,(R u1 Z9 1)⟩,⟨Z710,Z4112,Z6866,Z710⟩,⟨(R u26 Z1408 26),(R Z5008 u96 96),Z7781,(R u26 Z1408 26)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5650,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩⟩,⟨⟨Z173,Z3353,(R Z6343 u118 118),Z173⟩,⟨Z906,(R (R (R Z4518 u38 38) u96 96) u102 102),Z7115,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u118 118),(R (R Z5802 u38 38) u102 102),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨Z353,Z3633,(R Z6530 u94 94),Z353⟩,⟨(R Z1071 u87 87),(R Z4753 u87 87),Z7256,(R Z1071 u87 87)⟩,⟨Z1989,Z5299,Z1989,Z1989⟩,⟨(R Z2778 u38 38),Z5954,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z543 79),Z3810,Z6669,(R u79 Z543 79)⟩,⟨Z1277,(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z7640 u94 94),Z1277⟩,⟨Z2189,(R (R (R Z5445 u38 38) u87 87) u102 102),Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6067,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3239 63),(R Z6227 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z4208,(R Z6921 u94 94),(R u15 Z737 15)⟩,⟨Z1447,(R Z5037 u106 106),Z1447,Z1447⟩,⟨Z2478,Z5702,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z201 1),Z3452,Z6428,(R u1 Z201 1)⟩,⟨(R Z966 u87 87),(R (R Z4600 u38 38) u102 102),Z7136,(R Z966 u87 87)⟩,⟨(R Z1787 u36 36),(R Z5175 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R Z5819 u106 106),Z2645,Z2645⟩⟩,⟨⟨Z394,Z3670,Z6560,Z394⟩,⟨(R u24 Z1091 24),(R Z4777 u106 106),Z7333,(R u24 Z1091 24)⟩,⟨Z2040,Z5348,Z2040,Z2040⟩,⟨Z2871,Z5984,Z2871,Z2871⟩⟩,⟨⟨(R Z589 u44 44),Z3863,Z6707,(R Z589 u44 44)⟩,⟨(R u26 Z1298 26),Z4889,(R Z7665 u118 118),(R u26 Z1298 26)⟩,⟨(R u108 Z2287 108),(R (R (R Z5473 u38 38) u87 87) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3075,Z6100,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3261 127),Z6260,(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4310,(R Z6991 u94 94),(R u79 Z757 79)⟩,⟨Z1504,(R (R Z5064 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R (R Z5734 u96 96) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z268,Z3505,Z6458,Z268⟩,⟨(R u24 Z983 24),(R Z4657 u106 106),Z7171,(R u24 Z983 24)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5206,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2682,(R Z5843 u106 106),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3710,Z6592,(R u65 Z441 65)⟩,⟨Z1155,(R Z4801 u87 87),Z7433,Z1155⟩,⟨Z2083,(R Z5371 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6008,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z618,Z3976,Z6742,Z618⟩,⟨(R u26 Z1314 26),Z4917,(R Z7696 u94 94),(R u26 Z1314 26)⟩,⟨Z2330,(R Z5496 u87 87),Z2330,Z2330⟩,⟨Z3112,Z6132,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3293 127),Z6304,(R u65 Z115 65)⟩,⟨(R u79 Z791 79),(R Z4368 u87 87),Z7052,(R u79 Z791 79)⟩,⟨Z1524,(R Z5094 u87 87),Z1524,Z1524⟩,⟨Z2541,(R Z5750 u96 96),Z2541,Z2541⟩⟩,⟨⟨(R Z297 u102 102),Z3575,Z6492,(R Z297 u102 102)⟩,⟨Z1012,Z4720,Z7231,Z1012⟩,⟨Z1887,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1887,Z1887⟩,⟨(R u49 Z2707 49),Z5872,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z481,Z3759,(R Z6624 u118 118),Z481⟩,⟨(R u24 Z1198 24),(R Z4838 u96 96),(R (R Z7586 u94 94) u118 118),(R u24 Z1198 24)⟩,⟨(R Z2133 u106 106),Z5409,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,Z6034,Z2977,Z2977⟩⟩,⟨⟨Z677,Z4040,(R Z6791 u118 118),Z677⟩,⟨Z1392,(R Z4958 u87 87),Z7737,Z1392⟩,⟨Z2360,(R Z5602 u96 96),Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6163 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,Z6200,(R u65 Z19 65)⟩,⟨Z719,Z4128,Z6878,Z719⟩,⟨Z1413,(R (R Z5021 u38 38) u102 102),Z7802,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5656 u96 96) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z178,Z3373,Z6348,Z178⟩,⟨(R Z914 u90 90),(R Z4529 u96 96),(R Z7119 u94 94),(R Z914 u90 90)⟩,⟨Z1712,(R (R Z5157 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z360,Z3641,Z6536,Z360⟩,⟨Z1076,(R (R Z4759 u38 38) u102 102),(R Z7276 u118 118),Z1076⟩,⟨Z2003,(R Z5315 u87 87),Z2003,Z2003⟩,⟨(R u63 Z2815 63),Z5959,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3817,Z6690,(R u79 Z551 79)⟩,⟨(R Z1285 u90 90),(R (R Z4874 u38 38) u102 102),Z7646,(R Z1285 u90 90)⟩,⟨(R Z2212 u44 44),(R Z5450 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z6079,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z6232,(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R Z4225 u106 106),Z6970,(R u79 Z744 79)⟩,⟨Z1469,Z5042,Z1469,Z1469⟩,⟨(R u108 Z2497 108),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3460,Z6440,(R u1 Z213 1)⟩,⟨(R u24 Z971 24),(R (R Z4612 u38 38) u102 102),Z7151,(R u24 Z971 24)⟩,⟨(R u100 Z1798 100),Z5187,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2656,Z5824,Z2656,Z2656⟩⟩,⟨⟨(R Z403 u88 88),Z3688,Z6566,(R Z403 u88 88)⟩,⟨Z1096,(R Z4784 u87 87),(R Z7346 u94 94),Z1096⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5356 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),Z5990,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u108 Z595 108),Z3873,(R Z6712 u118 118),(R u108 Z595 108)⟩,⟨(R u26 Z1302 26),Z4894,(R Z7671 u118 118),(R u26 Z1302 26)⟩,⟨Z2300,(R (R (R Z5477 u38 38) u87 87) u102 102),Z2300,Z2300⟩,⟨Z3089,Z6106,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3265 63),Z6272,(R u65 Z69 65)⟩,⟨(R u15 Z761 15),(R (R Z4326 u87 87) u96 96),(R Z7020 u118 118),(R u15 Z761 15)⟩,⟨Z1508,Z5076,Z1508,Z1508⟩,⟨(R u113 Z2529 113),(R Z5738 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3536,Z6466,(R Z272 u38 38)⟩,⟨(R u24 Z987 24),(R Z4668 u106 106),Z7184,(R u24 Z987 24)⟩,⟨(R u100 Z1857 100),(R (R Z5211 u87 87) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2687 100),(R Z5848 u106 106),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3719,Z6599,(R u65 Z450 65)⟩,⟨(R u24 Z1186 24),(R Z4807 u87 87),(R (R Z7442 u94 94) u118 118),(R u24 Z1186 24)⟩,⟨Z2095,(R (R Z5384 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6018,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3988,Z6748,(R u15 Z634 15)⟩,⟨Z1350,(R Z4922 u87 87),(R Z7714 u94 94),Z1350⟩,⟨Z2342,(R Z5502 u87 87),Z2342,Z2342⟩,⟨(R u108 Z3117 108),Z6139,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3316 u96 96),Z6311,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4444 u106 106),(R Z7066 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5100 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3591,(R Z6498 u94 94),(R u15 Z302 15)⟩,⟨Z1020,Z4735,Z7237,Z1020⟩,⟨(R Z1894 u38 38),(R Z5266 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z5886,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3763,Z6638,(R Z507 u106 106)⟩,⟨(R u24 Z1202 24),Z4847,Z7614,(R u24 Z1202 24)⟩,⟨Z2142,Z5414,Z2142,Z2142⟩,⟨(R u26 Z2981 26),Z6040,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z688,Z4058,Z6822,Z688⟩,⟨(R u26 Z1396 26),(R Z4964 u87 87),Z7748,(R u26 Z1396 26)⟩,⟨(R Z2369 u38 38),(R Z5607 u96 96),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3175,Z6168,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3226 u94 94),Z6208,(R u65 Z23 65)⟩,⟨(R Z723 u94 94),Z4160,Z6882,(R Z723 u94 94)⟩,⟨Z1430,(R (R Z5025 u38 38) u102 102),Z7819,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5660 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3395,(R Z6408 u94 94),(R u100 Z183 100)⟩,⟨Z934,(R Z4538 u96 96),(R Z7124 u94 94),Z934⟩,⟨(R Z1736 u36 36),(R (R Z5161 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3647,Z6544,(R u24 Z369 24)⟩,⟨(R u24 Z1080 24),Z4764,(R Z7288 u118 118),(R u24 Z1080 24)⟩,⟨Z2024,(R (R Z5320 u87 87) u106 106),Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z5964,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z565,Z3842,(R Z6696 u118 118),Z565⟩,⟨(R u26 Z1290 26),Z4878,Z7651,(R u26 Z1290 26)⟩,⟨Z2241,(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6090,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z6244,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4262,Z6974,(R u79 Z748 79)⟩,⟨(R Z1494 u94 94),Z5048,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2510 49),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3467,Z6446,(R u65 Z227 65)⟩,⟨(R u24 Z975 24),(R Z4621 u106 106),(R Z7156 u118 118),(R u24 Z975 24)⟩,⟨(R u100 Z1845 100),(R Z5193 u87 87),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2669,Z5833,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z414 1),Z3692,Z6572,(R u1 Z414 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4790 u38 38) u102 102),Z7361,(R (R Z1125 u88 88) u118 118)⟩,⟨(R u100 Z2063 100),Z5361,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z2908 u88 88) u118 118),Z5995,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z602,Z3879,(R Z6720 u94 94),Z602⟩,⟨(R u26 Z1306 26),Z4900,Z7682,(R u26 Z1306 26)⟩,⟨Z2312,(R Z5484 u87 87),Z2312,Z2312⟩,⟨(R Z3095 u44 44),Z6118,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3269 63),Z6284,Z88⟩,⟨(R u15 Z765 15),(R (R Z4344 u87 87) u106 106),Z7040,(R u15 Z765 15)⟩,⟨(R u26 Z1513 26),Z5082,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2533 113),(R Z5742 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z281,Z3547,Z6478,Z281⟩,⟨Z998,Z4684,(R Z7200 u118 118),Z998⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5220 u87 87),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2691,Z5855,Z2691,Z2691⟩⟩,⟨⟨(R u26 Z462 26),Z3735,Z6608,(R u26 Z462 26)⟩,⟨(R u24 Z1190 24),(R Z4812 u87 87),Z7478,(R u24 Z1190 24)⟩,⟨Z2108,(R (R Z5388 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6023 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4008 u96 96),Z6761,(R u79 Z647 79)⟩,⟨Z1367,Z4934,(R Z7719 u94 94),Z1367⟩,⟨Z2347,(R Z5506 u87 87),Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6147,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z6318,Z141⟩,⟨(R u113 (R u65 Z847 65) 113),Z4468,Z7095,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u24 Z1617 24),(R Z5127 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2549 49),(R (R Z5794 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3613,(R Z6512 u94 94),(R u15 Z318 15)⟩,⟨Z1038,(R (R Z4742 u38 38) u102 102),(R Z7241 u94 94),Z1038⟩,⟨(R Z1918 u102 102),(R (R Z5281 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z5918,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3769,Z6649,(R (R Z511 u90 90) u106 106)⟩,⟨Z1235,(R (R Z4852 u96 96) u106 106),Z7631,Z1235⟩,⟨Z2146,(R Z5431 u87 87),Z2146,Z2146⟩,⟨Z3002,Z6054,Z3002,Z3002⟩⟩,⟨⟨Z692,(R (R Z4088 u38 38) u102 102),Z6828,Z692⟩,⟨Z1400,Z4988,Z7755,Z1400⟩,⟨Z2378,(R (R Z5623 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3187,Z6176,Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3196,(R Z6190 u94 94),(R u1 Z6 1)⟩,⟨Z704,Z4104,Z6844,Z704⟩,⟨(R u26 Z1405 26),(R (R Z5005 u96 96) u106 106),Z7765,(R u26 Z1405 26)⟩,⟨(R Z2397 u106 106),Z5643,(R Z2397 u106 106),(R Z2397 u106 106)⟩⟩,⟨⟨(R Z165 u36 36),Z3327,Z6339,(R Z165 u36 36)⟩,⟨Z887,Z4500,Z7108,Z887⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3619,(R (R Z6526 u94 94) u118 118),(R u79 Z341 79)⟩,⟨Z1058,Z4749,Z7253,Z1058⟩,⟨Z1977,(R Z5292 u106 106),Z1977,Z1977⟩,⟨Z2775,Z5942,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z525 15),Z3795,Z6664,(R u15 Z525 15)⟩,⟨Z1254,(R Z4857 u96 96),(R Z7636 u94 94),Z1254⟩,⟨(R Z2157 u44 44),(R Z5441 u87 87),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6063,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3233 63),Z6222,(R u65 Z29 65)⟩,⟨(R u15 Z734 15),Z4190,Z6902,(R u15 Z734 15)⟩,⟨(R Z1444 u90 90),Z5030,(R Z7852 u118 118),(R Z1444 u90 90)⟩,⟨(R Z2475 u44 44),(R (R Z5678 u38 38) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z188,Z3437,Z6416,Z188⟩,⟨Z952,(R (R Z4592 u38 38) u102 102),Z7131,Z952⟩,⟨Z1783,Z5168,Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z383,Z3665,Z6556,Z383⟩,⟨(R u24 Z1088 24),Z4771,(R Z7305 u118 118),(R u24 Z1088 24)⟩,⟨Z2030,(R Z5341 u96 96),Z2030,Z2030⟩,⟨Z2859,Z5978,Z2859,Z2859⟩⟩,⟨⟨Z586,Z3859,(R Z6703 u118 118),Z586⟩,⟨(R u26 Z1295 26),(R Z4885 u106 106),Z7661,(R u26 Z1295 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5461 u87 87) u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3068,(R Z6096 u118 118),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3258 127),Z6254,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R Z4288 u106 106),(R Z6982 u94 94),(R u79 Z753 79)⟩,⟨(R u26 Z1501 26),Z5054,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),(R Z5728 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3496,Z6454,(R u65 Z239 65)⟩,⟨Z980,Z4648,Z7167,Z980⟩,⟨(R u100 Z1850 100),Z5202,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2679 100),(R Z5840 u106 106),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3701,Z6588,(R u65 Z434 65)⟩,⟨(R u24 Z1133 24),Z4797,(R Z7423 u94 94),(R u24 Z1133 24)⟩,⟨(R u100 Z2075 100),(R Z5368 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u49 Z2920 49),Z6002,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z608,Z3885,Z6731,Z608⟩,⟨(R u26 Z1311 26),(R Z4910 u96 96),(R Z7693 u94 94),(R u26 Z1311 26)⟩,⟨Z2319,(R (R Z5492 u87 87) u106 106),Z2319,Z2319⟩,⟨(R u108 Z3107 108),(R Z6128 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3274 63),Z6298,(R u1 Z101 1)⟩,⟨(R u79 Z786 79),(R Z4360 u87 87),Z7047,(R u79 Z786 79)⟩,⟨(R u26 Z1518 26),(R Z5090 u87 87),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2538 113),(R Z5747 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z294,Z3569,(R Z6487 u118 118),Z294⟩,⟨Z1006,Z4712,(R Z7225 u118 118),Z1006⟩,⟨Z1871,Z5245,Z1871,Z1871⟩,⟨(R u49 Z2701 49),Z5867,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z474,Z3746,Z6620,Z474⟩,⟨(R u24 Z1195 24),Z4835,Z7577,(R u24 Z1195 24)⟩,⟨Z2128,(R Z5400 u106 106),Z2128,Z2128⟩,⟨Z2965,Z6030,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z659 79),Z4034,Z6776,(R u79 Z659 79)⟩,⟨Z1388,Z4949,(R (R Z7730 u94 94) u118 118),Z1388⟩,⟨Z2354,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6159,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3200,Z6196,(R u1 Z12 1)⟩,⟨Z712,Z4116,(R Z6867 u118 118),Z712⟩,⟨(R u26 Z1410 26),(R Z5009 u96 96),Z7783,(R u26 Z1410 26)⟩,⟨Z2401,Z5651,Z2401,Z2401⟩⟩,⟨⟨(R u100 Z174 100),Z3357,(R Z6344 u118 118),(R u100 Z174 100)⟩,⟨(R Z911 u90 90),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z7116 u118 118),(R Z911 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5145 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R (R Z5803 u38 38) u102 102),Z2594,Z2594⟩⟩,⟨⟨Z354,Z3635,(R Z6532 u94 94),Z354⟩,⟨(R Z1072 u87 87),Z4755,(R Z7263 u118 118),(R Z1072 u87 87)⟩,⟨Z1990,Z5303,Z1990,Z1990⟩,⟨(R Z2779 u38 38),Z5955,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z544 79),Z3811,Z6670,(R u79 Z544 79)⟩,⟨Z1280,(R (R Z4870 u38 38) u102 102),(R (R Z7641 u94 94) u118 118),Z1280⟩,⟨Z2203,(R (R Z5447 u87 87) u106 106),Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z6068,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3242 63),(R Z6228 u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R Z4212 u96 96),(R Z6930 u118 118),(R u15 Z741 15)⟩,⟨Z1452,(R Z5038 u106 106),Z1452,Z1452⟩,⟨(R Z2479 u44 44),Z5704,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,Z6434,(R u1 Z206 1)⟩,⟨Z967,(R (R Z4604 u38 38) u102 102),Z7139,Z967⟩,⟨(R Z1788 u36 36),(R Z5177 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R Z5820 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R Z400 u88 88),Z3680,(R Z6562 u118 118),(R Z400 u88 88)⟩,⟨(R u24 Z1092 24),Z4778,Z7340,(R u24 Z1092 24)⟩,⟨Z2050,Z5350,Z2050,Z2050⟩,⟨(R u24 Z2872 24),(R Z5986 u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z590 u44 44),Z3864,Z6708,(R Z590 u44 44)⟩,⟨(R u26 Z1299 26),Z4890,Z7667,(R u26 Z1299 26)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R (R Z5474 u38 38) u87 87) u102 102) u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3080,Z6102,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3262 127),Z6262,(R u65 Z66 65)⟩,⟨Z758,Z4312,Z6994,Z758⟩,⟨(R u26 Z1505 26),(R Z5066 u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2526 113),(R (R Z5735 u96 96) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3517,Z6460,(R Z269 u38 38)⟩,⟨Z984,(R Z4658 u106 106),(R Z7172 u118 118),Z984⟩,⟨(R u100 Z1854 100),Z5207,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2683 100),(R Z5845 u106 106),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R Z6595 u118 118),(R u65 Z446 65)⟩,⟨(R u24 Z1183 24),(R (R Z4802 u87 87) u96 96),(R Z7434 u94 94),(R u24 Z1183 24)⟩,⟨Z2084,(R Z5372 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z6014,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3980,Z6745,(R u15 Z621 15)⟩,⟨Z1341,Z4918,(R (R Z7703 u94 94) u118 118),Z1341⟩,⟨Z2331,(R Z5498 u87 87),Z2331,Z2331⟩,⟨(R u108 Z3113 108),Z6134,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3295 127),(R Z6306 u94 94),(R u65 Z116 65)⟩,⟨(R u79 Z793 79),(R Z4426 u96 96),(R Z7057 u94 94),(R u79 Z793 79)⟩,⟨Z1553,(R (R Z5095 u87 87) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z5751 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3578,(R Z6494 u94 94),(R Z298 u102 102)⟩,⟨(R Z1017 u88 88),Z4724,Z7234,(R Z1017 u88 88)⟩,⟨Z1891,(R Z5260 u96 96),Z1891,Z1891⟩,⟨(R u49 Z2712 49),Z5874,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z486,Z3760,Z6627,Z486⟩,⟨(R u24 Z1199 24),Z4843,(R Z7587 u94 94),(R u24 Z1199 24)⟩,⟨(R Z2134 u106 106),Z5411,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2978 26),Z6035,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z679,Z4044,Z6817,Z679⟩,⟨Z1393,(R Z4960 u87 87),Z7740,Z1393⟩,⟨Z2361,(R Z5604 u96 96),Z2361,Z2361⟩,⟨(R u127 Z3164 127),(R Z6164 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3215,Z6202,(R u65 Z20 65)⟩,⟨(R Z720 u94 94),(R Z4132 u87 87),(R Z6879 u118 118),(R Z720 u94 94)⟩,⟨Z1414,(R (R (R Z5022 u38 38) u102 102) u106 106),Z7804,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5657 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z179,Z3375,Z6402,Z179⟩,⟨(R Z915 u90 90),(R Z4531 u96 96),(R Z7120 u94 94),(R Z915 u90 90)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z364,Z3642,Z6538,Z364⟩,⟨(R u24 Z1077 24),Z4760,Z7277,(R u24 Z1077 24)⟩,⟨Z2006,(R (R Z5316 u87 87) u96 96),Z2006,Z2006⟩,⟨(R u63 Z2820 63),Z5960,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3823,Z6691,(R u79 Z555 79)⟩,⟨(R Z1286 u90 90),(R (R Z4875 u38 38) u102 102),Z7648,(R Z1286 u90 90)⟩,⟨(R Z2214 u44 44),(R Z5451 u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6080,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6234,(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4240,(R Z6971 u94 94),(R u79 Z745 79)⟩,⟨Z1470,Z5043,Z1470,Z1470⟩,⟨(R u108 Z2498 108),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,(R Z6442 u118 118),(R u65 Z221 65)⟩,⟨Z972,(R (R Z4616 u38 38) u102 102),Z7152,Z972⟩,⟨(R u100 Z1800 100),Z5189,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,Z5826,Z2658,Z2658⟩⟩,⟨⟨(R Z404 u88 88),Z3689,Z6567,(R Z404 u88 88)⟩,⟨Z1108,Z4786,(R Z7349 u94 94),Z1108⟩,⟨(R Z2055 u36 36),Z5358,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2880,Z5991,Z2880,Z2880⟩⟩,⟨⟨Z599,Z3874,Z6713,Z599⟩,⟨(R u26 Z1303 26),Z4895,Z7672,(R u26 Z1303 26)⟩,⟨Z2302,(R (R (R Z5478 u38 38) u87 87) u102 102),Z2302,Z2302⟩,⟨(R Z3092 u44 44),Z6108,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3266 63),Z6278,(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R (R Z4328 u87 87) u96 96),Z7033,(R u15 Z762 15)⟩,⟨Z1510,(R Z5077 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z5739 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3542,Z6468,(R Z273 u38 38)⟩,⟨(R u24 Z988 24),(R Z4672 u106 106),Z7185,(R u24 Z988 24)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5213 u38 38) u87 87) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2688,(R Z5849 u106 106),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z452 65),Z3722,Z6600,(R u65 Z452 65)⟩,⟨(R u24 Z1187 24),(R Z4809 u87 87),(R Z7443 u94 94),(R u24 Z1187 24)⟩,⟨Z2096,(R (R Z5385 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6019,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z643,(R Z3990 u87 87),Z6752,Z643⟩,⟨Z1362,Z4924,(R Z7715 u94 94),Z1362⟩,⟨Z2343,(R Z5503 u87 87),Z2343,Z2343⟩,⟨Z3119,Z6140,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,Z6312,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4454,Z7067,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5101 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3593,(R Z6500 u94 94),(R u15 Z308 15)⟩,⟨(R Z1021 u88 88),(R Z4736 u87 87),(R Z7238 u94 94),(R Z1021 u88 88)⟩,⟨(R Z1896 u38 38),(R Z5267 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z5887,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3764,Z6640,(R (R Z508 u90 90) u106 106)⟩,⟨(R u24 Z1203 24),Z4848,(R Z7616 u118 118),(R u24 Z1203 24)⟩,⟨Z2143,Z5415,Z2143,Z2143⟩,⟨(R u26 Z2984 26),Z6044,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z689,(R Z4064 u87 87),Z6825,Z689⟩,⟨(R u26 Z1397 26),(R Z4965 u87 87),Z7751,(R u26 Z1397 26)⟩,⟨(R Z2372 u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3177,Z6170,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3227 u94 94) u118 118),Z6211,(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R Z4164 u106 106),(R Z6883 u118 118),(R u15 Z727 15)⟩,⟨Z1440,(R (R Z5026 u38 38) u102 102),Z7822,Z1440⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5661 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z184,Z3397,Z6410,Z184⟩,⟨Z935,(R Z4540 u96 96),(R Z7125 u94 94),Z935⟩,⟨(R Z1737 u38 38),(R (R Z5162 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z371,Z3649,Z6546,Z371⟩,⟨Z1082,Z4765,(R Z7290 u118 118),Z1082⟩,⟨Z2025,(R Z5323 u87 87),Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z5966,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z567,Z3845,Z6697,Z567⟩,⟨(R u26 Z1291 26),Z4879,Z7653,(R u26 Z1291 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5456 u87 87) u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3057 127),Z6091,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),Z6246,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R Z4270 u96 96),Z6975,(R u79 Z749 79)⟩,⟨(R Z1495 u94 94),Z5049,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,Z6447,(R u65 Z232 65)⟩,⟨(R u24 Z976 24),(R Z4624 u106 106),Z7157,(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5196,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2670 u36 36),Z5834,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3694,Z6576,(R u1 Z415 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4791,Z7387,(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2064,(R (R (R Z5364 u38 38) u96 96) u102 102),Z2064,Z2064⟩,⟨(R (R Z2909 u88 88) u118 118),Z5996,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u108 Z604 108),Z3880,Z6724,(R u108 Z604 108)⟩,⟨(R u26 Z1307 26),Z4901,(R Z7683 u118 118),(R u26 Z1307 26)⟩,⟨Z2313,(R Z5485 u87 87),Z2313,Z2313⟩,⟨(R Z3096 u44 44),Z6120,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3270 63),(R Z6286 u118 118),(R u1 Z89 1)⟩,⟨(R u15 Z766 15),(R Z4348 u87 87),Z7041,(R u15 Z766 15)⟩,⟨Z1514,Z5084,Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R Z5743 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z284,Z3550,Z6480,Z284⟩,⟨Z999,Z4692,Z7215,Z999⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5221 u87 87),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 Z2692 100),Z5856,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z463,Z3737,Z6615,Z463⟩,⟨(R u24 Z1191 24),Z4826,(R Z7486 u118 118),(R u24 Z1191 24)⟩,⟨Z2109,(R (R Z5389 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6024 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4016 u38 38) u102 102),(R Z6762 u118 118),(R u79 Z648 79)⟩,⟨Z1369,Z4935,(R Z7722 u94 94),Z1369⟩,⟨Z2348,(R Z5507 u87 87),Z2348,Z2348⟩,⟨(R u63 Z3138 63),Z6148,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨Z149,Z3321,Z6328,Z149⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4472 u96 96),(R Z7096 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u24 Z1620 24),(R (R Z5129 u38 38) u102 102),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2551 49),(R (R Z5795 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3614,(R Z6518 u94 94),(R u15 Z320 15)⟩,⟨Z1045,(R Z4744 u106 106),(R Z7245 u94 94),Z1045⟩,⟨(R Z1919 u102 102),(R (R Z5282 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z5922,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z512,Z3773,Z6652,Z512⟩,⟨(R u26 Z1236 26),(R Z4853 u96 96),(R Z7632 u118 118),(R u26 Z1236 26)⟩,⟨Z2153,(R (R Z5432 u87 87) u96 96),Z2153,Z2153⟩,⟨(R Z3012 u106 106),Z6056,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z693,Z4092,(R Z6829 u94 94),Z693⟩,⟨Z1401,Z4989,Z7756,Z1401⟩,⟨Z2384,(R Z5625 u106 106),Z2384,Z2384⟩,⟨Z3189,Z6182,Z3189,Z3189⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38306 ok38306)
