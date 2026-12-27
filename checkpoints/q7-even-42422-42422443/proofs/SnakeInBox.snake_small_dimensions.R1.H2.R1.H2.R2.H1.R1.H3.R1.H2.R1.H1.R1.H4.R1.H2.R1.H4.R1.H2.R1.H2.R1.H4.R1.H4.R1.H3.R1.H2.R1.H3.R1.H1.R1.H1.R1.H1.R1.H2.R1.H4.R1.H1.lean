import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30229 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 102265050841116) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 9127583752) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 765693304540315668) (lf 7584211047) (lf 7584211047))) (node (node (lf 109960357789828) (lf 3260771) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 12482723880) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 1826876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 972868785957175334) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 85771570872336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 8855337974269622157364) (lf 1515577) (lf 1515577)) (node (lf 123709890863261) (lf 6272640657369000624136) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727329235005) (lf 12348522552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 136347495235608) (lf 3959660571) (lf 3959660571)) (node (lf 918844288368394372) (lf 9298239987019668127816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986815079) (lf 7969660049559096819724) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 8707809066472044118084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 15302295684) (lf 113260167282716) (lf 15302295684) (lf 15302295684)) (node (lf 130305886871693) (lf 1004421473555382284) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 81370840268820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 1008918473160097832) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900407449987498056) (lf 1004418178912763974) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 882798990016872490) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 7379508356586416799760) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 828737102253850632) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 12348883000) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477269) (lf 1116992771199516696) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 9298140910026889052236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 8707664920497642422284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 972886378143219782) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 9150666010240467468316) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 1004410480183771174) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 972858890352525332) (lf 7986896947) (lf 7986896947))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299797) (lf 1117015860944044072) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 15838576703) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 134151828045866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626131) (lf 9298059812248247402512) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124061) (lf 9298059835337991585850) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 108858631045180) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 14362001432) (lf 121506840682637) (lf 121506840682637)) (node (lf 110514274869385) (lf 131955757547606) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1098955282677465100) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 120960775323736) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365901) (lf 927840484519739432) (lf 7315365901) (lf 7315365901)) (node (lf 981902380672499858) (lf 11946156082) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867109) (lf 11140562982) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 10469269532) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 112161863598126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 76974940848136) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 882803390479368242) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 900805692213133336) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 112163608428616) (lf 581699) (lf 581699)) (node (lf 1089999768121016514) (lf 129751499767816) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 1099008059235991612) (lf 17249050865) (lf 17249050865))) (node (node (lf 516111) (lf 927827290380107804) (lf 516111) (lf 516111)) (node (lf 99740291179273090748661770) (lf 9298167939321234718810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 8117540246923703418892) (lf 8389501005) (lf 8389501005)) (node (lf 3522861) (lf 9003074076237361938520) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 1319069) (lf 109961632350236) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 1062972116733624328) (lf 59928551710733) (lf 59928551710733)) (node (lf 110620845065368920025317422) (lf 801722101559345172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 1135009369000722472) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 129749620351036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9003074048749571244070) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 810727101253877776) (lf 10805715085) (lf 10805715085)) (node (lf 31339772715033) (lf 119858847760436) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008927827197264028) (lf 7969741112153366380552) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 114852675792889672658288700) (lf 107764488110136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 819754091852234776) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 8707836088069808390212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 117658213859356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 1099000914021089292) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171752) (lf 7748515297854340235284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 1089973376486105234) (lf 13825065000) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 136904298930377) (lf 13556768842) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 1062942977796046890) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 7896017190651223769104) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124557991190806554) (lf 123157516910646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517664) (lf 828737105206640648) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 8707836081472738623544) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 918844280247222296) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 9150666036628746534988) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 101164465455116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473689) (lf 118760812511306) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 837765192095219752) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 1004421475300212774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 765703200144965670) (lf 16577896691) (lf 16577896691))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 1135043453861691432) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 16376389748) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284696) (lf 1062942977796407338) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 98966046916740) (lf 9298077826646756917264) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107765) (lf 119859250413626) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 8707745983091911983112) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 14764703804) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 16643981336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 972888033719779464) (lf 131956025983066) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250187) (lf 882782499758440460) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 14764802140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209159) (lf 3277149) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351139265865924620) (lf 1080962874132037672) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1761367) (lf 1099000916571226162) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681396) (lf 1098969576328626214) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 702640708586242064) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 117659421818926) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 8707493781512778776584) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315707) (lf 115460666966066) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188949) (lf 1080949679992307736) (lf 31338296188949) (lf 31338296188949)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9002983960264349253640) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 8707755023276515573828) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 1116978477548240924) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 14965792828) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639757) (lf 990868890815528972) (lf 139104127639757) (lf 139104127639757)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 1843361) (lf 9150485866255372320796) (lf 1843361) (lf 1843361)) (node (lf 59929625468941) (lf 1004400582834143244) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 828743699323617300) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3211631) (lf 5033385995) (lf 5033385995)) (node (lf 32439284441139) (lf 981894675969933352) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348761) (lf 1004411581708681284) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 7748434245155675324458) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1008885487810969616) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 138550545711156) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232406172) (lf 765686707470549000) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 139105067245789) (lf 9002893914660080746552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 12080021528) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 123158993305676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 765688906493804556) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 9003002007648207601732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122437) (lf 3424585) (lf 1122437) (lf 1122437)) (node (lf 100067236438150) (lf 136349911810076) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472097464460) (lf 1004410478975811604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 909808495569223700) (lf 16175194349) (lf 16175194349))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 15033172008) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 14093639762) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306077753) (lf 7969876238833885413418) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 7379535378184181071888) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816283967642) (lf 9150593966940080570422) (lf 102816283967642) (lf 102816283967642)) (node (lf 141302345474265) (lf 9127297032) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007735) (lf 909834881834975292) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 1080973869248479256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745223) (lf 123159127523406) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 9002839847275296391180) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 134153975529546) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 102266259726474) (lf 11677319208) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668972421186) (lf 122606955495466) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 97867675353126) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379332) (lf 3473791) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622741) (lf 9150404811357684154414) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 1099008059235991615) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315055288) (lf 101167015591986) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838675991) (lf 131951059927056) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1098993765584617532) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 1117015860944044056) (lf 270363) (lf 270363)) (node (lf 118760746287240) (lf 136354475212896) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727060930667) (lf 111060070252556) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424553) (lf 16375513192) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 918834384642424872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038939215151126) (lf 14966784056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 8707745999584586399782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 918813493921251344) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 136351119769646) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441746460) (lf 6567707497755597504520) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 9298289549712696230074) (lf 129754318340146) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846089) (lf 100059182333976) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940561512800755778) (lf 123158724870216) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413)) (node (lf 2105569) (lf 8707773037675025088580) (lf 2105569) (lf 2105569))) (node (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127590605) (lf 9003074034455920082956) (lf 139104127590605) (lf 139104127590605)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 15369412741) (lf 8265060165114212745244) (lf 15369412741) (lf 15369412741)) (node (lf 130305886871749) (lf 1004411577950584844) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 882786895388966932) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 1135017065582231592) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769417) (lf 1062972120760156228) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 101166478721066) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 7379481334988652527632) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 9298167918430513791028) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 8707628889501600137224) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 111063023042616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 1135006070465789976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 9002776796880513089548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 118760544075846) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 9298140883638609985564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028197556295) (lf 1099000914557960212) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 129752305074196) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 1008923970718318632) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 14764728412) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 108863060230186) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331474) (lf 109960827043856) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1126002723126591642) (lf 7600959380553625829434) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746397716005191840) (lf 1062924286098374664) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 107759119401020) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 963882476215304216) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 8265123242996786741326) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 972854491232043020) (lf 7449960491) (lf 7449960491)) (node (lf 3522845) (lf 120960372670546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 1135002771930857512) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 1004403883919212594) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 7969822193439333613606) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 810727102260609040) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319124) (lf 7527172397661583638574) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 6789032397843495747592) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 11945869362) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 9298239956233342550032) (lf 12282159239) (lf 12282159239)) (node (lf 2105529) (lf 9150593969139103825978) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 115457848393736) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 120953259130940) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 810733698323644444) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 138555109113976) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194661) (lf 120955675049996) (lf 7584194661) (lf 7584194661)) (node (lf 3375405) (lf 990910672257384536) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 122608700391484) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 118758396592166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 702640709391581200) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685277862) (lf 100067638165556) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103053766861) (lf 7969660047360073564168) (lf 139103053766861) (lf 139103053766861)) (node (lf 70926889558125) (lf 8707836078174203740210) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252196339615170568) (lf 113254932480024) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940561512599404548) (lf 8265105225299742343240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007269) (lf 6789068428839538032652) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 999887088542466190) (lf 7527091322972686172188) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058123378647646346) (lf 122604673794056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135037413930598604) (lf 7231871355800711905300) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3326259))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 9150422815860589019164) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 14966390792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 93468420816916) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576454) (lf 3309923) (lf 109960827576454) (lf 109960827576454)) (node (lf 131403384971407) (lf 1008908577555300392) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 122609640030268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 9002983976757023670310) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956877) (lf 8264843985735028801552) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 747672308961034248) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 972878680487854136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 138546786926616) (lf 6107144219) (lf 6107144219)) (node (lf 8412634141899923931268) (lf 9298276015816687157320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 666609717644263436) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 9002956971651933814852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 15302295684) (lf 8265069172313467502620) (lf 15302295684) (lf 15302295684)) (node (lf 130306960629957) (lf 1004423672578670604) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084186217) (lf 1062930883168141332) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 837769598330101906) (lf 1080976068271767592) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 123709622509769) (lf 1004421477447696454) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 11408998442) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 7527082309176361648144) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 8855355989767643299894) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910172) (lf 129754720993336) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 1135007169977434136) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 8855446073854818779212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 828739301277106188) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 9002983994349209714758) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 1006706695) (lf 1006706695)) (node (lf 1333096278779019272) (lf 9298275991627431346204) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1071978770998051014) (lf 1004411579695415334) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 8707836061681529323540) (lf 8255332435) (lf 8255332435))) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136882) (lf 1135030259721961512) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139083) (lf 15838576735) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775325369) (lf 9002956957358282653738) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626117) (lf 112159850332176) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107771) (lf 112162668904506) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 7969876220142187741192) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1098987168514752572) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 14630469656) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502125705) (lf 136353804124246) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 7305793435686459179020) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 14496366680) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 164930771042316) (lf 12080021544) (lf 164930771042316) (lf 164930771042316)) (node (lf 1089988771729391762) (lf 14966734898) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 972868784883204134) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 10469531676) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 8855355985369596788782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 7969624018563054534664) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 8707746006181656166450) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301653) (lf 927827290380009496) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 7896125307828606435400) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 7453376426261984362564) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 10469310492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 9298276029010826690656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 972854492306014220) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359023) (lf 1062970465587101788) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 8043681221830785957916) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468997) (lf 1099000913752653832) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3260777) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 918844280247222312) (lf 1974417) (lf 1974417)) (node (lf 1777753) (lf 129749620613180) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 6789203553321033809962) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 900799095143464976) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520860) (lf 747672311913824264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 7969876246530466807864) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 900818886352863256) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 9150512914241415659596) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 7969741114352389636108) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 9002983993249698086980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 119857237147676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1004393986301149204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723052) (lf 882786897804951572) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376620322962) (lf 1135020364117164072) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1117015867454570696) (lf 14966931530) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440393833) (lf 1098971775351881770) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 8264952072126085890064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 8707691939896383438856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 1062950674377801784) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 13422362648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964805) (lf 9298239989218691383372) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751456828358694338600) (lf 7748461250260765179916) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490073) (lf 120959835799626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 2617368583) (lf 2617368583)) (node (lf 3959808043) (lf 900815587817930792) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 1004423674323501094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8117333095634495160358) (lf 16846332147) (lf 16846332147))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170901) (lf 7379508373079091216430) (lf 12148170901) (lf 12148170901)) (node (lf 138003407790235) (lf 1004421478253002834) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315284664) (lf 1098971775352242218) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966516703364) (lf 117657408552976) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570810909) (lf 123157785346106) (lf 68723570810909) (lf 68723570810909)) (node (lf 843811) (lf 9002893888271801679880) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 852028) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084556) (lf 16912449560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514207752328) (lf 136354072559706) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846250155) (lf 8707745985290935238668) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 129757136912476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666164741) (lf 3318163) (lf 22541666164741) (lf 22541666164741)) (node (lf 164933992415244) (lf 1135006070465789992) (lf 164933992415244) (lf 164933992415244)) (node (lf 48934106587207) (lf 122607895019576) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724918087124272316468) (lf 7453367402570055188518) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 79167521751056) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 119858445107246) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861196) (lf 9002641686692668473352) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846250203) (lf 118759201898546) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 1116978477548142616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 9298086864632337252424) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8707854069482969071624) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 9002902928456405270596) (lf 2105593) (lf 2105593))) (node (node (lf 1826977) (lf 1134992876326158364) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 122608834625599) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091621) (lf 8707854071681992327180) (lf 139104396091621) (lf 139104396091621)) (lf 3506479)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 9298059818845317169180) (lf 319523) (lf 319523)) (node (lf 12249052438445024641036) (lf 1004403881369075724) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943823) (lf 101165002326036) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 92484965266054652776169490) (lf 1008916274136809512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882121) (lf 13154115652) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 801734199140040746) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 1116971880478474256) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 8265105214304626065460) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 108863999754296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 963869282075574296) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 131955086458956) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 93467883945996) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 1062957271447568452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 126456052433063) (lf 138548935098396) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707854107422429315212) (lf 1004411578487455764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952557) (lf 118757188632596) (lf 17248952557) (lf 17248952557))) (node (node (lf 5167521805) (lf 3506553) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864371) (lf 16107044904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1117015867454570696) (lf 14966997074) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528305946681) (lf 882798992432857130) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29139004497941) (lf 102264245534736) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451504287914) (lf 9150666024534118629430) (lf 137451504287914) (lf 137451504287914)) (node (lf 123709890961569) (lf 972852292208787464) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007727) (lf 13153894460) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663780156267462668) (lf 1117002666804314136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 131955220676686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 882782497342455820) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 8707836091368343273546) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124075) (lf 1008901980485435432) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470404365078690807826) (lf 1004413778987139114) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880243) (lf 8707664934791293583398) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 7379535394676855488558) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 1099008066416705644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180837560) (lf 8707691962986127622194) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5838921751) (lf 136349106503696) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 8265105217603160948794) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 118754235842620) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 1117024657037197336) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 7969903243938975268876) (lf 7584194667) (lf 7584194667)) (node (lf 3457321) (lf 134156257230956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567594852390) (lf 12214255656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215052822) (lf 1004418177973239864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 9002893904764476096550) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7600842263877932630150) (lf 9663873040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977997) (lf 666607515668217864) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 134152364916786) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 102258474024984) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953832472922519257092) (lf 131954818023496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 6124985642184786214924) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 9002920942854914785348) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 8264925057125391384604) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 1004400582565707784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416036) (lf 6272640663966070390804) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227955)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 1474692) (lf 8855355975473992138780) (lf 1474692) (lf 1474692)) (node (lf 112713566560397) (lf 9396019212) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 891794094777925652) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 927853678659469352) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287234073) (lf 1099000917779185732) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130743) (lf 7969822195638356869162) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 95667175669776) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 801715504489578504) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 115461069619256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 900819985864507416) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 9150548943038434689100) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500754985) (lf 6789203536828359393292) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195157) (lf 13288407110) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3391821) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 8855446047466539712540) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 1004400584578973734) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 134150351650836) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286613) (lf 1080981565829988392) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 111062083518506) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836929063844724740) (lf 8265042144118633463824) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094124085) (lf 8043681238323460374586) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564941984) (lf 1098953083654209544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 1062957271447273532) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 1008918473160097816) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745161) (lf 9150666037728258162766) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 990868890009960460) (lf 7181262891) (lf 7181262891)) (node (lf 3359007) (lf 14093713490) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11208417415) (lf 11208417415)) (node (lf 4093992973) (lf 819754091852234792) (lf 4093992973) (lf 4093992973)) (node (lf 120410953375891) (lf 122607492366386) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 8707691956389057855526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 9663963152) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 630578718649188360) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1062947375842558002) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 85764591550488) (lf 14429642887) (lf 14429642887)) (node (lf 2105505) (lf 9150666026733141884986) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1062970465587003452) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 837755296490520604) (lf 188431) (lf 188431)) (node (lf 58829040082955) (lf 8265123247394833252438) (lf 58829040082955) (lf 58829040082955)) (node (lf 68727060930637) (lf 9396092940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 8707854113463434182744) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 1135007169977434152) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 122609103093820) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 11140923430) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 6641530507245635469328) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107986675685277846) (lf 7379535397975390371892) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733389981) (lf 8117233999950018412552) (lf 121510733389981) (lf 121510733389981)) (node (lf 70926889558077) (lf 8707854092572713254962) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84628054252200188107210760) (lf 327704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 666609714691473420) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 13154189380) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 100066027552796) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 1004410478170505224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399366860) (lf 91269397528596) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 7527172387765978988572) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 1004418174752014344) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 765693307493105684) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960827576452) (lf 3342691) (lf 109960827576452) (lf 109960827576452)) (node (lf 1071952929991475342) (lf 1080966172666970152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 122610042732604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 1062940778773151782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956873) (lf 8855139796094808195088) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813337) (lf 113261777895476) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053652125) (lf 7231871349203642138632) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658419804) (lf 101162049568824) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 810743593928343576) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8117540277710028996676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8855364982673246896156) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 122604942589964) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132323242088) (lf 1098959680723976212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620331187) (lf 1117004865827602472) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136904298930391) (lf 1004423676470984774) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 972870983906459690) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 7600869285471334072336) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 9150503894947532996662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 134152767569976) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 900822184887795736) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 7231952416195958210572) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408153) (lf 1062958370959196230) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 1543577607) (lf 1543577607)) (node (lf 1333122668064743462) (lf 810743593928343592) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 999912930287337614) (lf 14966636582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 990873288862040084) (lf 8255332403) (lf 8255332403))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622771) (lf 1117024657037197352) (lf 12416622771) (lf 12416622771)) (node (lf 121510733373595) (lf 15839518828) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 8707836073776157229098) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 8855355968876922372112) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 9150503897146556252218) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 8117450172732132589576) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 13556596796) (lf 2056431) (lf 2056431))) (node (node (lf 720662262378037388) (lf 15033171992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502109321) (lf 138552827412566) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 129756868477016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 13745036271623) (lf 13745036271623)) (node (lf 164933992415274) (lf 963869282075574312) (lf 164933992415274) (lf 164933992415274)) (node (lf 1089990970752647314) (lf 1004418177570586674) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250681444) (lf 91266444918822) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 16107044899) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 9150503890549486485550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 8117197971152999383048) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 8707755013380910923826) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945346069) (lf 10469212184) (lf 48929945346069) (lf 48929945346069)) (node (lf 680003) (lf 8855355999663247949896) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 972852293282758664) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 108864805060676) (lf 2105597) (lf 2105597))) (node (node (lf 1319067) (lf 1008892084880736284) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 8707836057283482812428) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408175) (lf 9003074078436385194076) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 8265042150715703230492) (lf 1319057) (lf 1319057)) (node (lf 51132458639373) (lf 1004384090159480844) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 97866467393556) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 16107552912) (lf 927851479636181032) (lf 16107552912) (lf 16107552912)) (node (lf 53332287348809) (lf 129757338239036) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 801734196187250730) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 918813493921382416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 131953475846196) (lf 66524279136281) (lf 66524279136281)) (node (lf 9298167940976811278492) (lf 8707610875103090622472) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792886373586534460) (lf 882806689014251576) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 918833285130780696) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 117661435084876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 747674510937079820) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 990899677141106756) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 990904631520952460) (lf 1004400583371014164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723048) (lf 8707745989688981749780) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140957189) (lf 3375481) (lf 1140957189) (lf 1140957189)) (node (lf 1482805) (lf 14362001448) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1004421477716131914) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440295481) (lf 7453367404769078444074) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 7379517363785671557136) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 882780298319200264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 9003074058645175894072) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 963880277192015896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 9298276018015710412876) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 7969822179145682452492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522841) (lf 13556842570) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 918829986595848232) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 1099000915765919782) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 765703203097755686) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095555379338) (lf 3408255) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154611) (lf 98967723868206) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 1062972121699680338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812229816) (lf 9003074050948594499626) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 119856431841296) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 131953878499386) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 108860778528776) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 15838576700) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 1008923970718318616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 972888033719779464) (lf 138553095848026) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772246187) (lf 108861046964236) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 134155183489116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 837769590141796392) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1004410481391730744) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 107763280150566) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 810727101253746704) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 123156980039726) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839366271999406604316) (lf 6124985639985762959368) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846250171) (lf 120958225186866) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 1134992876326060056) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 117661166649416) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1062924286098735112) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 111063828348996) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 7379481341585722294300) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 1004379691844468744) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057823949) (lf 1062926485121990668) (lf 132507057823949) (lf 132507057823949)) (lf 3522863)))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 112160655638556) (lf 352291) (lf 352291)) (node (lf 12249124504285601153036) (lf 122604942229516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 8707691946493453205524) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1080973869248479272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106505241) (lf 14966882372) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130803) (lf 8707664936990316838954) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1134986279256391696) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 8265123228703135580212) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 93467615510536) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 8707755016679445807160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 1008905279020367896) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 7969759128750899150860) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 1098986069003403332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 8265105201110486532124) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062970472097415308) (lf 9932890132) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 120956211920916) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5167620109) (lf 3539321) (lf 5167620109) (lf 5167620109)) (node (lf 33538661834773) (lf 16643981352) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354476007624) (lf 14496292952) (lf 136354476007624) (lf 136354476007624)) (node (lf 66527500640313) (lf 8707746001783609655338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 7527172381168909221904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451504287898) (lf 9298276005921082507318) (lf 137451504287898) (lf 137451504287898)) (node (lf 1153045214564942040) (lf 990866690986704904) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 974959) (lf 972885277557686332) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736230924) (lf 1135017065582231576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745221) (lf 136353267253326) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 909804095509331980) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 9003074068540780544074) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 128654538793098) (lf 1080959575597105192) (lf 128654538793098) (lf 128654538793098)) (node (lf 12470512451469747699730) (lf 11409285162) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315731) (lf 828753594928267302) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025301) (lf 102266258800686) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 138548129792016) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 8265123232001670463546) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 111059801817096) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1062968266563715132) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 1135043453861691416) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792478797) (lf 115458116829196) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506473) (lf 1062964968028962898) (lf 3506473) (lf 3506473)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142328850567594852366) (lf 1008906378532012072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 1004421476508172344) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 108862791794726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 1008885487810838544) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9150666020136072118318) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 7231790284410349322248) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 7969939293626715226162) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054144109948558278664) (lf 109955994943512) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97926681079912863791333380) (lf 136352864600136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 6272559594774731063308) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 115461874925636) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 9150368772665060474908) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 1004403881100640264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080994218402152652) (lf 6567788569145960087572) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277107)))) (node (node (node (node (lf 873778601320824964) (lf 3195205) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1867956) (lf 9150503880653881835548) (lf 1867956) (lf 1867956)) (node (lf 130306960629963) (lf 14966423564) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855513644349823500462) (lf 9932603412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 13690830888) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769369) (lf 13288333382) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880279) (lf 828755796904312874) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 6715425569931664982032) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 102266795671606) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 97865662087176) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 118759604551736) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 918834384642424856) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 801717703512834060) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277077) (lf 129755660517446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 9150593952646429409308) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 1004403883113906214) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 945837292588253204) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 3391869) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524332597) (lf 1008926169741606952) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 852063) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445145505848) (lf 11409358890) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836931262867980292) (lf 8855337954478412857360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 8265042167208377647162) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 7305793433487435923464) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105591) (lf 1098986069003108412) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 1117004865827602456) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098123534344) (lf 119861129461846) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040960235) (lf 76972793757708) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 129756465823826) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 7315365931) (lf 900818886352863272) (lf 7315365931) (lf 7315365931)) (node (lf 133605092909203) (lf 1004410480989077554) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 9002839861568947552294) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 1597464) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 8265042160611307880494) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 7231754255613330292744) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255135803) (lf 1098976173398392882) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 783712100156669976) (lf 14429905047) (lf 14429905047)) (node (lf 17181376672) (lf 9298276008120105762874) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 120955406614536) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 129749620686908) (lf 8657969249) (lf 8657969249))) (node (node (lf 516119) (lf 900805692213231644) (lf 516119) (lf 516119)) (node (lf 99740291233317385855918146) (lf 9150566962934502342742) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389533805) (lf 129751768203276) (lf 8389533805) (lf 8389533805)) (node (lf 3457325) (lf 1062968266563846232) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499205) (lf 3195235) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452267) (lf 900822184887795752) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 516156) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 129753513033766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 7379400270195359711248) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107986675685179542) (lf 109963242962996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053766813) (lf 666607518621007880) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 1062947375842918450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 123151745089560) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 112713432342661) (lf 8265123239698251857992) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 129755526299716) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 9150404801462079504412) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 1004411577682149384) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 747678908983590932) (lf 1957999) (lf 1957999)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 7600959364060951412764) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688525) (lf 1004421473286946824) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 6789203541226405904404) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 1433745) (lf 1116994970222805032) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061472918) (lf 122610311200828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982748852) (lf 1098969576328986662) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731940489) (lf 9150287701274697891856) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 117659824472116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520908) (lf 91268592222216) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792889672658419772) (lf 1098979471933276216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 11677319192) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 8265069198701746569292) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 747674507984289804) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 972885278631592004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 9150512887853136592924) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 1062972117002059788) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 107762072190996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 1135019264605519912) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136903762043081) (lf 1099000917913403462) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150697582724241866934) (lf 93465468174378) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 98965710602256) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695256) (lf 7969822176946659196936) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609204256988) (lf 972878681561825336) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 12482723864) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 9298167931624653324364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 7305739392490930634764) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424537) (lf 1098987168515031110) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064743432) (lf 819750793317302312) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1071978770998050958) (lf 1004418176765280294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 1062930883168501780) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 3539325) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716973740181) (lf 1135039055815114792) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 16375513183) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 9002983978956046925866) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966516703378) (lf 9150503874056812068880) (lf 98966516703378) (lf 98966516703378)) (node (lf 4094074909) (lf 9150512904345811009594) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 882780300735184904) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 14496235580) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 16107044888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118760746303684) (lf 123159932829786) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 7969876222341210996748) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 134154915053656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666164743) (lf 3244381) (lf 22541666164743) (lf 22541666164743)) (node (lf 164933992267788) (lf 1008905279020367912) (lf 164933992267788) (lf 164933992267788)) (node (lf 8929206034056095482002) (lf 1062947375842844722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 1062940778772791334) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 16107044931) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 113261375242286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 630578721601978376) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 111062620389426) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 1008892084880637976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1614019) (lf 9150503904843137646664) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8707836055084459556872) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 7969885260326791331908) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 1080949679992406044) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 122606687084582) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 9002983962463372509196) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440943) (lf 1099008059235991656) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 8855337961075482624028) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 1004393985764278284) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 801722104512135188) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 3244397) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 134155384815676) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 97867943788586) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 9664004112) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 136351522422836) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135028616763637916) (lf 6789167505832317108232) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067245805) (lf 8707746009480191049784) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 927840484519739416) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 119860458373196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9002758782482003574796) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 8707854102468317904964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 122605479100436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200706664) (lf 108861583835156) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946296333) (lf 3424633) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286643) (lf 14630469672) (lf 33538930286643) (lf 33538930286643)) (node (lf 136354476007638) (lf 1099000918181838922) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 107763548586026) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496403) (lf 100065222246416) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260044443) (lf 138550679928886) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 891787497708158984) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056831) (lf 891820483057057852) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736280084) (lf 1008916274136809496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 119860592590926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 828739304229896204) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 129755928952906) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 927837185984806952) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 1004400584847409194) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662515) (lf 801731997163995174) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095354028164) (lf 3441023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 100067235512366) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1099000918718709842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521802424) (lf 828760191998033970) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691192343) (lf 123154966773776) (lf 3691192343) (lf 3691192343)) (node (lf 11658900734477227950108) (lf 136351925076026) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 7969885227341442498568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049438) (lf 16375513148) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 990879889489035404) (lf 1117010363385823256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760746303624) (lf 131956428636256) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941613) (lf 891789699013197836) (lf 1941613) (lf 1941613)) (node (lf 3375401) (lf 15838576744) (lf 3375401) (lf 3375401)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 900819985864507432) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 1004411580903374904) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566708) (lf 882796793409601574) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 900799095143333904) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 131953073193006) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788972978204) (lf 6272559592575707807752) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846119099) (lf 11946229810) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 98959536488472) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 119860189937736) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1098953083654569992) (lf 7852564549) (lf 7852564549)) (node (lf 2105585) (lf 7969903274725300846660) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 7527055294175667142684) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 1004384089891045384) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 1098955282677825548) (lf 139104396091597) (lf 139104396091597)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 8043699236229295472668) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 1004410478438940684) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 1117002666804314152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882073) (lf 1004421477313478724) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 7231952432688632627242) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 6641611572038928285712) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 765686710423339016) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 1080962874132037656) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 138552156323916) (lf 113812943986823) (lf 113812943986823)) (node (lf 1108016365720617126) (lf 765688909446594572) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522833) (lf 9003074065242245660740) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155205) (lf 3244363) (lf 1155205) (lf 1155205)) (node (lf 126456052375686) (lf 8265123215508996046876) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695823) (lf 14966489108) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 9932963860) (lf 1990771) (lf 1990771))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299827) (lf 16912449576) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 14967046232) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 9002893906963499352106) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182728842672787832836) (lf 7600959357463881646096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 137451504222362) (lf 7527172404258653405242) (lf 137451504222362) (lf 137451504222362)) (node (lf 1013431976714764448) (lf 74773770502152) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 909375) (lf 990899676335603772) (lf 909375) (lf 909375))) (node (node (lf 86322065875085) (lf 13690830872) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 138552290541646) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 9395732492) (lf 7449960523) (lf 7449960523)) (node (lf 3490077) (lf 118761349382226) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 128655344099466) (lf 1116988373152940072) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470512453668770955282) (lf 1099000916034355242) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315699) (lf 101166210285606) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 810727101253836816) (lf 1140973575) (lf 1140973575)) (node (lf 16443154581) (lf 9150422825756193669166) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817037) (lf 6124949611188743929864) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615723) (lf 882803388063383602) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 9150593946049359642640) (lf 14429642899) (lf 14429642899)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 8707773004689676255240) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 1098997064119550012) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 783712100156768284) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 138554572243056) (lf 43435877294091) (lf 43435877294091)) (node (lf 7315742797) (lf 118756651761676) (lf 7315742797) (lf 7315742797)) (node (lf 3522857) (lf 9003074072938827055186) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594819598) (lf 1080963973643681832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 1099000916973879352) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 111061815083046) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 1116971880478343184) (lf 9346855575561) (lf 9346855575561)) (node (lf 828762948696850582) (lf 7379517383576880857140) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709890977949) (lf 81372987424776) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084829) (lf 8707809056576439468082) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84628054252200188107210772) (lf 112155286634520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940559313576148996) (lf 138551887888456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 118760409858116) (lf 3195139) (lf 3195139))) (node (node (lf 1826959) (lf 98966515908636) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 74773166522376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416012) (lf 747678906030800916) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309875)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 1867908) (lf 9298077833243826683932) (lf 1867908) (lf 1867908)) (node (lf 121509793849485) (lf 1004418175020449804) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 990873288056471572) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 981896874993221672) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426767385) (lf 14966898758) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577880247) (lf 9002839863767970807850) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 6862999522521609830416) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 7527172402059630149686) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827035) (lf 8707664918298619166728) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 120958627840056) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537051025429) (lf 12214255640) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489772093634) (lf 8855419052257054507084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 97865930522636) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 134153707094086) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3408207) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 122606687060006) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 8117540251321749930004) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 1080987063388209192) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1826920) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554777) (lf 129753781469226) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182836931263069331460) (lf 9150485859658302554128) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860085) (lf 8855337977568157040698) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 7453367386077380771848) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 13288128572) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 13825064984) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 123159664394326) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 1062926485121630220) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 134154512400466) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 7315218445) (lf 918833285130780712) (lf 7315218445) (lf 7315218445)) (node (lf 1089990970954113218) (lf 1004411580500721714) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 882796790993616934) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723143) (lf 85764591607836) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 9298059828740921819182) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398229021) (lf 7305541231908302716936) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599027) (lf 107764085456946) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 810733698323546136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 7600977402648716738632) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 9127657480) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 134148204068924) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 918820090991149084) (lf 778263) (lf 778263)) (node (lf 99739700883462732043010058) (lf 9150593984532266614870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 134149814779916) (lf 7584194637) (lf 7584194637)) (node (lf 3506477) (lf 1098997064119681112) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745419407) (lf 918836583665713192) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415255) (lf 778300) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982863588) (lf 134151559610406) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 7600761199080276983824) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107986125593821334) (lf 8265042163909842763828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218701) (lf 8707529810309797806088) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366077) (lf 882806686598266936) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 131948911853592) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 9150593976835685220424) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 134153572876356) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 7379535384781250838556) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 1004413776705437704) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 6789167512429386874900) (lf 7584211051) (lf 7584211051)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p30229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f2893c177224b21c43d3c8b10f4d448e0fe80af01f207640d550938b2a424a3dec7bd03c544860158376a23f04f488ed0c906ed1f4645887d090af21dc42b48019162200288dc18b038908861188233001e154411051198cd6445e1bb9115904622a2889c11321f1444613d910f813a09523e7d0830f9d44360599002a21707140c68506a2131e7c45450138ae6404a883c5e50bd615820a5c1950295155e02f8595074d03b607680e900390dde1af8376802b00542ab821ea20b43ec31a51038dc613f4390446386da118a880c19501c607e23dcc8190f7143fe37283328a5f1454297438580660e1287ec5210a3a12aa87dc60d0c16158269ac871115f22c44574cfb9a6a33ec0d381a919a933ee67d81a319c934d66798cdb034a34d2863c57b218d43e61af802b027643241bb44638cb2118a87bc5210d420e6424344638252118a87acab5139201b44a950f386d617342b05039807240e2878c03100a601fa676cd0319da068c66b4387807e0e1a877c11f08c943b6017814521d7006403f50e98a421474257424d855600741268193066d439e0298236a1cb147c290845ea1c7164c2c7874e852b085c14a50e186da047c23150df8dca0cd2810c76506b91f8e1b684628f0f223443587868c8340843f1458981b209da16fc5890c820b7c2a7822b0f02221286ec6e5066d436e0c581caa1b317340528256a1af1d4c33187089f4315e416682229ecf15a42d54e9b8c3218542b0437386be0dca29ec76d0a79281649a80af140936066c08f8707663d9a6c0c3b9075e3e825bcc49f16f12dfe24b8491092a2dfa6bccd8102e205b46bc4d819b5a05ac6c04dff877215a41bb4bab9a1e37fc0b68e9a97471d0c39d86d0973f2e7c5d584d91745435601490d38ada0de2411c86b104543462bd90cf807e08823cfc86b0f3d433601b821aa19700dc11150c9904a1e8640b87a0a18f00fc10f50c58816103467450c38ab2156c37850c18aa615543784ff78b2a3fda85fc77104220d7285ec7710a7542ee3b28722a17318141aa80d904e942de30285dd0c5542d628a875d0a5942ce16b90a6a1631fbc3cc50afa0f21d7c3a750ad86d2148c29083a6a14b1dc485250ab82da04ea80cc63d022619b480c82968fdf22dc3f750a985a2429e01d8220a14b1474108853ca147039c086509fa13e3df4850c56f1fa5427e2b5856d1efd4276094846685cb0d4c172509b8f0a207284cc491136d425e0128374a12b0da402c80f1074d424e02f9091850208d2847c491139542367bb840b1f81422e7bb840f1bad422604d83f4a10f06340c483f488b7116c5d750858a4217ec00e818703f1420e46587e2a103145429681ad20ff21bc3d8c8bf0f6141f624e902aa0f7408441e50798dc21b7c2b040d18b8a1872066c0cd0022034283bc09b07ed41b683b8f7d20da3db283bd077080610046ee50779f5e103c6e850759ac210046aa507383b203f2838c6e309fa1c8a837c183097541b620484011b8941ae302862ca0d318141138276888f148c0788446a0cf026c1fc50659a8235842078ce0a0c7418c7be840d1bb9418e20584111b8941866ec8fcb081e3de243ac87710e9417e01b821ea0bb1b740c28324a0b71bb4305874ea0b3147c377874e839f196409482a6839b07340f281cea0af0ae482ac1130279414e2c5804d07211e1645c8784a0a3041c03f504f841e1dc4814504d833612dc379850e8da71b943a746cf8da61cf4367504b909e232c3d150498eea206a823c02d020e032a822c81f111f22ac44750438c3e0a32820c55304a940fe37f866c8ef71dec453866ca07b1a940ae82fa906b20d445b881aa07715bc0158378a07310941c35037822a04f281ac6a502ba1212819c1ff03c614ac3dd88cb10d91e76449879c870700e41c1503182a21a2c817c17b0d7a40b63d58877116540ae1a9814f0d1a0b9c35e87fd119622b20a5c6e3099d051e0a58013028d021604c80c6810702140078082a053147429e502786d6173405283f6a0471bb41994005800a000c8115025823604640fc50198fde22dc45147c5a0321f12393c575043d111e30d84468897148c30d844a87030d9c1c047258e4a1cec3934ff3859e3fca811c63d05291f3629184468f031e043e6482f90d620ba810c8cb1129407e45b8834a03b0d9c1c348278af208823bac775104d406e1b3857b070d406645b8886a0130d9c804501784ba3aba756c5b50b663ab2424c77b109140562c1838ea027108c1c348898b561de63bc88888feb1dec3fa5011804200946e248298ef220a2807c2d1043540361b383848f8f22e43e3500b8af615d47c950098aee0e1a803c8b70f8940162c285aaa007080c28a806d0a5a40060808fff90e61e4e44e87928bf7055c0ad801c8bef17ec2a985f69ffb05640aa801c9ff71b8c0c684ce9ff3036407f4ff780be08da0f0c1e103b21b6c193870b1feb202446588ba8d0f0b1c08e82a681f302bc07c46818d0e15543404ff3823a193c1534ff183ce07b40e54fef937a2e942488b9a9da306240c683f8855f3fbc1578ed1056e3c92157c2bd055e3bca7f7ced91e020acc7a74fed83d207bc0e54dbb9b7636fc2068f5a9b77103c2058dba9a9f0eb41dc83b51a9d3fae39d8fe983160cd27edc0391fd137866f08de5081a3f6a6f0c40f081637827f4c41b070d) (ReplayFast.packedGroup 6 0x4028f3c1f905e60a1241fc863107d479644a862aa3c7062c86e51e18a5e44940be51d38aee1a0a85cc60501b221b443990830f26226c85c91d301f9477e39e87430e45477634e874ea3b70f548ecc6070879194e329874ea3af181c13a51d58412436a8e9c25f0c55474643a852ea39f1b8c27a8722a39b036430290aaa397036407e51c989ce1d5c29651c790e6226c3c9886d21060364302906b0b1208fc07f51c589aa42ea8e1c18123831b6c19351bf8eda14ea8dec5c304a520ce4198872a377092c19351b980de03fa8dbc18d230546d68ab862aa3670814037849b236314bc892817aa34b02bc8d251af80720e028d6c76309fe457a8d5c7a70f2146a6037849b0202469e7ff852ea34b036412580fd2172468e841878c89771b741ea84baa3433ff417e519f81c210fa8cec4e722db07fc057912d22da21cc0ec879301f9466e0a9847288630f4c21851998aaa0a9a8cbc035019146560cb84d0918f1c2c3dcc7b9118d450e0d8914301f9464e0298234a27b44f42965073a0e606c28c8c57306fd463e0a8817aa31b15d410e518b831a13428c4c5950749461e0f7810ca30b060c27086d90975460e1f384d0a2db07fc8b6518187ce111a8bcc75522f244b2466c6db119a18141259153912a420c404915304e9078636d870b03c222ec8bfd08304e945f610585010a7545ee1c984448c5f0e4c2248749090d18a6317872d0c5145e64378873114e226c8ba517789ee14ea8bac70b22e71ccc31551558a0645528b8c447051945be0188222a2db44b48b5d07f036145a643a87eaa2cf1e4c07f5165830206c28b1c09b019d45863b9881aa2bf083c29d515d816a177c135515b8f621e928acc12d038d455e8a6852ea2ab082c29d515383b20c9a8a8c6030c59453e296914d90ea227a8a5c60704ed45263eb88a0a28f450c0d8514581fe425c31651438f261ed28a0c849104144fe295913d8e1644ee453886ea27344b489bcfff01fd44d606181c6a267082c814513190461f02880c06d015e0402800c2050166400429650d5809e01440fc50d38efa1f0285ed001225942de0f18884a15703f431590978f2e2282840c02d018e41f600b807ea0df15bc88c50639126153a830c60f0c69415e1c9848690d71b64435503381b603fa818c031043540ae3ab901989ce14aa409c81310f140560948659055137fe28a903285bf084c16f48d5842e4062469c1ff2101234624b9030919f008c85548cd8eaa42da465c30d205522fe186907c917b418c83040f983fa03e245cc51f220122de20790d4916300946ff458986aa1622455c51d217922761af90d290ef0d7c84b486b8a2e41ba40cc3612029205e01590568527085c149427586aa09d21f2c36307c914b628a852c871b0d841c6439186c20e42173c35305cd08ae109822a8453084c114427786aa09da138c35504e10f861b183e085c70d4c17142e186a60b82139c35504e50a5e10b829686eb0d7c1ba437186be0dc21bcc35f06f111561b28454871f0d841c7445186ca1142229c36508a512ee28b84ba887b146c21e47bf90321efa409c8191025201e40c88068fdb20643f647e190321f823ebc8190fad1eb640c87ac8f2f20643cb41e390ee078a3dbc8770f6d1e5643b87948f5721dc3d5400d902e003240ac81710291e2e40b878a8f13205c3c447f9902e1fe23bec86b0ef9212e435884a9137227444d4841913a2102419c89d10651fa644e87e88fbb22743ee47d3913a1f4a429c8b110a520c64588830914f22fc45e4863917e218a41dc8bf1075202e45f880a8fb722fc3ed4881919622023bfc8cb0efd21864658860909f232c427483d919620f2404c8cb10111ff646587fc9127224c4534869912621a242fc89310bd219e4558866906f22ac41b46099172182242ec8b910b921ee45b887a8ee722dc3b94843916e210a39cc8d10e71232646a87389123233439c488591a61ce2441c8cf0e71220646487388c132244304454f9102153a43fc87f0a9d21f643e854e90f721ec2a747c3910a153a3e0c8830a9d078e3e081e28f7f1f0c0f147bb8f7e078a3bfc7bb03c500363bf800c8efb1df400647778eee00323b9c773001944be01e901c86530d44194432586a20c92193c351064d11c628c847088e71464239443f8a3610fa1efc36307bd0f8e1b183e287bb0d8c1ee445786ca115a295c5150a55149e28a85268a531454294501386ce404a0a5c51f02950e161b383848a7b147429e503986ce40e21c3c367070d43be1b690eea25b081485a508786d6421a844c36b2111427632c909ca0cf0dac833503b86be40ea82ec35120b941de1b59076a0a70d84829438386ce0e0a7fdc4fd1ff5403e01d900e9fb70dac7ed44cd8a3e13321bfc36706fd0fee1b583fa87eb0dac1fa43f386d60fca222c5230889110e29184428893148c224445f86da117a233c36d08cd11861b68460874b0da41d244898a421222243c521090d12162908484874f0da41d343a386d20e8a1cfc369073d0e861b483a087ef0dac1fb43f986d60fe2232c36d08c9120629084808907148424145398a3a14e2269c51f09a5133e28f84ce89a3147c2684ed186d63b4229bc51d0a6d14d628e85348a77147429d455786d2155a895c57520bd43961b690e4a16715e485950358a4240d2804c03d201144a608982952162)) (q (ReplayFast.packedGroup 6 0x15bc45188a90fde208c00283768c8b191436d8296a6b3127427186bb1a6a14aa8c4c05f23114d5e3b386d08da71d843695355822618f415c813b21620a5a9a9d2210b51461e0f29186a57f159c95f53518642095a9a7c04d04514d362ae8256a6971d14266484b90961fda9a4c7670d924d1e3a48634a68b12a429e53438582068c81b534189722e3a99fc5c30bf14cf62e185f4a67709e492c53398b820fda99bc9b7093a2e4299ac6650bb6169a999c5cd07f14cc60088254a65f141c0c68510a65b141c288932b831a134a994c4b50d3212b21f0c08b0b660f82993c2e9046d4c96372871ea647161492453218b060ecc2d543e188120f8298fc7a102754c761d5931b881e0dd298cc7430e7a4c5e33e871ea4f31a9493c53158036033a989c89326230a5c40b83450cd94c3e45787b2a61b045c3238456a6174b3c44253098ae21a12983c5c10bf14b1636386828ff3107c96247c3852e1fe43e1530588162272025c213011a012c0065303806a4c0608f8144a5ff154c97ec55d0cfd1e063c08824a5f71dcc3cc52f982d60ee487c52f78026006c06552f5802e032a064c0130036032281fc63b207d4bce239838908914bc62aa855d0bf14b2e21092caa5df006c15552d187664b42976c0770f0e16a2975c57b20bd4ba62c185a8a5cf19343f152e5a1360dda971c82f0f814b863bd882ca5bf09040128825103a1e243bc8079061a3d9a96ec5590bf12156007821e8f7720043dd48419082215296dc5510ab217d296cd02d02ed4b5e1e584b0a5ab15c438d867ea5a712f422f52d1809201e2938c04902d601e212cc5cd014a09624ddc5b510f526e64dd8b9924e226e27f7c5bb07c126ee2348fef091e125c4dd51d1a3a22012966c56705724b32967c51b01c2078a966c63d257d4b2e2e09066a593005c06452c780aa02021c6c58307194b1625e9066a58701541d252c1812616ec1f152bf8d5e19aa95ec57720714aee213901ca573193433f48c98c0a09cc3f6c7ed11914ade2bc821ea56b094c12885530022087a959c13b221219aa958c57521954abe2b9842306fd4ab61d9858300920e421c2c57707094aae1d685831ecd4aa608f8148a54f15dc1e28384a54b004c11152a38c7a19aa950c64d21dd4a7e0188826a507125c941529d86a21b6c440465788ba1222329c6570ca54a6e36d870aa3b303848ec52998186081c0e55297808e009403c909b06e54a561c483caa527065c37784ce8e131d5c3845291840601bc8f0528f81c6039400e528b8ed24a2a8ffc76323fd4a3610888aaa517082c29c5289841e40a28fdc20523f54a1e102852ea50b1a4c0a982e6a3870d3412591c2a50705443458470a5032004406527f89d2231a93ec4e7156d231e1a288c690f3201c43c527b9ffa007414d82faa4eb180c3154e159a5605b470a526d89c22f4a8f2c1ff0306136c8b5d16b0a553cae0ff91e497bf0c3493a4b7f861a053c34682e696f32de479586b31fcd2de635786b51e59274624b8bbe939b22b40c083450db6495a4d7cb7913a226bc24989cc96f32dfc5bc8bde935b49b44e4448d891a26b28a8c5a122a1123624d848ca4f3057424451b1840646c25bdc6d92279273e101817a935b273c5bd849d1359273e24784911365123624c848d139d49de34586baa4eb053c9345273830e0712938c49d1fdd3ece093812303f13e267d98de508063e227c2c5a3077928e627184e509ae28e26f0cde11f0949be24d8b74a4db12644d5526b89c6139451952698eb6080c24e91b0a4cf062c0fc526583160cda931c18d07da13428f6c06f23d9485612a86132429498630d80f10891497e88a8664a46b054c91a525d84960cec1488e8ca4b7026492cc5c304a9495e4048326a4ab062c86f525387de065c8ca8336a45307bc8888336a3cb060436e84db064e48a40d85073910247923dbc1fd0f2a1edc839524f8162493a928c0db249f07f4926d1c924973ffc07e51f98eba08148fc4165840a145407f878d0f261dfc43981650a5d4926023822aa48f01bc0bd524583ae0c9a921c13303f606ba920c6d90e1548fe3d58804a47b48f451e84e9174948f627384e3143948ee148905ca473057424347098a5644ec38441e18496078289ec757227948de0c581c8a46b1a4c17243ef87de0654268522f87ce48ba8add15b035548ce3aa81fd0bba02bc85551aba35605ca918c19103f148be39d873f09a207bc3e6522d8db61b645ab522b8f7206c2914c7b71021231e0c086db118e06c2913c7a70f7545e62ee9178a1a7011c2c290d2a44b00d4063522383de1342910c77910393fb60e68fed03960434017807b23dd487e8128148a43b00bc86a801ca437435403f5219a27614aa90bc033070148562e687cca3071b8c8c15213872e1112908c5f7016a36fa8a3c183228d483e0178148a41b154c2ae8682a417173c904c71f240f15e410e519584aa09442e69194a40b086c10e80112081480e018857504451b863708256a403403c0e651ff89fe14ea8dfc20b0a0246fa8fec20100da03fa8fdc0db01f947e630180db215545563b19154a3ef0f4c22351f5909e21b429751f390ea14b2842c0bf210947060c091c0a3e3181483486410c5547be0c38189003947061a291c0a3db053c0bd51eb831a072a881d103039247a632690e0a12f168c0388629212e) (ReplayFast.packedGroup 6 0x2fc4364939297e3160c2c28bf126ea16025f8cc3b17e215dc8674c3b85a605a2615c74d0e8218d25f8cc41076a14fc2a38bf118964eac29f85470a3a045401590f906ee4e4c40d882510861e8422a8457027a1244585867924d92fc628e851f2756045401590f906ee4e4c40d882510861e8422a813d0922066c58586790a1505a60b493aa960b317c2ab8c3a82d305a42c18585189230f40b7874b0e821b4442cc6b5139105a62c28583187a14fc28e852117e24ddc0b493d3275616042568c6f022a4be22c0c5210a46311c2ab8ca082d316142c18c3d0a7e151c3a0851d0a421d2c9ec8169194a1b2c35884b307520f1488c8c4082d32fc42c193a91856161461e90fd18824ddc2c18ca319424f6408a8beb0916160429f85470a92152c289939b07520ddc87c881b104a05a40b188430f42115c22a813d08e6060c42c87bf01ba0b342918b04a2df15e4166916ea1fb0f143a0874b254e1b2c87e53d9a75600ac9ebd0c718812fc62c28583187a4ea46158bf127ab160c64f4bf18b0a14fc2be85210a46155c1cf8ca318762fc41d483bf022605ac87c8c40a7a714842918bfd0aae2fc2637cc41077e327a61fc557187d30f6290852318de155c61e4c0f8a42148c60753d1a00e1e0a9e7c11d006a05229e6c09904a94f2e36390e8a6830ffc9a04b13a7962c4c4ca53cb891e12744c9488b9116305a828c053005a41429e4c51f0a46106c84453c787620eb464b50bd840a42f24ddc2150aca26ea9e2c11d05960aa42aa8222a78700dc95b53c1822e191c3e153bf8076087a9dec01b002205129ddc4e12773139c5e345d18ba2169a9dbd2211ecd4ed62bc90a8a76700ec10d4c53810e4e8c62953b1822e0a5a629c08b0112314a9d7c3b910ed4eb62c28047047e08a29cfc569273d4eae61b93a98e8207ac9d3d00f06b94b7e1dc92dea74b28c40578952a747170c12b53a180761c9a9cfc375273b0ee41d683b5193e300c6518cb6a6e70ea42564c338a3a07ac0f8851f26e5113e3b9844f10f530ae29085230b0a160c615855718652f2e5e58bd109b628c29cdc51d0a4212b29b0c7a302f5469e08f8cb29947148429193609923036c10291a701fd02de03680b69883148429185850b0631042ab8c90989314842918c490aae328a653c053010132962908523189a155c6534c4b8a42148c2c285831896155c65253998b8617ca9cbd14d0c554c3625c930c859f193c08e82cf0551220e4578882a7274e5c28e852127262f0a9cbc51d0a422742804d2bd0a3a07ac0f8851f20124dca9cac2d304394aee01c857325754e1e01c9013270d4e4e2488bd0a723147429083c509594e3e290851f08c2439400c855b21594e3669a86bc93a312744e848d182a2080c2488757224e14aa1f1c31511a1000620085b3108e212441b882107c6000444e538b8aa6095a9c4c05521594e1e3a387410a3a147c212871f0a0d0f06290852307811dee3bd8820a5bb154496e5385884e40221e0c05507820e829c1c423225f15cc897538188060de298fd31f10494dfe28e851f14662f3426d8bd2a6f7147c291846f814a17341fd446d8c9e0aa221dc027022a0d9460c88b6887311bc236843b087242da9bcc017018d037e28f852307ea0fcc00885532039037606e80df0ee5432e2bc90caa6c7147428f9362a6ef148428f909ca6e310341bc536d823a05229b5c01107f54426884866ca6c7270c4e284db12c9475e07091d6a6c30f0c9b052ab8a422702853c1ff16a614b2612c5210a3e13645de4c218a422f1260cd0c9026d30363ae912d16a74534316488b96a642cc5a98c191842309461486af214e305415693630ad24db41658c1318224dac31e92ab0cd6224c4454b539832308461293630ad21d043a58c0d00560ddc41288210f42224c5a98c290d921abc9b88b0f058230529b8c6af26fa0ab4337813d069a30525a9cc0d005630949b1856918320ddc41287a126fa14740f581f10a3e2d4c9b882ad0cf204f460a81c50a16069c61153718ae208725a9cc0d00564d8c2b48377103a1de441287a116a64aac9b58c1326e24df4015874703e20ab4164813d182a0cd40d38c23069a0d0438d8b5c96a7303401593630ad230841bb88250f424df43a3851d0a4207c435a8c1326e20ab4164813b027a305419a849d092e0d045a95371982a4de46064b13892e2c4a60ccc2526c615a460a937118324ddc606802b06ee20743bc92ab0d524dea9bec5210a3e043c08a8113183e304432c8466a6f700ac1bb88250f424de461482c114c54de62b886810d061c6c326864f1846307c60881a7022a0ad409e411f8a42147c08f5377a14e30666128c1526c615a43a0874b183200ac606936d26ed3066612937126c615a460c8376a6ef43a416b86caa6eb19348725373838a14229b8cc1526c615a49b58c1326da463208fc11f08c14dbe28e852122321aa4257536d855a0b4416982c5181a30a4608802b262718f408983771036209441087ef0f424c4a84ec36d21394dae1208bed26d300c43934c19903a1de495586a921d1303e60c8557181d429e2ba90a6a6cf147c29193658b820fca9b1c5210a460ea41dc83ad17da30649b0c05507414aae2b485210a464aac60c8557181e16142d583a907720e8402a8beca6bf1d5c386535d946628ae26c8a2aa6b71bbc0cb8336800b))) (q (q (ReplayFast.packedGroup 6 0x4f829f1d13120754f8603b909ba13621da9efc41f20ed220e44186bc8c4b189435e88af11314f7643993db913618929ecc82326e54f5e04c80caa5f74bec09e53d1804a0ee402393ad27a201da9eac20703894f4e55185e1158d4f2631e906ea78f09b49d653c180aa0e8a9d7c63d02260a5a9a9d35306e94e563c08374a727044c6115389802e09529c3c0a104a94c9e2aa855105d24c9c00c82aaa7030d949e051e1840647828d4c201235144060fe91008abf1a742af531d80564e02948c029263940fe160903e96f713645bd525389364a428f6c20123d948c63779252919b0d0c46648d5857223526a6d2311a9945be0ff916ea19708148654c11891e30429b8c0292701300e2b48c02a687009c9a14c2580524dc2610cc2518414b3e1aa92cea4db136c936526f893a49ba8edc0e123b512ee0c284baa33b0d348ce506986aa41a245fc75b117d4c8e11f93228caf1a7432b5177841645da931c4fb24c547260ff91c8a30713e48c151b789f646da45bc35f116d22c61af88b0915708344554ffb8a3e3fea73ac5830b0a39d29b9c569275d4dbe01c841b22c54d7625e83f88abf157c2fd801d0736121a7f6c2071fd94d461f580eb088948e63529238a61b193c1648682a5f31a341724537841614da972c7490e8a196c87d44598dce1162267c05d074111660c6845909f6133a962c5c507f54af627d8464a54f16341d1527180b207e269ecd3d24e248c41d98f7aa4e335346a04d3da4e2353469e5271a4623d92925cf9f075a3f42918c3b9075e3e6a6a6cd5f075a3532917c2c7039147d629180e703f145be26d852aa2330ffc25c930d09de219c42350fd8c261582867c4f307ce48bc29d81e503d213443a287cca1970364925912ca15b036c301843ea0ab084429b5009814613141fc4ca78132095a652c75f0d91328628f9230990f081c06190a298e708241ae4c0d8c06303262fc1ff0361312e2bd8386987b32bc9bd8c5698570f1461e4c238c7a0a52608c75b040647d49414c03875a44825f3cbe7196e4dd465993a90a7e2f9c6018c4b08d6317c3a085210e9630442118c2b17822ab42d08bc317e21b42608cc371822312c29081eb03e2308c0e38a290346321a62fd0091975312e29f8c1118be11ac26a852103d607c46258a2918df4ea40e34c4b88d614742908c4b09b62efa62fd375196530466019375182214fc95e93c91976317c65984b91955317e6598c4b8a42147c2358bbc988f04540898c649807300c5f3853f07120f1c6238c44988700c40404c0397ce14fc9e383890a3a14841e68c0318222db42488b7098232f9c65b4c0397ce14fc1c483cd278e26aa5f3cc1117ce4a9c5f8897b18064eac0b58c7097cf2f9c29f4c11982215e4620885917f609049ca8c6c98831d040f58bf106b9304e9ae8a2c982331046218c1318de090429f83ad0ad24eac015811506ee206c41287ef0f42317c639929f22de0ab462d8c4b182131be6098c43188214fc1d68569275615e4015811518de0ddc41287a102d231ce5fc8bed0576312a637c0250a7e0eb42b492e524e1317e08a8647056243e4184829498274f2c6218c410a7e0eb42b48c132756009c08a8377104a1e842bc8c6b034604f4156821c9897068c09e4c4398824dd460f8c43181e31ca624c84f1159310e9d580270a7e0eb42b48377104a1e243d08c490482310a624c02724e2310e602929f22de0ab46418c6503464152620c53f06de31141c4939b20a20f2a2c0c5790b0130fe3ad91e4987b148428f90e508c21554009900c98774af49c34c0f8af24e525f3c8590712147429083cb09592c162bc82d3258921662bc81688b5f008c93845ad8e3e142a2c0c2d30445152e28e852126e514fe2918521188a155c64f41698062087a09bc7ef042e21ec14b85af26a101d6169929e808b15f42c28583008a4f4c9c493d4808b05a4156853f0afa018c022848b077604dc2cd93ab21a2008c0b68c4106ee20943c48075215a0f344d54075a756008c3a0874b001e010411180750af203d436490f4826f05a415685830b0a15f409b854b0b02310c856800f27560ae44138ca48b0301141dd8169055a148c29085570916018c9d5816d21a20f344ba4137808a122c2c185850e821d2c09b8c3d0da205c442c4137808a122c2c185850e821d2c9d5816d026e329436486af130104de02293ab0b0a160c0b68169055a193c09b90cb025a07ac0f88c0f038a068c4ad41378b0a160c0b482ad0afa14842918c3f18860ba41538019264d01169d585830b0a04dc652804502d20ab42be82b90a961604007821a8b0342b49938c428a9714842918b04826f160c2c28c49279601169d585830b0a30f40b585830b0a30ec65282411892312c62083b9004a2f9c29f85490a96147428f852326ea43a42c086a9022a0ddc4e289bf1386206c412881d01ba1e843c48779026e01e42d6818309b601143ae8dfe989705a415690d0987705a415f93aa82d305a49eb4bf185a643420b4c1690b0616145f88c491876329436390e9189130ee2c185850afa14842918c3b07520ee41cf93d31886311e0188ca698774eac01585830b0a2fc4624853f0a8e4dba5f5c02b06ee206c3f78113052a2dfc87c4be78a42148c5f5855717cd2fc661d85830b0a2fc465286af09161d2c3a086c9139130ee3a5848b0e82) (ReplayFast.packedGroup 6 0x19d487d4e7ba9fe090411d8e7aa9ff3c8411f8e56a9fb3c8472b823f1a4953ee7848d2507723c82a7cce591e4e08fc69354f7a9ee126424d8980a9ef25f424f8ac0a9eb19e465254f3a35a12d2a78c28104660c5c81054ef8b4a168c5d4544da89a3452a76cd311e960ee47994f878aca15b47c340d188820342a5ec02b20dd49be32c94bc89770d4425d4493892649baa75c7450e7e1c8a5a9c75d16a553a684191d6a9cf136c5c752d9861a4b62a70c75d29c146d63ae82032369539640787e923ad538e6ee8f4d04b63afaa70c5df2369537e12591d6a9bb50942cf8b52a953167c316526f935652a45ba522b8e9a48aa4d6c9ad24de2712a6dc527229b453431454d9849609ca6e7c3af1b9d535e17394c304e553563ae91b4a9a7030c2829187253138460b68e10a9a319e436554cf978612444e446cd8cf21b32a47d48f1389533621183caa99702ec0608ffca8e343fca3890dea83b079c0f9810c86731d140c7941d067106be0d7870aa983122ca6054c988063c62a63c4d521b5143e287853a809b0134115502d82a240b493b50198ea6127480c54c586261274a064ff59fea470287bd0f70ac1530e3f48802a9830db424654bf914e1c129c6c75b0d16123c9c654bd82521192a46c299291a0cd2a08d411205152ee10293e8a4df26b4937849f16e152e67bb8fc508023ea2964c00f259151fea3f8af8a94b356ca528f1ca76318f49d852e9875a4ba29f2c18b27ca0cd2a0ec74d02425072419c4b51e390ef641983bca833080ca0c54b78ae60f2aa5ac475079552ce2c683a6a963039c22254af81ca01827cccd5b1f320ecc7e1432990260ca2a56d4ad076a0eec69654ad9e720edc69b54ab9ea63cd41dc8d32a953125c5b644938926125424f8bc28927124c4e454a79ab63ddc1dc8fc2a94b05ac71954a38b1a0e7aa4fc551293d3b5615a8ed4a8b73c1c70882b91d9d26be3dc89ca891b12344d7436d86da516aa50cfa91eee3edc9a08fc0a93f154c30e549d830606045ab4b9d89d213845ce549b8b8a0fdaa4cc097012a07e2a4bc00f002203ca02cc059074552562e38254a927139454e5491814207e2a43c753290d523e24789c0a91b07b417d526fa4de2f42a45c3b919c552263a9849d09c614aaa43c34d23863fd67fa929aa90b03346ee50d78cc61d6c86b548389b6060c6ff54818b8e094aa3fc13313f551f601b8084a8f70f1421554798e8a1cfc38f84290e413fa61508fe8a8ef089c9424863a6b6142225dc51b09761b7443152d9829e1a3496c547583024b3aa39c2fb05f2056411a5387a70e0cd2a38c19304a950363ab813309ce50329c0c217270151be2549288a8db16f42f9546b8b1a0f2aa34c18b05320cd2a33c5c7279950360fd852b10e221bc3d387b1281a05da86bd0d70a5551963a2873f0e3d218e4318890a8c716f42fa50fd8c2e43f2892d12502e95186169871ea8bf00d40a2436d86da0da4240545d8376033a14ec29d05f5516e2fd8486a1af21c443788af114e1aec39890d698bf317c2945433890e50cc24054599f863ddc1d68f98907f12ec41f91daa097412c4e751278406053c89347b98cc626420d7c7b9035d1ef640587bca52b018c94a41b3816a06caa2bc75723613c4e7908f13075a3c22a2ac5050e45462e27e918aa5b34b6435d470d8eb60d242f0866309c61c32a29c75b0a5d5146108944f894614f2893d1270a51513675e83b91d5d512e0ae82fea6bf08448ff521983f61d4c273849d24324d7aa24ca2f02662c32a23c31b0d9524461018201122151163ad8ac498bf41fc62f54439bb61ac46ef544199c2376c1dc8dc4a87f04cc0bb543d905e4d3aa1dcbd5093e2dcaa1cc20723e950de825817aa86b053c186902d27cd18963ac8624a867055c2324eb99d720eb4757524ba4963dfaa18c14f236150be14c90dea85702d4272942aa85b053c97c477780ee1e143bb542b83fe45961a09164a853134426681910fc52dfe3ad8b7ea2b704cc8ad54278d1611ca5bfc20316fd50963ae852ea62f053c0bb45278eba149a8adc1fb22b605da8e8d3170f45360640082e696ff2dfc24e91d09a8736046a141b3826606caa11c49117815086812815ea83f1a3418686bca44f489c0bb541d824a07e2817c68d029e40ba816d02d02f5506e200889ca83312743ad817b205a1aeaa0bc887200e4d3aa0ac15d05f9504e24d92869f4b35b47c983af1f494d3e2c5934ea823079c243540f9d5e3ae41d78d14a62f1ff4173522b9f6611920dac183245649020d9c1b303a206d20bec7450e7e4c5a0bcc17d03a605e2a06c1d7035d48867b3922106e1502e02d82368927124c4e05409a02a0bfaa03cb930bba2e5a9f4c75b27d12da62ee85df16d11f863f088a09aa7354c5ea5405832e0ce2a01c05f04694fde02d93f69adf17742ef8aa68f8b011c9f045a98b0a4eb43e285a89aa7271c24e8bce9a9f198c93b4d439aca353c6a14d4b9aa635bc1d68d4a935b49bc4d64c3f893a30faa00c7530cc61aea9ffc25527fb004400b8080a7f71a340a790b6a7f31d6c101849d0a5d4de60079378905f1f2c4179052a7ef0bbc11b53f5892e463a419c8330a5d4fce893852ea7e30e2c23953ef87660ee47b453ed8d623f829f5c01b018d119e7d98466a7d312649c6d38d0a5d4f9e34686bca7cb0b1c0e253e1804a)) (q (ReplayFast.packedGroup 6 0x5052afcc69b05f557de14d82f6abeb47bc0e24381807e0e02af9d025241d57c650a8b9709ce2e42115c58505ba08f42d58887200e1fbc1158009052957be9b4810cabdb08540448772aa7700fca9d55a3802e568aaf5d371222a5412af4c63b08ad1c2627381ff0e11579e38387330c4d4f3e92a818b21b64f3c0e455e58d3212028b5c6190e9d14de0ff916a8a6b06340e444f789ee14da0cac76309ea14d20c8c195032156560169594abc71dac36854f3a9e613b2af0c6eb06d61342aefc6e30e45573e25a84af0726573c22455dd82662c2aaedc31b18e557662d08626abaf0c5c85f55d5832e1bbc19a55c1ab820f1aadcc1e70389185e30b839d08910dae1b585712b71555e39f873d2aad5706ae0901c8323064400e55d3840e428aae8c443088a1d24ae7c1f30911488e22184450e8a488aae6c31d06b91bae37386eb0ac1572e30787ccab931b8c39055c781ce1122806c03d2019565e2b79596ab8b0ea425a55c388ea12f49ae855d08bd570601983ceab7f145c28c8bbcab7b00dc06355bb90d213b2adcc5c10ac156de0149591106a0dd2adac6310e9d56ce165936cab63146c28b80930b760f92ad7c51b0a2e146428a8bdb07262ee2ad6c76325114b1e01892c6ab571d8c29a486587ba219427555a98ece18d2ad3c6990d91051600c814496fb145c28a84fb0a022df2ad2c03100aa0f0c04055a3802201faad0c09b006a032aacfc09b0195567625e847508bd566e25190a4ab23146c28b959089d7145c28a84eaab33066c980559786ee4504228c5170a3218ec228559581360072275c6fd09d5564e04a809b0f990f7628d85170b660f721c6c51b0a320e32ac8c08b07bd43de0d284ec88a7145c28c811508a5219680f886486cf0d9c1bd90f6ab1f1dd4956558d838639e2a40c647052900860108076a5bf1614023881b25be401c9244259a90209643e6558b89ea4a323ebc22727ce09143eb88b4ab1319c433b90fcab0f1a6c3a743e3840201b41f15585893e507a999c0a5266555f602f957cab071a643655581921201bc4b7557f931601b4490557d8b2a0e8a4a0c94100da26d2abdc07300e223b2abcc653054955de4ee806d12c1269653e806d134955d632a86510e9d24d64d4893500da2a2aab9c64b0c921d3a611c1fd069a02bc0d8484b8c7a045c611884b08a955c60a0814301d955be19a812b0dde1ba422f514b81c2452aab6c74103d60d7263acc7503f155ae30382270b1155a643a9286aacf1cd435e55658d2e1a542b0556387124982ab0c5c3194d557e3b5831d18e555763b391070d2a19c43654473871211caaadc68b092e1af2aacc6992aaf0e4c82b81f30891509e0a88497284d55568ab906aa48f080492355538dc61b7c3a184a7194a19dca19839920f155463b2831d29a1553e3ae9286aa9b1d7c38e554b8726498235bc759250e21c443988af11361adc39a862caa930c0485f55478ce23292aa2c699090d13be81d94f309dd550e2b788170c7a4422aa0c5c107f554c6a988a8eaa7f0e7ca51953d8b221d3aa9dc57b201954e62cf8a688c83190413b54a98eb252a2a9bc51b06aa181c3f68276a5fb15c497e85f2aa6b193422f55338aa215642f95531956a167c559552f83fa0d3405781b4aa5b17241f9552b8e8a1cec31a54dd8eb25372a04c15d247240d4a019408aa531aa418f4be797ce32fa09fc769205104e609f80030271429e3ae90a6aa4f168c31455259e120ed479052918ada4a4281fc56b207d4c0e0e19302853b1a7c14e542d861a50b28cfc607233d51be3b4946e9fd31ba47f4518b8dc6462aa0ac6a52829500e2ca94028caf055c32b52638dd6498a227c365089d10e628d84388f87085c3e153598ea64d62464c355119147c61aa91f0aa4710bc2844b5396a65092a90cf231b52103c784551f8eb614aa892c203224905f60be9510a99f10346d4548f93a2533c5e849d193a2523a73cc41f22c505f60be8e789f373e6c7b283b11ef53e6e1da83ab1f3545268a48246aa3b375c7d484031eed4a9e9538bceaa374364216417da6d205f29e0c58d08824f02a7bc0532a1153d627594f390ce207a6e8c3ff1ba153c626f84e5178d132605184c9033152b64ef834114fd445e2b7802b222e19baa35d4f7151d05f6145817ca72f083c85145278eba4e5c29354618406453aa11c58f04654a9ea1189c6a29f1d748a7862a9f330a6487f4e858eba4f742964d1792f62ad424e8ab082fb05f473c95109a03345c11e8d0099af339c11e8cd69a1b3a146b6823d1a193a16120823b1d0939e63a2873f28c105f6a79873f25121d24a7994f5041a53c4a79946b02fa1d24a0e810d214603949538487091a3e645478d5b1f8608fc73c54aba95a52aaa79d4f32a215466a4f9462a9e70c74106817d050e51ac2de90a3293e53cc2fa4cdf99be0eb4673551787720ebc7d355158b4a168c5ea55138d5e4f227f7c0931fdd052e0a59338a8d751ac10682d3204154461069020aa1f1d1439f8720a8d705f42de87450e7e0a1c10690a30e42527ca3584230be953c62c7820d29e1543608a90f8aa1700949e455098b1e08d2848c58f2121541e012906ea8d716f4a35861ca7a308fc9e8531580264c52a82c63b0cd9540e2728c5f83fe317aa80c9ad1e3905f6895817d20bd53fe33c84b4a1f71d1439f871f02fa) (q (ReplayFast.packedGroup 6 0x57cc0e646ed84e22724320c76b18e50b1e8fc9181137d09c60e989cb041209c44d38343058e0a1c4798289138e17743768c73217e1cec4e2917909c6136426a89b7138606348db81cb137e02a48fc42c784e2269c4c381d313961904163899f062e31cc3b788cd138d0b1e13889a7130e092c0e989cb0db61d4c34682c718e642fc3b789c5138e1454464822712f509c632081d313961d4c104818b0dda31cc85f873b0ede27149329469138e1454124899f0d1a1ce44c381d104e226dc479929912f613ec11389c30db2232239cc1d3139619043768c730ede271c2ee873b28d2267c7f5828f24ca0824ab6827b12f6499c18585a1029a18a497c880711411bb63208317133e1bb414482c68def453489646ed8c8225ec4e385a103a6272c2ee8317133e1a34180875306b20b1c14388f30c52226444f889b115e21d435c93e709161a341a987530d5244cc4e289d1135a1454896954b0dee26fc30187388c83074c4e5899106921ee435486810c8225ec1888f068c83074c4e5899106921ee435486810412086c866821d04c600446e085530aea062c12b862b9ec2097c75545038b423d7a239d17d13890b1e18081d313961d4c0e889b7130e0b1c4e3828b1b0246fc4bd88f3138227444e28227250a55a440242c78602074c4e58753130e1774302897b044e168431586410c4d09c630285dd01b2081446690ab217214b44d380a9298d09163b595da83a3074c4e585e112f6261c10481d1217e0d744e287510ed61dbc27189c9138e18142d08e8529b6075424589d123e257ec4cf41d183a6272c2f0897b07fa261c104830103a2264418b955f133e2724113868d0ea6140c4d3818b0c56225c40287ff1006215c45387d30fd2452c834827704e226fc4e387330bfa09246c0926526b60cc412289c10dda270c163815309ba071438290670d5e11cc2214897a50a4aaca04462b8d1a089c0ed80d905ce23cc401828b1136271c30295d88a070d0c36d824b286607640ed832725020b9a0e8c1d3139617844bd89870692140c4d386db0496225c13289c70fbe1f641458795101223cc19380d90166074407e4503855a0824b0f4263a01e43340e241d3841240840e9899104c623cc143828b130e25ec4e3938d0c0a47cc4db85df112e269c9e784d50a0627143ae914f0c5607548bf8894912f181419d82650fb21f6c8418809112e09d413981d9044e0c9c4cf87290636189c2d089c8a3e71414061920084c7074c4c88209204247cc144898712f6098c4db85ef0a0a4f96903872484c7036405993e5271a1f7c3f5826304ea09c48eb833b0bfa089c4df89a7133e148c92a82ed0da54f9606c879501fa08149f251f3938e08240e9902123e626dc28290cd240147ce4bd81d3132208243b280f52922270c81080b30bbe52ec4d391e3279e092426a850304ce27143ef82050eba47caa5dc33b04d61f643ed8809112e48ec314899f0b420c6c4e45491831a462c27e90710392072c21095a0a71b092412591e3134d074e104902106021d9418b955f133e25ec4e483530d1a074c143828911e6271c2d093e5040a52ec9c689ab13825244aa589bea92314543ac8603181a18b426a8899112a22bc44086b90daa197439053e5a2aa27120e9d491130e1d94104902127ca269c1258317133e25ec113955f13920c040e988f30516271c2d086052b9f09cc3f387d10489074e4c393e5134e092c4bd82270d1a0c0406c82710fce1fac400887505ce074c90084d50a0627143ad852ca923261c3b2820920424f944d3824b062e267c4bd82272abe272434683010152573ca4888f2ac43141439255cf92f6089caaf89c90d1a0a2c06189c7136e1d6430285df29ae076c8f8549181b209c43f387eb10021e5417381d301f9513e128809d29214f9637291e324aa4f94164925b0e3d36064e5897b05121aa46c0944f0d0226443dc83492062086c10e8d3b001e3d7c2a8823f046a39a2a27c48b0ede31cc18087530512261c14588f301b225ec10485210d520c5c4cf868d044e50cc4d3818b2812200c3fe87e9115a09dc138956b0d7a17f412489bf0b4a49949ad833113561d0c937944f2b9d50260c582e305ce0a3c0a683350662499c37691109b031dbc639830113961d4c1448987051623cc06c897b04121aa4a048317133e1a341138d81134e50ce1a1824b0db609c43f387e51002202c922d24505cd360606c818b1b021d0c932833504920a3c138905ba9860b8a6c0c18b01b2148482d94330492444413881f90fce05346c0543383163fa406c926526b60cc436a9433051e54dc17189bf100a14f41c98875138a26b49435409863e1a94a04961fa01e433488d561d893a13543b791c909ca136c4e595df936e270c2f795de8b13089c06c86050b12468c07f561b862e5052b0cc31d0cf21b3ab0bc31b0d361b428d5c30f00da080409991ab2201585624d852eac271d7485c954ea34b07f48d25611897e117ab05d60b1bbd583eb078b0f062a297ab07c30f06262a92b06d26f24f152061e29216822f045ca40560b9efe103c7e956099ef6103c7e756079bda1ac46f856058e9253dc17e56038b820fe2a10d42103f153266d494c91e1155062169541086942862b690a0a9df53bc552859f154558062ef85e117ad57fe2ef85e117c957f64db8b8d092e2e52afdd2392806) (ReplayFast.packedGroup 6 0x25ec84b89ab095240a21f6c1d112ca0b1c4e4876b07da271410895cd13220d1c4bd841523fe26da20ac21103be23cc0e88965015e0b1c4e4876b03fa177c84b89ab22ba12a43ef853909aa1eda1f6c1df11e607444b280af03fa0fb44db85df09ca42d48fc886f137e20ec8fb841487db0b1c4e4876b03a2259446e847309aa136c4e1851f0dc61a0438e86770ce23a6c3a786992aca0fb4a14468183a2259423984db13861b8c28f81df11e602bc16389c90ed623742e785e90be247e4ab289bf0c361d3a239c1df11e607444b280af058e27243b581fd22da42d41a3834110e626444d387930cf21b948fd87210e3e26fc20e8446858f077c47981d112ca02bc23989c70d0227148ce89cb0eca1ee44bd85a1058e45b460690bd0dee0d044df80710b9e269c4d586e50e3e552c32e89d10d6d0b1e23989c70f721ce44db81df11e607444b28681138a46744e58765015e135426d89c3058e1b8c2e787228f731ce44db81df11e611cc4e381d112ca1a044e280af130e469486589a709aa136c91889c28e73077c4798473138e07444b28681138a177c27286f70b4225ea340c473138e077c47981d112ca02bc34080cd12f616846ed4681842211cc4e3875903be23cc0e88965251a47fc26a84f31396270c2ee952e88e725ec0ef88f303a225940fe80af0d020a244c391cb0f1e20ec3c6883d08e603343b790a5251a1354376873919c2376c11f8d892806431c1e547398dda26dca4083c30e7226fc307844320c20f4c2e784148e7347641e9936920d91bb647989ab010601c4670447383be23cc0e88965015e07f437689bf01b603f40e8896503be23cc0fe878f0f261ec443982c308e62712161c1df11e607444b28211251a47fc26a84f30586272a376c1df11e607444b280af03fa1a04108928d23fe0a2486784d51396261c4e1834d228e472a340c1df11e607444b280af03fa271423988730f26472c281c289130d11ce3ad852f2c3a14b2171c23b047e1af2161c9c30306308a139c4d52519098e37290ba83bf0a1c13989c903be09240e88965130e092c4d3828b26b6271c4e187590c0a0b0c17189cb04c60d342ee924112f6230c2d093da85c70a2c4e3860504e627243ac81df049208343b28f990dca43fc810899f051e0b24180897b044e1a3438f85a105c6173c9ed88028587077c4c3824b134e0b0c3728765231a4822161c1d112ca26441a3828b138e09cc4e48681135e140c4bd4273841a1dacae6828704e6272c0ef8249041a261c12589a721ba43fc810818f06360a9c2aa821c84e709cc4bd899103a225941a5820d0d820c0418d899f0dda11cc11382c28ddb17743aa899103a225941a5826303be092494d9241134e4d6c4e146c18ed610ee106835c8587177446088bb11861f4484187dd0486452c1358063137e02a485141df850e261c14589c70c0a10ec4e5875503be08340e88965069a1774360835d0ed60b0a360c31b058727244bd85a1058510ee14381df041a10ec18d9020887725ec4e4843b0b4209ca21dc2730eca10ec0be8991139207444b283470e8a17f43ac920b05851a261c994b0887727244bd898703a2259414589c70c0a168421d851f0a3a270c4e284db214d10ee4e481df0eca25ec14589c70b421d644c38605041a07444b29021062e26441a382c30b9e10ec372874f0e3e1a7c17686830aa651c221dc1df12f6261c30287590b4207444b2820d20420c5c4c883470586177c4db91ad138a173c4d381810c5a429c44a84d5101242ec36a8326858709943f0862683bf077c139c28b138d077e21d89cb0eca267c10681d112ca077cae6899112f60d1c18186c104e61a2439a869313820b0c23982272b9d0b0e29088dd0b4626ac25395530e9e1b24aa395890cba19dc4df82c31d361feca7489868d831d9410695cd13220a3c14889a70dca437c87f902103e20284143949524b21d3c360871e84e710ec4e581df12f6267c3b2820d2b9a2644181827308e70a1c4c342738c0a089c82d827283bf272421d89cb0eb2267c3468765050e261c4bd8605044e168418594d704e6077c3f39083119222bc44a86d50d72189c32e85cf0e3d098e0e8896509ce098c3b889c488770a2c4e385dd03a225941a6899f12f60a1c4c382270c0a09cc3f287db04c909c63b595cc84c71354273915f1389074e9a386ca83a311cc4e3828903a226dc13889c92abe26444bd81d313960d244c3876b04120914639899f044e1bb48668262854708cc11885592711098e0cd900f21a2086c10e8263044207349398df71cbe00442a985550af2062c6c38e69257a0a8c21d825504be0ae474846ed92f6261c4cf8227043a08842ba8e6688e709c44e4955f1322074c4e5861f08e626dc0e885db050e17dc4798349016643346df447384e22724aaf89910ed6074c4e5820908e626fc39c86ed11e617748be89c523f2081405487b88ddb11cc4df827113921bb418d899f12f6074c4e587550ffd1ce623989bf04e22724376831b133e25ec0e989cb0eaa135428089c50e7223cc3ffc287130e177407091f088e709c44e4955f08e6135428089c50e7223cc8188c868e7309c44e481d31396557c4c8834922f111ce13889c92abe1dac0e989cb04121ce447985dd08e6264410290cd0f73436c0e589a7031a0cfc5bd89c28e73148c0618c8701ce))))) (q (q (q (ReplayFast.packedGroup 6 0x540c855df802a57d2842c015210947be00a91eeaaa70054aa9555d802a5572ab2c0152ac955c600a9570a34300548d050fb802a43eaa65c015299543f600a90fca5cb00549724fed802a3fb2947c015251d49ee00a927a9d37005474d521d802a4872883c015220d093600a824ca15f00548575079802a41e27fec0151ff917ee00a85fa803b005400e4561802a158219fc33f24752c4e5898b0eabb310749b255cf87ce536aae6c4f3115556de089863d0f8553a6a74842eab431a642539356ab1312bc1e7486b89ba21aa0acc76b02b155ae1019614910f080c4435569880656da96fc23b25bd556625395588cab1954b0855558ade3092aa3c1552bed1a5634a954681db005407653fb86a64fea9acc20326b150361a5940ca03307ec80c54e9886a13ec1fd54dd8ada178aa6dc0e70f990b86a6182e0a39f1d8c8e748bf844e168445f51eb841247aa17cc0af1b6d05e6099806d02f10bde17c82f70e7a514a0b9c20100da05ca891c7a50f521ec43c99122a937185414250d7893a435a9f8c31718e5454e125860522a6189a905c7430e7a482c19a438b871620f4427843f0e6a4fc2335c61b2935001631e80050cd5535e19a83310b964f32882c0150ece4412624d55b1892509aa68c6bf0d8a1d3a8cbc1c30136465aa63c6970b2d3066015811518320ddaa62cfbf0c8e3bcaa5fcdb71e92069470e470b89ce1c2aa5dd4bb1a5a0ecc79c54bb875e0eb469b54b1a30e0712a44c489095951de2b78376a2d345a429454698e3617e2a2ac75f29a1514e0f3835ca897089413b54378d360bf2a19c7570a5550261809208a7e70c04a88509b804a426a9f1c6610cbe4f8a9f6c7430e414be628d92f8a2ff08240c5917ea5c3080c9f951318ad2300c2c19130a2df1d6c8b748198ace4b8440c41b3868e06ca9dbc2052c254e361878315161d4e261019488a26f081489b53458ede31ca99ac1e5066d4c2e198833303ca1cec1ae52f98c0e4c2a961d4bf10dd3e2618194768b1301b42c4486b87aa21aa3f8c1f10e9d1f1e16e81170fe21f1c0264f6f83160cc26e9cf891ba63dbc2048dc6a56742942854dd38802103c6e941df85320be417b874303bd362e6c582611cc5426e84d80788d9b1d7c366404d8b160132955c7430e3d20fe26b883ea503081407e41e1868607828a2c75901b6180c2d09144a4af0bc411b5251840a453a927c151092246c2905c1e506b948261049020a40302bc92851f7863a42fa8f9c7590b420f8a8eec60329a9472e13091fa89331264a6e51b783da079c0e451a583d20a128d1c24b233747ec8d191d6889703c4225517f866e0cc439d922f18e545b62b795eaa1231b943b2872082b30c6c34d82fb05f207d40ac90910e9d457e0c381410391457610481c890f3080c80c8879285925b6521831512d9131e3a784c70ba1453638c87130e9d451e8a3849f093226528a3caff093a262a7fac3451fe944f633d86ce8a6f06042728341016a14da1dec75d0b3e12641de5133907a2aa48cf8a50a23b139c0ff913ca19712b436850b981460fea85ac5910d324b0a853c4e3156d04fe107813ea0b716f42df874ea09712740a7830d139d410e1a594c48d0b19343424fdd8e76196a349c69302a250dc8cd4f858e921cfc3684eab8ce219dc2b04e91a7da3f72742cac5062629a26c0c7652649303612a82510b960cd24e8c5910d320e9a4e1d6091bb5270634c848488bb00ac1ba436986d20e640ab845c937f02543e6445d890a11742b049af8052067e2b4858526a504460cf81110279267e24b8151286e509a46ec48f062a054482594269193183ca5948978a0a10d2418d42510e220c47c248878b461d7424d955490fb0814a29422b8c7a0acc1154857a23a04e2422c6a5289520b61dc93b726e520a625e926e900f0e4cae3480585a60b3481e47ff881e1f6c76f47fb8b92130c1fc47e5814a173412a45d1aaea1192005c4c32a590026235858306c21abc31d87e5001600241c8882d0eea20a4449888710fa174433247e58c76160c2b5846b0d5e115442288430ef2228c99a47e19086115a3edc3fd18951efe32687bb897a11923dcc14f0f7650b239cc181068a06c20dac4e103691c763b2945484b3094407582588def154c2ae86848ddb14848ee46b7a4ae1eba340c317046d140e32982aa87db18ec08a92b2858f09fc11a41d5840e0722080c0e70c5e0e4ca0e83c9083652c207dc0fb03aa0402161c353029e1efa0efc1ed066907461f689c70a06077c34082c3138a0fb44e382c713921dac0e8896509aa136c27295de83bf077c479897b03a2259405782c3138a0b1c4e4876b03fa1adc4df91fb0f1a1e4c84188732ad614a44cf848b2c2d1ade34081df11e607444b280af07da271c16389c90ed62374291860f20c217bc2f585e5019a55943a787131bb11a060ef88f303a2259405782c3138a0fb44e382c713921dac0fe88dd13961d5c2739251137e183c144898701b2493c4db86350b9e17b42f3952f118e55944e19059134d11ce3ed87e4858725ec0ef88f307da271c16389c904224d140e88965015e0b0c06686ec8587077c47983ed138e0b1c4e48211268a26ac03881d112ca0a244c380d901f21e3c3d882c2882b12a485243ed83be410c0ef88f303a2259405782c713921dac0fe83ed139617748ce89c50422) (ReplayFast.packedGroup 6 0xab40f581f1134e071465f93ab240e02da3c5c569263902de4d38249055a30f461480b72062302a05bc1a3055a3264013808b199e04541b290d1193615a420188b10772206c4128c190ee61e2c05b88de8e5f4ea46418c2f06ca04545f789a7182a4dec63d808b03ee4ea46178827191e01d45fc80230c9e0ab465f8be7008a326411f82130efa1f2c92482db0e5d2fbe4138c8f0af20ab43a381f1066e11b2413d3ab0582209c60a89a7855a4332413c51f0a424ea4413909d27560b0464181150c760d9465f8567008a0ab401389a718a208540448bef10f61f0440d877d19322fe4868920318f222dc6464bef81be32ec28f85230b6a16ec64695d918f5269e9d582c1055a269c8688c78934f4eac160937b18f6022c0138cbf0ace0ab498e89a720622fe24d3cc991036147c29081f72752209c84e93ab0582320c08a8365055a1dcc1098c4505d209e41104827866a316c1608c2c8b5f006c12b41f7904e1d2c3a086cb0b5e14840fb81f50a3a07ac0f8948f095e31d2413c5af066a316432782ad0e9607d45f3822505fa1cbe1538013104d0cd619a82b527550cd614785af0e8e07c49d582b918d60cd4647807517f2008c65f8be7008a08fc02393cb190a1cbc1dd80790f06401c9248291134d2c5600782348b5f0ab465f93a927560afc5f78be70a7e434464d83ad180620943c4903106022c542d78c0a97df4eac15f8cbf055a2fbc8688c9b20622fd46054befa7560ac415d82ad17dd2fd696f88b097df08941808c5b0af21d2c0fa82fd0c9e4a941534b558572444a2d7c241004601e42d78c96962b31dc58a8c3896931bcc3324b1582d6302a515ca2b005600945f74a2b9862008c5fd42dd8ade0b7400248578056215a1b9c02b027a43241b949b98c7a585a3a6c2b92a851cbe5fc816d19091a1e2cf85a313d1169e2b4802b06f1061681d802b263d037e5a489b9279626e45f38cbf145626e45f382250e9607d417e8b49091632fc022874d0e5e061406f83fd0a3a14846368569095e2c5425686a90cf20ea4343814706e230dc40e947f02661de451685ab0b4e1d7411f9430969314742908b49291e26e45aa8be703ea32fc0fb81eb03e231d4515c23d14552d565aa8b4913722f9c5158cbf0a3a148411f948f180d2d5603a89b896931d0439789b90cf213543a3918d0e451d364dc874d145632fc5f3823d047e2fc45fa4b15830a4d8a515c1850a3a147c515474d937201d43a687410a3a14843a586d1291e32da515c9e31562136c557474da1d226e49cd83bf17ce08943a6874b0b2e037c39784d50e8e1d0400a85e90e45272e96f937293731d043a384d50e421cbe0c2937f030a147428f872f145628b2397c51d0a3e4eea343c1850a3a147c5858b0909b627da289c0db0c06177485544b98a42147c0878461188d101631b863b0c7a439463241498022006c0a4418583e213540f581cb0392037c06284050972308464092990e8e1a1c26c8955030a2c4419d8b5126da0cd20c2c523176e036c102874118e607c44e58151211e07ac0e4812d0e8e144c180922f143e0cd43978b51030a489a343c7470e8207c428f8bcd06920d0c5848687169112e66408405195a26e426a81eb03e207243a3851d06920d0c58a84b918de2d2c9bd9264962b1d1c3a0851d03e2147c58a8b550d0f4fc46398fe90d0e0cd2656c4d503d607c48d381c898df14740f884d503d607243a08c7b0e020d246578b0b05aa31ca4dcc51d17a5101626a81eb03e2072408f80df039602a494c87470e821c8c2e784210bde101428f8523195632cc25c8baf179247e44a6440581be07c426a81eb03961d1c3a087230842072408f851d0a3e32ac65984b9178d037e06f84048f7b0d4407087bd2375037e26a81eb03e231bc06f89b90391325e023853e98df101426a81eb03e243346374a9f954e136454f40df81be147428f8b8f1721307684c8b8c9373037c26a87470e821474290851f0a461c8c390811f26ca44bc33c89b921d2325c66593411959287e0a892e0942f2e8450f84d9142d2e3e5cb84d9171d2e8626d84e71741101606f851f291a539c50a43ff8aba15542fa40df81be32ac1ff8c95080a037c65584072576307206fd36701bd326602380490a7d196e32d8560984f003c97a440581be33142028caa81bf147c291908901be309c64c8411182d309e205840d184d523628e8a2d0a3a147ca788b90a517140494551b38eae46ca385c755069a17743855453862e482ca4682fb0e76514aafcc76b28a657e2adac6332b69587e2f385ed0ac1587618e95108cf700b490d46738cf619cc2b043ed857e05ac1f64455822a1152b0bc56f08161bf43bd889c84eb09d439991baa49b02bc9265615874a34f2026c14f02a20132611c7b11845539612594e52385584e3b8917ca26b13ec0c69134ac234c24364527180ba49c2a97c4e12a5d1ede05887b6a43b065c377929308c60cd20e3d21d038d44d61039134ac134b2c1fc85c90e4557de8aa84aea20708243b2818d1ff613f488155f581de00729eac0bf27a94b8ea0184472af944e61029138871f4b8c1c74457822a115aaf9c6e30e3d54f63a4873f0d954c9e1629327044520be05d810c807b00f4954404d905e0132236d2a508d93aae2c6953c802b005475555e1802a5782acac0152b291bae00a86ea8323)) (q (ReplayFast.packedGroup 6 0x164c92b4c45857a2c3a60bcc170be531060b8816b1c8530f66908e111e0530ee23682f50ca6158261cc09728b930de012883e986719e4618c75f0e3d30be11b91ef1ffa07e2616c1ef185707a40e44c298e861cec3654c21838206ec0fc4c1f8ae251a260ccf41077234ba60bd5650809305638a8520981714842b04c098ad24d4a603c0470b0a4bb2602c53f019508e621c823897ff047400e4bfd8212040c0fc46858aee1a125fdc8f3124e04cc4804bf983de07cc0954bf38dd62f0a5f8d147161d2fbe05181f8899b1bac2664bed8242057a381c7030e023f4a5f4c85f09412f9e23682a6978717241fd41938326063c00e4b9b81460fe25c0cf9b28b12da6947810c96ab1814a6c4831840601cc41842998532514a29cc76309ea14e2582c0ed050928e613c87e480b7016c02b81f887bf07bc8438ed10c2611220dac1130c7a0ae42b7903b030a206c41288210fde407c3d0889327260a5c7f78817254619b40a78181238207ec3a98811036a078c04783de945718ec22a4079809209041d98078942f159c802407982d6008c03c49a7865607e246fc56f2241222e15c9392907f205c8649476904f02840fc478b8d36511a384c6db068a1c223a7c20922351bde5b48b650bc22e02325c57126121bdc324864b0e5e17ca3a5c699094e1b42004c00924e11d1e004921a8cf7002433d474180123aaa0e3c009038d1cbe00495b48da70024a68468f801255e2329c00920b5131e00484c68ba300242e84651801245322d6c009284116ae004921e8b030024a2745038012140a2a5c00922d514fe00494988a470024aba4521801255ca28fc0092a7d1476004958689730024369446d8012194a235c00924cd119e0048fb2889f00248f3444d8012435221cc00921c5101600490ae8783002481243b180121d3a0fcc00903f10a96004957508cd07de4bd8ab109222ab20f8ca8d1516292c5498a7d107e2a4208fc00924e20e8a06fc0090e1e1c542f490e30ac102de51c8a1681131da425295a6808b156c328919305fd0026022854b0011011606f8cb68013037c65b8009011243a4354804519664dd408f9377199207c461b4045a1d21aa405b8cbf008a328c64f800903ee33249e58be718e208f47b3888d2756208c60141f7a1d21aa400480890c7652f49d5413b889a1a3c23840df8a3a1484a47848b0e821d2c09d86c90a3a037c65d851f0cf2557c2854009816e037c65d8c950066404c64a80df1976002420b83c103ee33246628cab196e15ac2d983b1054a32ca1e0cc95272202da1d8cc95016e0f0464f846b197e122c0fb8cc90e8214843a586af0d922f0a152c0b70782327c1b0808926ee30ac2028c63196e085c65f804520c64afa004cc95016e0f040fb87410a421d2c65f84390d92113c6648c9f198a0a9465983b10d5e159c235800917350a9664a81f701be32ec08f8c3b0549113e64a8cb70873520405b43e1805a041c83e80ca83ef310464a41f1880a52f209dc0890a3a14845858b07092204ea0f5cb7116da12444d5419d8ade2d5209dc089132102deab693a908da04ec152813b016e4eac65f93a9011207ac0f882d317e22f9c0e28c1718f206745fd413b816e037c65d8c3b192902de23693ab197e1d1c3a080b7006e160438f808901be32ec28e851f0a16141c0cd83fd219a4e7416284b906e502de23681f7275632fc9d4813b18122fb405b83e117fd02de01580890b6602dc08a878b104a1e8409e81a317f102de1af8c05016e4dd49bb938f042e302c202913117f904ee23681f7275204ec1f0c2a50a3e148c2c08b05002215741fd413b88da4eac65f93a9011207ac0f883e102760b4c9ba8be7183e0714641819d847e068c4ec413b997e4eac23685210a3e0674087937d08c204ea0cec8b1104a1e84015836f0112037c65d851d0a3e06721f0c02b06de022406f8cbb0a3a147c08a88b1104a1e840cec13d0336548a09dc02b011216ac64c83b91162206c41287a10276068c09e811504c2333209dc843203e15a4015804501122fa46468c7b191e320c1f0808b0b6618ec08a95eb206e57a422a844f297a04ec3a986f503f6067410984390a7d16ae5fc8c0b180a2ffc9a190c90f1511b69d493ab2256037c65d846d192a0d7c4458a2b03d607c40e285750a46147caec8cbf0a3a30cc28583fd0e364e7c10e821f1036209416290df00221e8425c8c53274616ac64c8bf918162fcc0d188168b571dccaf68217189d11b601f901283ef07dc8638cb70e821d2c23686c905a64632236c51d0a420f442464335981e1b220fbcc0f066a07ac9d481f6866b1d043a580370b021b24863851d0a420f442468cb6854b07ac0fbc1f1038a037c65d87470e82147428f85ac83eb156c34140b78a42147c5f9909d1809022619a882701124dd49bb8c688113209c0fb8335055a0224634807517e632fc5f380b721a2317205bc74b03ea089417f823f008a07dc1568569077222c440e87792a5216aa044c74703e202dc19b8827055a0a9486893ab004e1cbc65f846d199e315c6058c9b06ca045410a808919324584458472f855a40c2152c2ad20621d1c0f880b7066e209c15690d1197e01140fb82ad08da333c6148c571816326c1b28037256222c49938cd31036313480389bb047e492431b82db054911b6156857908d902de39788272752) (ReplayFast.packedGroup 6 0xc2459a54598b2e41e2a2ac42b089242e2a29d60f12ed262618a8988a89f29741898974a88f15c4329870f0be504962e283f28243049409081f8a8432c3ca108a5d0b422c02a10c5a52a714d1ea779346a83317141fc49a186062682a02d38d060a29e294cc75f0d9517263b292988b8b17142e44461897a11829f7c4f308c14f366e284071ed94ea67bd93a91f594dee388937a9acf14746b344058cee10129e5c30f03a126261858988a78b1a6c329537da6fa1f929ddc75f18d54eae7a48dd9034638d29d4c4031bb54e7eaea9332a6eb3d246ec8f791c6a3f349ba8eeca73b332c257539b9cda36242018e76a72705f4328539189fa07329c7c31506122cb29c3c4af207a20a493c4709953229f4549870913b94dfe4db849b17214df69309026a6f71d0c39d86c8a6ef1a340a79418a6eb068c41f53678fca10ba962c75f25894d8e5168a29092225928dac60523694d4e2aa85f28d0f1a1c52085a513cd4d2687e8448a68f2a2c5b385a116c94d0e50d85a11439430e8618438a6832e5454e85a1172543ae00990eaa66f16844a340df8be2037a50fc491143d20c624d883098f30a2c63c483f805620fa5d0c4e5174120be071882e8dd300ec9e242a18dd20a82815c1ff20554cc618d95f8a32f107c8cb47d786161f5a97cc35525f11ee61a987b8831f063cab751518eb24542742d38d1d0916a611f85a8a64f111ca015309a4d64c245164c5787fa315a98fd08b1f89421e843842ea487060492142fb9ffa0bea7d5cfab1bb2100c7bc531d8ab2005c11a43339e463c242058f1e85430a84199530989d22f4a983c7252be61422242c5fb090949ae292926b2be14b0e3ab92c30a594bd66ae8f7907723f22376c5eb0ec2441c83c86ec9997332c1d852ed807656ca42ac23310aa08c2962d5651eae1c3c1d84c39801e016c61c8724a57f016c11a52b1817202fc00e46f1831a1bc2782c15b1e094a962358256a5331b8c1d8460d8c1a314a022d26f008a1192949c14102860072378c7f103161bc21c5c151071549f6841914aa4e3081c061810c871705ec1c587a29a07340c69b823b1cc9340e120823d1a05499e39786530ae21c3c2fc460daaba1a5ca2a460b8c161834339953c8ddf4a4c23186eea20b4d2433b91049b9f1d046e752578c6a4184962524988324c1a604c23f181148be6968eff02d63862913c1cb039a00bc8f744d187320e6c268521fa4fa278a90dd1bf095d029e0f680a71ff9480eac983a6a24b138c89251f98bd61794319956518d61c3c397467f8ae219fa8f3c25b1e0144c62b89130a34f006c99c516b81c254da8b0c4e7141144fe3ab913e8013461c8518008a29b089c8a55147a926278a8a0d4cb283944c6290867ea24b13a44f250859516421456c45978d42165a890d4cf1e3d444e2859540a2133f3c1dc8f7ca1d353b412e944ca1cb15e4339821ca1c71cf49a35041801e005c820821ea1af15442ac9331043d435699b8b949c9308fc72450af84ba34c2855c25d1e95427600a871e980f08fc6034b15843a086c2a88b14a1334e1c95a50898aa2156c33f508787f6131421a4f9d9f3a3df41d68fce87db008c1f65075a0ea352223fc47f095d0306060801ca10b089c58f507d8b96094a6c9d07d04c209746c9507d9b6e418e12f8ea2a0b73a646d4825f1e4540961288c850b01147e61495830a3d404e7b08f3b1c46067476d50059e7634e41dc8f5c9b2f098412e8d9687430e7c1d088558aa221527f7ce671a7208fc7ae4c6f99be31bc1308c1894d729ac4c18313159107c60c681f0995f080448147cd8b821f32655ccaf1955244e489806f152d3fa624e8b0a8abf028412b43698abe0da432b4fb38eb21af27d2c16b1c713e6e7e28d61076e3df27b3cf090d623dfa7abd5650d913c6e7098f1b1e4a3c2481d914114553d0632985f29e0b02e484246ef8dde5012378c6530de13c0e29f80ce8d3f17c42f4869e990b005c642400980120e9a75cc0af13e13aae1f587cc9d23080c86b4e4fa892271a721c47b095d38466f186b11bcd1e2e3b5878a9b9f00241d24dc380b608c2608cc11125534be34f83b0983b30745c84cdf9a5e337c1dc8dce9b5b02fc61743198d360c64a2a4d798ebe1472626c21b043a003c62648d189ce23426b3c439046d35461d884390d3e08da697cdc31b920ecc66e4cd385e20ec2667c12b003933362df86e90ac1332e37686a10ac133263a9952e998b12d4ac184ac8b2f0e642cb4cbf806e4f5a65dc0152a7932de7e986b11f9d31066208cff02de359a659cb791d2132be6bc8cd502de338a656c4670fc532ae6bc8cd8994736b43578dae993f49842374c9b8e820e8a34fc6a30d3e1582268c6eb0322134264cc47b0aad325e12b855d055517262e483b0992b4494ab54c8f8aa6329a646c5c30ac1321600d815e99074a342574c81a79a31ee2a9905e98f305f4a364c5b98b631e47af86b31ea531e635886b51ead31de0148c0898eb442409e4c719d723af2637cfa527de35241d68d5098db1d9c3398c6baaca1b2a634c0b5016623f260cd4bb18323cba632d4431b51318e6f1948b1b8d31760a0928e98b73c1c78286af1e0508ae3588567045530de6818e5f1c9e37dc61b8e6898b30f2c23e83d098af409c8364c5398661d0ca2a4c51812e031a627c575273131362a88236988f))) (q (q (ReplayFast.packedGroup 6 0x1bac2854d099fee08bc0ae92031ff931062048f1895ef2bdc05a80b312012bde50a80af128529ae48580af13b92676185899c92f32a542ee8a98899f55f4267466388520332127d0bf00d508ce7008d7b04be388a0acc24f050901ae8638c410466198c03586cf1f0a2e8c89e86792a664e6439382cd001e29ac0ac823680d701ac331897904a234244be497998821aa4119806b0cc61b3c33c89791a122bdc7e24d099882198c89e905e92f325e46938f271e52396478585851ade0ff44164ce38bba260a267d415073e133c2c882fc99af4cf4a31828491f302d405988f899574eb49e887cb01664f625e1d209164b54440664af79f0e25f466b8d8b15ee2f0c655826d07722c943f28dd299af335c57b8bc3077232aa66bcf8715ee362c5e185a9275a1f2c4118cab0bbe21da655cdc704c23cd25e1cce304c234ca592d2df10ed2bde6f182611ea525e6a7c8bc315ee342234bc61b12f108ce8638c4126ae1a6c34b8b25051208ca592cc410d9e01ac8598b24988301ac86383d1294e3c745ba8a8f062a26aa592d4a716492f0e11e823b1ac92c961e88d5b1e3a2bdca52897495ef090411d8e8093a70a2492c4485890a25d24d8c30d14e125f64be89b11d8a096c7aa49b184c2097c752497d9b2a379412e8db892f303c4142448594de0c3454b411b82360a8e66b824104763632129c309164901ae035848484a309e4151829904a64c7412848eb92fa23ac4ad8983240225e2337c09b178501ae03586630cde1b3c85982cd26ae482c14492b513620742337c06b218e4d5c4e9869907a207aa035c66315ee01ac3378c41291e201462dd38f03a131060358f85174619bc95b800f19564f0c331867918b607445358c4f188132ae3b58d66988305c40b78c41195609846794c5ba16619ba4d8cc5b225626c262dc17102de3104677825d19e519be86386cf0cdd30f681081e521b90a8e13c82a297570ec43a086a6828b003c0a24a6b8ed61b041ae91a5051926d6930828c936305c40b78bab195519a62e1876b06ba4f1499a850280d701ac86383d129f626aa08dcdaf19b208fc6c24119a8be4ef408d811917fa4892182c9b10bba26d2035c66300d60c146208485227a30f2182c66300d644ac6558305090b431c33743058d9e19e46278a6a80d7431c182849d09362bdc33182ad21660b2c01d821f0e4e1b3c62d866904ba0984687806b013212146a985dd17b112163929319090a523a035ccd91b6236940358d9a9a87544414642ab82420aaa035c06b2791348604c80ce987b30f482f82611955343e6878e9d1d2e3a7c745806b2a25316e77f8f071a42316ca858ece8cd32de46958f0f0cd23cb2691c06d04024512182d0c7060a19ba5f4c8210d5e2fa2337c3d113590c164e286630d9e19e469183050cdd348e36786631a4642cc6204d238d9e19e489e9399225642cc6558a6b02e205bc5d5ccef04b633ca535ca6b175531066208e14890b4c0c242466fa54e17745e94669aa0e18f476945438cde150c3344cf9a64e155a57bcaf71a2d328e93a907b21592fc62ee87552a5d2bde18281f694d7096c61e4a698512500a4c0cca31b61198e4c08662948b098462d4981a18e0f424b8c5dd04061d6c2739019069a486489f88730d621ccc9ed4307948a26041838970948b0c4ca0249b38b0a21ea4cdc2850519244e13e949491ef43f4a6d46639ad213544d988f728d6198c5878a6714ba25bc3ad82030a5621cc3c9891305162912489c96f14ce080c52e8b0f28d629a4a108d65093201bc3028d231211198e4d988f728d6481c6b484d5133633e457b828b122626044be88eb0eb64a1c43987930cc629ac904895b068e02bc62f81d925012bde4d9899b131623dca35920715ee26044bf859f1fbe0afc9d98e4095ef26cc90388f728d6266c67c898b0626244ca0290c7043608741438d43001e1544afd83a491ef26cc47b8bf11e3a2c3c4c585a517e235949e9957a91ef481c4d98af711ee3c7257bc9b313592916484828900de3fe4522499b93665402182c6992bc50c0e57b830506060c3c4cd49b3a40e1b3a4c5d125271a26cc188898a890740d47fb84810906164ca054d69a40e3782694c5dd0c51348e1438a4493a7274c1dd83b7218e3c324e9cd29218e0ed469148f793a64e341888cf9136601c447b46638cc63f1a489c313122533e66b482bf276633e24e9d38d05160c444d989d30b4635949e9c23b050e2c547405125a89e2a5a182c975060a29ba57bcaf713160c2452e4de19bc2431c866821d0aea10d26f0d0cd1bc10aa609082a89adf35bc9e94de1a18e086c10e803b0aea1b3c0e68725135a3c746f0938d03a137865358a9d224a37824d0d38d06222682890d1211e11533e87e8442a10f421c226404582ba011493c4ef58226045477a53cda1b2111a261c435085e130c5e153538aba4d4a7d5c343227d00b60169051160937467d58dd127992c9e0a78b26a99743b401781bf03721d1a847cbd3211e2f12a5dc75d0eaa2f4aa59c7150e1e34baa4cc61b2965524e99984469ba310346e84269816a09a2a46c201133d522e0f695b8a903111c2ab4613888a571c3099008a17306442694a5b831a42e24c4cb0f13122c3c52d830d12dd51feb0684aea23f00ac88f500b9c8e402c77e883f1fcd51a6090801ca4f340d41e19278a8bb) (ReplayFast.packedGroup 6 0xc544888ab1155247745594e4197a2254c5ea8e41176941ae4fb834d1621418e8f781ca9e333c649d55061a07a12ba822c501039930ee9d08c3aa06b170ca3891bc987730ec8638e59a6d20f4261dcc3b231a4b6c1ff85f70aea431c9b4946320f20f2c3b283171cb21c82196c32d07614056a4986969cb31c6438986bf0ca130f62fd84ae9877463416c85750e4e004c99e946325b617dc3b28c3d2042140c0f4828d1876335a474c20311d11d8e3b184f52b910a0e141910e954b2a9472c96029d4b3a944c84fe98d62285a666cccd066d1ee606c87b89ecf3d9c7bd42b18562516a5d3c06d236118962d08624973b2e745d34fc7a12a155c1424863a4ca218a7cccf471e961abc7a74e9d888e500c74e4f199e3252fa7c3c1a31bb53dae2b492209eab08249134f53a6b60fe27a2c0eb08913aae00e80eb1d553cde5b985a116e93ca60f4902881930324aca4be19c4e38dc1dc8cf6974f2e9c26f8be09e4f1a2c3124f19834e06a46bf4c2b88920f7c6154f0d828617ec0dc4f0baae23a2a46ec06d11b930464948c1111d93b7673f8fd1047e358a769c2092bbd3b3e15b8e1d1e9e0ae476c4ec595922b0427389e89d4b3fa45874dd19ba2332a35dc75b0d753a7ea4083ca828b06e40a24e9d888a110c07795089c1b11d42ab42b7856a38341608ef2856b0ad415b8e3a9d2f1e049914e8b83de07a40e24e81813e4ce21ddd4a71d020ed41dd8d409d033dec1db8d5e910b18144424e6588820f2a075c0eb2be939367e88f7f0772358a720c20523b9389639e93ec8297052c9b24e2388be1f8c8d39428949f18143018a4e9c2b08042c441bfa8ee15bc92f41b9837e06e40fc4e019f5a0ee46aa4d2f9fee424c6974de586be0d947ba4de3a0f21c8217fcffd05fd349e23a8d269ba31d14a2c4d8da18608d26c5c52321c12c2658884d91611359690f8ab0935726ac547806d1271352e39e8b408c5316843144d018b4241aa636c20323b931a698495f08d1f1b943474bf597ea49ba631d1c72a9d2fd69ad90148993049c2644b9b816203ea5a0c7430e92332a552c5c1173529669308ff70d2d281634b8ff70895276e3a08560936306f46024915a18a35242088cdc91d70d041a68b40904f352ca8b8f6b07663e522d7ca2d015e253a196c5cb065a16bc28147e78026006c9c5821e89a71bac26947678d661ad46f74459840a4932159d26308b21582158c2b1057e0acc70442b19c4a0ac476e409d813a209a384c01327d51b9e6348a0487db1ac42b383ec8d7f11ec5d54669954a26c44bb463598c618d467383b519b918d61db83bb1b91074e3f387eb0f4e078c0bb817f22b101ae85f806b231a01ac31a8767240e074a1cec395073a12b2305d5d50a0d01ae31a860b0ece35940358c290e4e15d49d0801318d619a416c406b9aca18d403582890c161d9c2b886d30d7e16fc9338c6d0dce340431a828b0c1615c403586d30b7e31b4a63865d2abe0a243068d8b11d612b41ce912b059a435c9858709122a53b412d944c91d718d4145860b0ae201ac36985bf18da531c1c4857d0ece1afc93383fd2abe0a243068d8b0c3e0ea41ca88eb121e44ac16693a121ae4c2c5fa8de51d16276c52c80af13d5340686b8d008dcf0ff430f912b0dcd23e647c89df015e24326b2c6351a8b182cad44d01a0be340263bcf331e8a10047a64bed840a50ca536c40f1a89274e6c6889c935f435c1d147cd813e0fe2376ca8712e60c3453646e7a9f626ba31ac635096a01aa31ace2307a22fb437386350aea0ff41e586330c6231cc89587272742004470a86ed0bca441c720839507ee3742376c3fd0bf20ff42e085111ba11b9e373918d0c69029e0f980a68dcf388c31a85750e4e00444e986310c664e8470083cb06ba31cc0f48d010dce17942f786ed1d0239044ef94ad297d1b9e14586e70bf21f346f146e78dce0f425facbf51aca31dc9174d018546340c12d823b9a02090411d8e4c9acb34dc7328f391c4205ac94b4a59a3f61e343c9883d10e635948cf902b14b13a2e4f0834d15553a0625c8f990542164435346ed87321bb272cc09f03f11b9e25785e707960e4c1cc8ccb22261b9cb0f4e239c0218d471183fd299244842e08e4187a218cc3188e410bd61c4c9ce4e41a68a1442711ce010752187c4d74e1588da148416c4e07982a1c3c3a091069c0344ac31a4de593ca0d345614bed97da0c1a4d7d4fd1e423c2472b89af1b51378e54d890d1542277c9008aa69bc3583ca29898d062226f26ddd26526b654b26dccdbb1b663cec2088f369b2b01b43ad8c9097db505425749a797da269a31ad0e31b2a0a243b7835d18e607940f382fd1b7218d4183905a9ba70adc1608e068c6b54ac19b90610c6a43ec145905b29c624541309062922b0a8c48a8db69b731dbc8308c7305120a2c3f28c57085e2a7450a8943015e046a6cac76f049e3654257491593b624526cad41505160a241ae8c7303ca0464a95863528ce0cdc82f90cd278656f42aa92ef05b123d60fe88f491d308140ff88e893b70d341a189da93430d045ae4989869a0d0c5014307860e26844c44d8da08a53725f9cbf31995245652c8a89122a2aac8d18ac29b17122c1274bf59b6636f46c38bf519b535a62948fff1a6535964f0919f13ad34ce94091fb01b2293a693c52308bd0c1e18389889a1f)) (q (ReplayFast.packedGroup 6 0x3fdc6e181ed2a8926be82089ae954b3fbc3b1825f154a3a9a2b2c5651f2e3dc47168ee31d6a0d8c2dd83231e811e1e03b878726413cde39e8fdc9dff0a2c8d693972a6636d276ec5cb04a9356610381cb0282050c6ac4ed7a1be57542864e618e6a4fa2347c75f28ca1a3c6184e598bea170447b4e4980264662711c099242937a60618dd09b2354cc9cc8ccc87370e6c6c84dd1840e52c26dac3a309460e9a068c58d01a1364e02e815e97e75804a0342eb85d62fcc0fc4badabfe2eb42ee8ba8994b1a646524ccf87960f442578d870736333a6c8c5fb295d361e25794b5096932b623c8cac9ad3068c6e5477786c201243bb460ba4aa182a6acd28f03711cc639886b8992f157c14243a58e820e92508cf4b1cc208fc698418f853e063a3f8c0a3192e1fc2343c68713ba28442d08a0e9aab54c4a8a8f369a5f4f3452c4bab8e1e1c545d54d118e2e1c443f84d0f80be00722e3d36f0b8d33b67918cdf9ac209047e749cb9e663d2c6988e6113963c0266dc5752679334e72f8f3d1dae08ac77f4cc98aea17d264bc4cb07f107d62a881f49907320c60c432b814204841958c969907503c12d8cde986f0a046694bf381420cac9a682a88913352c24445658aca3e542b58f928acb15942b38f969427284c71642a1a0460a82509c2c11f2d23ae4758a13068627fa5a7cebd21563f3a58ed189050a1a5ca514aa59c9234423bdc56f0ef510462088dc91bda102c6f4441188223e4c2068fe2882310442078f8c94871d0c39d944685430a842b045e1988e335a134c5e104d126c63d38853231e4a54a13412b83e604ac07548f583f623d24d0cf3d1dae0ae470c498993122684521452f8eae14ba4a6cd9329c521460578762908b08146b44763963a36f20a5ce2302950dc62b48370886f0e4ca6741b5819a00d44d840f3a31a0c749b481b5086e1c54387871b01e60f442b883cb051a4a343b1831f261a1a0c257855d1a5e21123b1c70f0e2a1d042b88675062e158474d8be2886f03cc97e81b5872a03ce318863301e615c40da85e50bde1c6c3878e071996320cae041b581e618cc89840f3a31a39649b483cb0c6203cc2f785eb0bca1d8414494031ba206d4afb80cc836b03cc3b086310bca17ac14483570bde403c1e594031ba20f2ca01831707120ab437983010b9e1c9c162800f0022004c81a947102be12bc3b19155154a349c0cc81f9292e10dc4288bf3129a56fc0da8b42929b2fcc058894d15022d3c5284bf3921e24bc48d8933044e0d0457b8d86969f092c1a08d90963b336c11f8d86929b4ea476e939b047e35646708d5522da3502488cd3103463382464c187039103ce9b480f3231917b6384945e81e7430c2f685e707960c5c7fb876f07a2122c18085cf07521c9c89582c52152003c00888c906ae0a2492c894d09aa03cc0cd921b208a3dbc66586d517e62c740e88a811562244455b4b1d83a208040368cc9186e2d2c5a78bdf163933265e98b2f17be2f6261bc343218a30dc594822715d92fce0e88933129e25541018faa929b1dbc1e883cb085a4a34257839907262fca079c3cb07a217b400788c90512007c00980110bce3fdc3b783890b9e107407984a30732343c66540f389aa0ff425784f301e6214648089e303a228a486b8a3081e703cc428894d156a2adc6648aae929b07440368ced1b6a2bcc1138b2e90a307444aa8953129625341a68753284e4904453885081e7057c190819903f203cc21b95bf036a25544a994871235244648890c58db63eaa6dac0af069a43120dac351068202bc6bd8f4f1b6636740da8db4a1af01b4a4650c59af63d3c66d8d9d00da4d52464d2e508ea2322861c3170ede0f441e592f10c622f8c7b1c5750bf12f8e2df86bf0ca5152e351854a947f0d7c1b08f62943348f45f18bac802b0054ab2854a8b8f0efc22240b78b8e02dc50c8a3f09ba28da5f1d23d148613945f1509d8eb21d545215027883a134c2854bf9850a2fe45824fe9813e4d22748c3cb280601aa6ddc4d709c62f32289c7550a252e861898e90973b08f47f440c9a59203222e3cba1173905668138dba81df03bc90940e981d20562141c5c7050536b61038dac871712541c543698aaa0da23dec51b0f7942560fe9142871f0d841c7509386be4f8a848c5752211325624d8c94a05b125c816507b813658227a0c2b92b6d00162b780049c8315c4af04cb38ebe42725a0c30119650e568639369072a0f424dfc3971d550e5661d839526be0e54251918d2a664d4caeb87710d4e196e2ba8f40872f0e5c7a243958aea196c84a8395187626fc3b28e2521221c842e4907922560a3486390c2937f196c2ba8c3b0be6170489590c70859196e61d8423072a4da42ba918d09160ff42e789bf0bd21d9438984af08d22d0414693a10a960f2c23a8e41058a196a4dfcc3b08460e549b4857509160ff42e795330e4e4e8400783cb074e11a423d847520f50e5661d9093072a15d421484212b7a42544df43958aea30ec862909521ae17042f987650e4241e41ca89b4a1af10b41df8442a18b30ec20e9170a18710b4aa090d90022006cad18b050b2a0f2a84ad50f28d9196e2f485f10e26196a849d12b0aea08242578469091630ec1fe85cf2742431c9b481cd1d1649cc20e850509f645ec9a98465079611ec83dcf4106b2390678d81d11c82) (q (ReplayFast.packedGroup 6 0x43241bc430585160c1217bcca70abe0712179c2f31586137455042f389ae2a7a141c44305061112132d527156109662b983d083c33c047a586b11e9d02862b7866c813b0a2c72c4045a6d2011203ec50b09464aca03dcd691c590116083828704b201140839031063a0c5c8079077058a028424590c7050e042c082807b00fa0a2c217906d03c2253478c92b5013a064c2518ed684ab2b8c5c48b23044e090c3e7914a83c3286c4ef8a1d268627bc4fc87590fad02860229031063a42948638107050e01f41458c0f201e087c16290770aa6078498f897d0fca4ad412a80a1085e57546c08ed7016e4d047ec41e1820e0a1c0f082598fca25320f0d0c7008a041c818831d214a10bc83690d4813b409404e8193134e30320dccf85258906be2e091a2808b011408393691b523c8c1308f00824304841798bef0039058e7918c411b51053611b855b0555011618086c10089029e4f1813314c501160e883010216029c18a830d029a01148109031050e0c0414590bf035e2a145248a8902c62a0a0d7c301217e0a2c14c8a7b148e29dc53a81638bba46d2022c0a7029a0c04a888044829b122c8528162808b01140538315020e042c082807b00fa018c0f083430ea61b6c18a8287051605344f389d70bba06bc30291530a2a1ab4313414d8602041c085810500f601f4031828b1fda577c85f84d5025a06e40a68ac715610786180828b13d647bc0fc90bf20c6577c0a68ac309aa04b456341af850e0c04083810b00f601f414590bf13ca2afc529906309aa0782022c0a72a92058c1a0804482c70c5468b40458516029c18a830102c65444aa48321050e042c082807b00fa06bc55b825905ee1a940ae927b1172011212cc30d062a0a2c53b897114e906be18a8ab70db6060418a81af157e295480c8813237506be18a89710bba294c55c86050a321a2c3134163814e0c541898a62814f40c455a83012a222f64145807d00f60414085810706020a1c13281632a220c240d781fb0602316c12c832105ee029a12cc5dd0eaa066c12c81e1118e02d4572425989aa4a3450c40a78642029c5da94e515e106be1908af517ca2ccc1a091c304960bdc40787dd0fd209a48eb8ba9014e2eea0b1c28b02c63a14562830913d1058e0b1938d1569058e13281fb03360a1c180951102c60c2452b8ac90bba181485f8ac11d8a453a0b1c3012a220994143807b1176058c1188a790bba0d349b48f5d047a399a0b1c3012a2222ec132819b020e01ec03e828b053226242ee816324222d120b1c10502160c04143951105320bdc45d81070bba066c4c4875512da18140fd80a7168e058cae6847309ce453a0b1c1fb16ae48b4a4e84e1248206bc4628163259d029e12c80a685ef006caa38155194249ec39e8d8c814f007475583eb014e5812132c1070602042c08280630516099417b938d06121ba44f4cb5b05322cca374c28704ca018c082810b020e0c0417b938d061225b4a8888bb00f601f42ee86050dd227f483190bf09aa518423946e9850e099403181050216041c18082f7271a0c244b686052a2222ec03d807d0532280c83190bf09aa1ba4239496d95ae0a6456848bb96ba0a6459a46e98bba5182239cb3105322d6217bc28b150e27a490491d50e9e11ac85f84d5025a05345608d17158d09960838287060201ec1458265158a295c4f4920915921d540f084d51ea9099603d807d11760c04a88830906420a1c083828b04ca3b4c6398f550ea2135423992ed05ee2b440f08b3288e70c041848b350dd20bda0f0c6050bba0782132c321051629044fa898912da427412586db0bba454c11e826508e62d5245dc287232615440b4489583f651d2313c6db0eb24a7444a88bb0c4e1ac438340e98ac23a6c074409d990a0272176c73d05da2f9a8d9c6790ebe4c1a8c8c4192321469e16290cc85d30b141748c4ca34b109462550e7862e439a8d1c573083217d28ccc69b253145c6863806a9f5700447d59258a2db05b41db8856a2cf0edc1dc8fde9dab332c1d24e178562374e6e98ed51c2d03ae075917aa0ef081c03e807b2bbd30ae6159076a2b31cf49554833935a20ca8abd48f095e3c72605c06f121907d60fa857918152c7658e844a9ff307445c98b85172a250c6918a9c9fe32c141464f059e0a3fc2794c2051ff1325e0f7818b192d0dfeae0837e8f7b1ef4794514583da082480781c52287041c33d46118c2251b289fc859049d07763ab91b303ba494a89ec49d00da0c54a2b513190e6076c8b34c758c7a044c63a5125a3c207760ed81d703ba0592890c151092a491a889c0830b46357a887c4a52149442618d95fa9e53128c1c995571e521122883c75d22ae45423dec3930e7e1d2425194108dbb1b743de4e259c4a1722871d0e313c943ee87d875d288943ee55f8759158125ce4ad834112e5438e1a08a82a1c3070c08c4b69841a2da286fc20d08f6002286bd37f16c1430e3719540958f080c0ba87a710e214aca19875d158d1fce18789ce8bc715ac3f987f50fde223c2a788a30bc6199e2cc8666a1573ffc07d50a98106093a811c2b9275d3f8e13c825124093f7623e8d929f570a243938011231a0b148638575050e4e8c9cc90df03ca1b9499e85c301e647fc13e831d06b2332c24684b31aaa3f0a7a0c505039904ae0f7812a835b07f405881ac9d4f) (ReplayFast.packedGroup 6 0xc74a6b88eb2be6064c1a08faf16722cec1ea8b3683271a1c7e740bb80c201641808287041a0a2c05d90c7181e403c0c88193234e433482f803717fa0c5c2a985fb019e061c1fb8a49033639f483a823f2015064e106828701760cc40c8c44d1885061e1778dc28177016414380bb030e00dc0674187823e461a05dc1ef03da0164143820d08d6061c2c080bb129a0a1c08390cd25620c5c42a94ae8177066c8638c0f201e4b1c6e891a705bd018611c8a8f00c208e405d8287258e26bc02c90c720be43a45018d60817708e40308287135e0962030c23900b20a1c10680610176047e6219041129902ee071894c80c302ec11c90c706b20a1c106828b0206041c8d390cd20be00dc69e831d062e15442aa949f14962a3454a8a9714de25d442a8759029e047c03081f902fe47bc0c8819313ba2a4453e81fb06821b7208fca9714de1a3428d8a4b0c0e0d540f685fb29ae1a9c53e83b104961b543f691d6817708e48638059050e0834008801700364ff410d821f16d24ac416285510176025c04d811f29ae34f44ee8a8b14fa0d0463b4239a18e083402283cf219a0c5c1e583d10472006c3f44239a18e01141e783d109160f2c1c490cd063a00dc08180a9041a0a1c6078059051608e43928d8109aa0e6c06791ff095e43ec62c81f902fe278c23d897321c607ec296913310d911ee62f8ab087371c948aa8c3d184108e61e791a70752303c863900f00b20a2c11c819b018635bc16fce391de23df441f8fd284730d6402290c705160a1c1e7905f293e433418e8555062e00dc06786bf0daa0f441e5838910aa154c2a88059181e427c8d3820d01c62aa428d839b251a57346da84a327be349c55b8041047237943aa85dd149e330475f8faf1de239f483985bb05bd0e6e143804506b2431c14583cf20be527c866831d0aaa0c5c01b86bf07a221548d3900f073612ba11cc28b12fe2954562823915750e6e022839b18b2333c0c8819321810f3e1068045050e0cc6071825980b22532071cc81240a04348c382c501c6303211cd19f1082509a02cc28b079e54cc1988239201e096489589a90b9e0a1c10690c7117257bc8c682c50aea374402c831d054234f452343cf866208e48078259225626a42e78287235a3d049b4918721ba431c8c6831d148e12d41dd4331a6d2431c12c820d2256043414583cf2a66016469e82c7201e37448c389a9231a0b1419888eb14210f3e23d83cf2256461c143820d231a0c5c6e18a1088f708e4106912b021a038c072825906b2326c38986e3218e55021e7c3cf218e34f21e7c9a92256461c86e8239235a083408680d3201e374412c85cf050e0a2c1e789ed12c2283c50389ff141a092c10191dd1a2a05b470143cf868e0d0457d8ad3167e2cf418b875d23e22c6a11cd00f04b244ac4d48287041a0a2c96d85f7218e57bc8c682c526d23a0416380591d160c7418b90ff1a7a08e49d48687016a0f3c3b1834116362b4c113939a879f29f41a08db684b3403c106912b008a0d64143828b079e4b6ca8c825907fe431c8c6857507960f4418b8be30be90f3e022912b1ba2083408680e3230e0a1c14583cf218e4634607857507960c7463c940308f610b4aa085c11c4a17ca23dcc79008a0f2c50d8d87095e165c23d9393204d0f3e1068045021a0394852928d1dfe533212cc045021a0394145861d04b21b0c2538653001252dc60b425984b20f3c60b89d10ca5291e1458a4b152a294c8d68a468d7f0ec450d86bf07950b8e9fc8871115e12743ad8b7f0d1a0b8c5ef4a579b762e3a529ca9914fa2a34a7289dc94932d945af8ad9163e42145b180e120d2530c9424a47951a25d4a358c6d152528fe0bf90dc85cf02e40db8ffd17f909de0a7822701b201b407c87910f1a200484182e70e6a09da3edd20512991cc639487308abb3eb420087db1ef513f627e926e86d315741b44a1d8ad24ba2078c0f1163909a61a68268943701141e84a038af64242080c045020127f676e919485db1d2417649f9981e44fa163c057058d23d60ff88f493eb0114938482f808a20ba4f7c363147d27ae0f79454872f003c1cb4179861e05e24f4c7611c0d184e0f7861293cf15c4a5949df87f23fa41f942ff85fe0c7a4ebcfab0e4d26a64d485c313ab011414393fe9353170c88889a9041a04324d4c28724b5269eab0951a9347352cab284b292e30114040496d982a193c13e903491771c3c00a47d78ebe00549dd4239851617dc1438ad9151654443b292db13522d942ba918d26d21c9c9d090792c3a0c5c007823916ce4d1c58f90850eb21f5c685816d1bf918762de861c91730834022816926d2310c9fe90c70aa6421a416c5732491188e61684291d15067e02380250ada4dcc1dc823f0b0a206c0cf93e1213620b4803862304024b6499143af875e4d3c3c088769027041c041480f8bf612223f4cfdd0a7d1f3e840824e8d5b17b486682d1036e06f4356867b049d1ab686682d10d5a4d1414642358aa208d2356d0cd2abe433416881b7037a00d4356957103f217ec37446ad813243340de81b72ae207e416582d10d5a0a1482f8551281640f4aaf86e9a17e12ba356c099219a050416880350502156a313c627130629ec1868ac88c4f189ca2e89d48c4f0c5418589a28ab731cc9a2873f1fe1138639f843a89bb069c239c02b027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc410f85550aa6154404e82d3218e0c5c16282d1063a0d5c1ac95a321d61d1c0f8891304ae0cbc4df83b12baa1d3c6c0846f0d4e01f421941f1813a25320c3c09d218e020c1438186813b027406382c505a64da44eb90c703e2031c04e912b26d22442105cd3b1a5a20fc68d41f19a3a35046b18d311a2a0c8c40b90b12045027604e90c700c615d416882a101e60be48958e8b0e4e003c00883cf03e2082c8aa81c50bee17e496e92f10eda572c2de83a30de2311c69e8b6127524e6c11f8a8e83e30b442ba809d05f244ac3938011079e003c16289d71ede3a2c15090c701e6018c1ff85f70bf24b74ae585bf0b7a0e8c3978c471a7a0a145b0835727524e6c0e2823f03e10ffe1688575013a0be48958727001e275c0e68e8b05420ffca318651188e266a1ffc09d05a244ac0e687190e2615d417c872700220f3c0078e8b0542431c07980632b96179464d8d3d0e5e55946a584ab092654745b043cf8b82580c9c885f885f344ac168809d0542431c2ba80c7058a0b4c4eb8727001e004c0e684fb083a3d04822862301e6018c17c85e70c6218cc2e883cf29da0ffc33d8a8e87ff522c0798c4725c652242eb43cfa08a0ff4079819b00c60c741e784b5135a3ac412d8dc6879f0ab418e84b5135a0eec77a837285f354cc2f9828d0d02526a150d12b013a018c1688dd0813b431c15080f3051615f42ba83ff013a0162150d12b0542275c8638624854344ac15080630b750a862ba90c7079e15f42fa85c1058a275c150912b018e0a34223831d062e0be21e7c9d70afa44ac8638575018e0b1416982ad051611ec373853f079e0d042d4453f8b9e36cc6e08d9d1b7a15a40ce863d107e541c0b382590ea614fc93f89348baf3d5c7cc8b748afb431c89589d700c6175c863857d051603cc2f786670b520d344a08a988ccf199c2be828b218e03cc89580630d0d1afe4228a928d0f24e45048851151d19ee0318a108ccf15f418b828910a917363bd94768afb173489580630af9189603185d7a89a53b412d94408b9b0b1489590c713ae15d415087270022003c03180c701e60a3418e831706b2296417c8c830746326ca99871321850be607985cf060214fc2d4834105f223bc49e890b127e24b449b816d0d1a180c31245a9aaee23f2063c31d018d14fe07983ce87370ecc02487868663159c1cd40c785a20cc40638e3886630cc4393912b007e14fc079857d86ae428c02c453fa2560cc4168857d1ba20b441988cf705a244ac393803f13ae0b141988be10afa38747b7853f04b6380a2bec2d1058a0cc42ba912b0e4e00fc4eb8be10b5216ec18b857d0b9a0a8470e83cf06821a1c71b42a1a1fe54cc150457d87fa1c9c01f801f0aea187c14485ef10aa15f42e6ccf319aa096c677457d9c3a23ac150857d0b9a360c12d8e048b9b17346be8c091ae51736535825b047e37ca2d4c47b0b5216ee1ab90a3001516a63738cd51af614fe6bb8d7506460f3a23dd0ff25ba0a821e7c9a512610e6e380825886630b4406380310e4e38e216fcc8f20bd0a5e2b5866d222a22da11cd0d90fca575464f421598f61fe2109c0371cf1064e2e6939f194d047ead1803705a201fc1ab905f00a2013c0fc95bd0aa6062c16f40c785a2387406382d305a238ec16282ad04c2431c7f181931bf235f47058c8120be18f41368e2b0aa6155465383212baa047c67a93ad0f921fd414b93b1021e11947144193818e3f8c13082d305a238ec2b582c5032618f46bb8df51902417c1368e0f0aa6329c08f8cf1275a0ee43e585a91046177c9b94193818e3f8c16982d11c761bfc130856b058a0ab40c98d771bea320482f821304da383c2a98ca7023e33c41dc82390b51064e16982d11c761bfc2b582ad0326085412cc66d222a22c210ac2d305a238ec1568193004a585c06386ff0ad6085482f8e450aa6329c190866d114622a43f788232762506c71e87f91c61085616882611b05064e13080c703260b4467e8d83020e568c82f811f2715064e0638fe305a60b4471d86ff04c20ab40c98cd51ae600c42c28215002e25c4ad14215842e0d7c2b5866d114622a443d81371046175c001889c8327031c168905f0132154c12b8cf7023f0b44083947d031645740e0867a818f0b440c9803705a638ec2b582c5218e417c08f855104b2085412e85b51c3238241af863d018e33cc458881b10f616142c18df71c360c5c7fb40c79c320d7c71d82ad020e568c87380c71bee16144dd88a30662387c0e081bb0e8d0cc62b586fd0cd90b7e18b9047020e107c8ae818d06b20fec92b8d2f051909661688e0284730d7c2b585df0ba64dcc40d882110f6224c3334233808e08fc01283b9180e177c9f041938b9e08cc12e82611ae9047e710825d1c09038e696825d1a2502ee67f8d1f1ae220fc6a4400b80b20a1c0058107023d002e145800b00b20a1c10680e3218e43a44a690cd20be0c745018d551ad9002e02c828701760c74863805900160a1c0c3828b190235545a74187a6ce253205dd0cd0fb5002e14580bb0dee01641ac8287181e1c7c6c0907d129a016414580bb0dee303c39283590e3e002c1438d8120fa431c0308107219a0c7418b88551422097475d8ebd1d5e10049a340bb80c201641ac8287041a0a2c05d8011002e006c9fe8b69256214fc04b809b030e303c10d91a71fde) (ReplayFast.packedGroup 6 0x45e23582f68123024408b92eb1e65045e04892eb1ef2011c08b8567012202a40f8807d013a031c16282d305a20ab420f83d107960a4c7b88d491dc60d8c01181130c7a099c7c082951ce216a42c2813d0aca04dc3cc429599f23fdc23482db10950a4e02386ff0122107c08b83fd018e0b14156901720be154c65383211dbe3db42d98363042e18f42f19022822f0244054804700fa027406382c505a60ab408b92eb213e3e347c98ee1083e1bfc12e8eb31fc639bc2d48006822f3ce42128f588123431c7998dc5013a09847be408f8fde408a023c2d3218e3dfc1698f4f055a0b4c06382c51de6044c02383fd03e20ea46ef81a306e5011e023809d05a6431c84f80c7058a3bcc08983fd055a3dfc26e8f4e808f027416990c7213e15240f883a907fa011c40d88771efd011e04781f1218e01f41e583d1013a0b4c84f8549200e011c79e8f951f22107c7b983630b66097475b80911f0611d467c847a81231fbc16282d31de6085c1568647022e21ec16d85851fee39ca023c7ef03e2431c03e83cb07a200dc063854900460b141698ef30226085c156835f008e1dcc043854508aa500c7fb8d0f05b60a5414981170c6e0c843f380911ea20c8c761445586be023c0f890c700fa0f2c1e8809d05a6427c1628ef3042e3f3420f82671f6239fca6285b31365099e23a905f0aaa117c3f184fb0982048c5fe8708808f1fbc1698549008e39fc0f890c700fa0f2c06382c505a63bcc08982ad1fee0b6c14a81170c6e07c4863807d0796500c16983d11f7e024623a8e0d2302117a047c1f1218e01f41e583d105a6331c04e909f0a92031c1628ef302260ea41fe82ad1fce3e5c7b0845d09ba206c7f28843083e023c0238e891d3a38342ab8fd708d2191c22a408f87fa044c7b084dd1fca107c7da845d104a1e8440d835f0152008c10b87730122024c0478ecd04ce066ca3e80f527c208fc7f18e8884cf33440118113026a05840b3877f0fb2099a2a4c2d300fa358a0f8c2d303e21524a9d8f7e83e354ec2a48f33018e17e401185f50b7e159c2a481f1058a0ab437f8c751dbd184e1308dc48bf3152403e953b1a8104de04c81368beb54ec2a485e7813a3df22dfc5492a763dea2a4c1f107fa031c16285bf207620943d088171dde0b1406385bf03e20ff481d88250f42205c04e8ef10bce031c2df81f107fa40ec41287a1102e207c44788211126027416990a100fa0b1415686ff0cda150c130854d29ba187c2d0859f1b3e34742a4962112f1179e06385bf03e20ff481d88250f42205c1628ed88b7f027416990a1018e0dbc0f8807d058a0ab47798e4d0226447a2bec2611bbd15161698fd083e301f404e80c7058a0b4c156819b2a7607c42a2857d0b7e3d7c7f3825d1d96175ea3e8287190116fe2be8301055a0b4c16280c7013a01f4a9d81f10a8a02a484f83fd1dde40ec4108893104a1e8440d87ef022618f44459023016e4a8c0c280a11eba34dc3a981fb02da1bf49f3930f0e7115f615682d3058a031c04e807d2a7607c41fe857d1a62358c68e8d610dfe40ec31e877a8afb0ab416982c5018e027403e953b03e2151484f83fd009615f203bd373104a1e2440d90070772161411f8047275a4c8c7b592970f7201da025c0c726e62084449881b0fde20941dc80a900560d7c0cd809d058a0ab42a48c7f1e9a3b6463e8113033a408c31e92a303f6058419081812c2e417c0d885530f661ebc65388010efe3a8c0258bea8a93031c9b98821112620943d0881b0fde027416282ad016e3bc412e8e8f28fa3f8c64080f50a9239422bed53b03e20ab416982c5018e027403e854503363d3c7e9825d1d8251f47f18c8101ea39fc2a4c26d27a115161fe842f0a8a24449b9881b0fde152476c8f4f20460c8486c894c8a93208444988250f42206c3f781a31bbe02dc6cf45459f0e3d2a0f8c2d31efe0b1476f80c703e23ccc0d3809d05a60b1416885a90a8a3e3c7c9807b1ce2107c9718f690b063f8c2b2454583e23ccc2d485451cde09747f18eb28a8b3ccc37f80c7042e18f41fe82ad0afa15142a485e30b7b0d04811457d83e23ccc063863d0b520be40638f33034e0274169909f0afa107c7bc457d818e044c15685bd0afa0d8c4f792e31cd516f62d98ead1fc639aa2d4c09d1efa031c04e82d3213e0ab437f85a91b920974759809920be154c12b832111a916a631e8113034e161417c8f79083e3db41b185b30afb0d043e141f183e2031a29fcedb03463682287c57f253911ee73993c71901001e10b874d18ea18f400380230cda352469f8d47112609742d98d130a9e16147f18d04804f06940d380271b6637046df89b91b39009e0138023005633721ffc151164d0f3e10481c485870b0c45a941e878f15ac2b78f3a865f061c1e342f99b8a07c60d18f32816f15bc089863d262101f603e81f12b4a0c741ab80b7008a002c0c88613251a12d205bc07d0062087c2a990c7013a0b1416982d101060d5c3a395a307c20d644a68257031636041d495d50a1e575428880b726e907c603e83e1030e00c410f8553218e07c44ea83c701050a864a29337121907c61ac831d013a25f40f88083251226b20f8c187218e0f1a0c3c03100aa4b1c08fc04500fd01f603e8107010601f48638031013a420403f9145009e015408f8c2128f60f1a03ec187008a)) (q (ReplayFast.packedGroup 6 0x364a03bc2d30afa010a005c2d300fa209c04e828b004e0f2c37b94652b8e002a034c06905a600fc7bf4069818e001c0238113013a0b4c156836f00d23f840b683b7213e43e2034c00705a6459c16980c7004e011c0038043055a15b4089911f21f2066c0d1816d1bce024412e8ec680870b4c0218f4e809708fc50b4043818e011c01f82ad000e010c04e83c700963ccc31e80230226103c45b8297030a11cc40d88210df21fbc449888b20464a8c0348c7f00ed01a61af83b900d25614af689cc809702747a64043813a012c6df92eb013a012c6df8c891916011c31e80c7000e008c0898217004e01f41568f3b078e0d7c7ae900504b222c441f819d297a1d4c40d819b02ce058435587ef0122408c3228ea90302043c02184e9216e16e42bf90928097009c625804b033615ac023863d000e009c03e80c7055a033c1d480dd1b663ce401b808722c6009c05d85b51b6600dc06380070046011c08982171e62024c72f859527ee03340848f02819f011c063800700fa0ab406780dd98fe53b403b40cf855a031c03e8027008e001c025819b019e15ac31e8db31e7202ec01b91630b6a031c0038023008e044c10b8f3101264b8c72f40cf9832021a05dcdb301223a82043c56b0c7a008c089821718fe01dc6d98f39010e02442da8ea080ef15ac31e80230b9a237ca5e86f90dea206c412881d0f4201da043cdb31e5e00dc1b080490b061f043be8087019d012e0258249017600fc799409386c6024c86940bb808e031c003809d107e0ee45a7404b808e18f4063800700460ab418080bb22520d4c63f804a8177031c0038023008e044c156813d0f321fbc8118321007e36cc16f8ea08143123ca8f404b8ad618f40118113042e0d7c8b6874d102e20fc89484730df21bd43cc879d0f3e0ee42ea87ef0a9e22a481186912546220c35e8587115a1ff44049244800f001c03e8d30800f012c03e800704ba3452003c07d05a6358c0258047055a18f42b586ff000e228c33640078096009c0038381008e01f406387ef20460c8416f80a10dfe0d043a6404b813a01f46b04007808e009c03e809d018e0b4c1d480071ae234e40258d190646408c3fb882311be312c6a4404b813a01f40038d390752009c06382c505a60b440258c4b0175012e0cd81a3012233a2003c02718960b4c03e80071a7615ac0238bf70752031c15683011a5a237c40d8825104220743d088930095001e1d48047004e01f406382ad0a9218f437f80b7000e312c050c26119b9001e15680c707521524023863d0dfe02dc013807d000e066c62580a0816f00ac2e640a18122038a003c5490752011c063883f25d61bfc2b58047004e01f404e80c7058a0ab412e8d130326001a048c0371a41011e16282d31de6009c03e809d018e0ab40238ef10142024476c856b1dda102c0884047858a009c02380a0807f00fc013901a8143312c76f4047818e0b14169807d01220274156804701423bc2048c0911ddd0286779863b0056173437f8ed8808f011c162802700fa02747788eef01222d843ff84011dd2367c10a8ee681230ee468e4047858a0b4c77980c7013a42840158027055a0ea446f881b104a208442187a11126011c08a95052bd2413481b4047858a02740238ef0811b118400d95c2808f031c16282d31de60ea41b7807d07a20f2c01382d11db2237c410889300560ab437f911701421aa431b804708023ba4ace8ee6808f0ab437f80a10c6e15344e9825d0c3e3ba423a93410fc63a4c091818f0fcd009e03e809d018e0b1416982ad06020ff40f883a9008e02441b790a108ba20844498027011a02dc37f903f014218dc0888eed01ba3ba2088c6ff222e00ac22e88211126028431c825d104a1e840888869102a069c42b84f127f20ca41a740dd87a20f2c23a826725a610ba05bc2c506020ab4063807d03e20ea40238091013a0b4c85080271db202361fe845d1042224c41287a110361fbc40e80b718fe012e31e80a10dea4a8c3a987ef11161a340ce814f107e07ec8118181016e0d7c03b8d37259a012c0bd83270f46143c4dd4077907e06740fd87ef20460604445863d0226085c015835f119e012c19385b510f6010c161857f27f5010e021808d0ee5012e3468353029e044c10b802b06be2034408880b100222bc0f1889117d6507c06e857f0c4216c41378608804f0ab416982c5018e027403e809106de011c0f883a900ee3b6c41f835f00560ff4850845d1036322c6448d3902261fbc81182d1202607ec0b08821112618f405092a30ea6043c013804b1eb9043e0c0929b118e3fd446295ed0086078a03bc3fd03e20ea404e82d301224284063845d1042224c41287a11036210c3f7804700560dbc03e82c5055a02dc0888efd1a3e319c08781a7034214fc77d8077083e394c1e883cb19f211a423a8a2b1ded043e1fe83a908ba208444988250f42206c3f780b70eea00ac1b9916d206e043c77c8ef7026e3bec1498295297a1aa421293ef095d10962348475255a3b9214ac6370cbe4af43f184a714610a4e12c8637257a119427c8a32826f0ea41b9810f0e020cc409b84ee8123011c03e809d018e0b1416982ad01220a4c863909f1e7635247718701034e008c63a4293a18e011c04886fd0ad6031c03e82ad1e66069c1498c7500463502149c2c51dbd04de25b863708c9) (ReplayFast.packedGroup 6 0xa44566427186363492137c06f040221c443987a70f2605ec0ed82668163022457680c701c6246c4c382010162122c2538ae904de14a443887a7078e463a137c48b04e227c41378ae109ae138c575910315e509be245827113e2082426a80c70ed6038c1af8aeb09b22bcc14685ef04dd0d7e13889f1130e2ba40a880e31236440c57983c728ad09c626a898715d20544063876b01c6246c27284e709b62b845798aeb0dc60fbc4fe80af0dde2b541a0818122b62b3433c87208163038c48d89870402022457680b115c209c41b0852d10e61e4c1af836486c30d7c4f8808915da261c06384e715e658640f18acc86bf022457680b115c209c4063876b130e038c48d864114a201b49278ae90d320cd2138c0c70eba1d5c5778af30bde0d7a058c08915da031c3b5898701c6246c05889f12abe0824566827115e6482418d949114a22b3c575806d029e135c059900101f61cac3c8880105ca0a3c148925515a909c60448aed01c6246c4c3875709c6443452840b181122bb44c380c701c6246c27280b104e22b34b0c8af30eae400c528427181c6246c0448aed130e09c41e38b9a84e3261c272878f035b1ec40d94089811206b4063898701c6246c10080db15b601bc1c5910f15d106b620a80c681130844063876b130e038c48d8ae7082a2b6c0448ae126be433c579902922fa4a3457584a513e213540c18ae92242308c3d24089930e038c48d80c7082a2b6c0378089094a2ba489087a90f260d82044c0e31236031c20a8adb130e01bc108853d15de06b457985db01122ba489087a91136549c52841ada0aa13541088987018e038c48d827122aa14e456689f115d604cc5cd81830f1e1ec40d64089a0aa1354071891b130e01bc06387550bb60dcc4f88b9b0f2a227c8b9808886e7176c82a84d5018e13dc57586d906e602263aa88c50e0a1974044437381c6246c4c3806f0f2a0d8605980fa86bf1a5488240c781c6246c0638201130d031e4c3837315e2038c48d835f15d20edc5768a5100da4fd43d487ab0f2622cc0638af322aa44044f840c781c6246c528806d15e2125c1b0876f0ea6031c5668425007e31cc75c80fa884b038c48d806d06e6106e0038d24876f0d7c574815115e20dcc071891b078e49a21afc0e312360d7c43887a7076e0f1e0368a5086bf2bc41af836128a24fe457643b786be0d84a288aed06e62bc4071891b0eb6127489289ce86e7261c578831514a10d964f88363a20229421b0c0e305190d7e56d8af101c6246c528808300e216946af434f938a577451643318b961b4a194c20725264f54a34813882cf059c50a432787621b8c09240e381c640c419380e3276643346e8432781c60a1c56681d103c627c2191c14706430d1c70e42df867a490a071c0e303e20b7a179c5dd229d07c618e86c081c7074414380e3093e125c24e8adb15d22bb43b882d281c70a1c528831505162bbc2d0820d05e62bb4101910703e22b9c56d80e706420c8c2fe8f2729c22ba457089f501c50c8e073828b15de1d64224880707123124574432185160a1c57785dd15e6001ca8842f38ee2001c21d42df850e2bc2169c4a32511055e34c861b20ae0e4c2258157098e5792168c1ed0e8d0b1614094f683d707ac4e28495177d0b0e285841f21710a5e609926d27722f3214ac28f0cba0a4e096813885070cf470e426f86ba1b1c3924267840246e210bca5705e62af210ac1fb262d07c624c859f1cc1078e0a381a1868e064e0998e1c831f051c70e41858cea19f42b04167936e04cc5814161a2761c1a09ec3a92c2904e600382d8826f49843f282828247106cacf41118af605a2087d417143901a60348ecd04b637c2084c00723190406398870681c7011485180e7072604042e383ca81bb0114a0e40cfab9e0f9c9a540c78626353a05dc3551109024e1dc8fce8123001c866408f82d6069409c408d8d1a1aea03ec113026901ee688932e80ef11d49734047800e4342021c0431d6a3cec00390cd04b6372a021c007219a3cec7c9803f1a923f8c807821d0436481c738807b0aa60044509823f04ae1d3c4ec403f800e40c2013c365022a4bea011c93500e201cc478400b8ade4c4a003c047001618f402180c7000e008c01382ad00ee023c2b586ff007e01f4046825d18ea066c0488eae80fb01f406380470086002c04786ff0ad6024c46a407d807e010c005808f0dfe01dc023863d004e01f406382ad016e1d3412e819b0122513204ec1e703e632b2049c03f00ee010c023832106460b7c759408f80ee4bac0058007008e027406385e7011e408c3fb882311623f3a047c077008e002c31e8043000e027406382ad06420c8c16f8ec9077202341a2883e80ef027403b82ad018e011c0038043001600fc169909f1efa023c0d18113223e11cc1dc89c2811f18f401181131bda372c1dc8331223e0ddc04681a110361bec463808e811b0ee405b408788ea023203bc04300160274169803f213e011c0638007055a1bfc31e802318ea19b445187ef0b79002e169809d00163f4a034c25d04c23662005c04305a615f401f800b0086031c0238113004e01f404e82d3055a32fc84f8e4d019a066c12e911f1d6d002e0138c4b05a63dfc04e82d3213e031c023811300fa0ab4005819b1c9a447a005c077001601a401b802702124c54781847d062e))) (q (q (ReplayFast.packedGroup 6 0x52821b0d2bb225e073205dc6790cee0872000c00101750d7e000888283a700040e9431980024a72181c0010efd0a8e000888084a719d433e90fc84272ffc17d41d580b608da0e0c395096906be08186ac82ab122c36789ac824f30a46b3408b896642a200ecb7122c22dda000c0010af2417c00e40878ae21c542f489da803b021c00e8c34810f306c04380290a2e14540d78cc3081e022c65c83832609022e04381af198615b400081551962193460d851b0a2e32f40458c9d024e32d41da835f19521efc96984bd08b60e4c5b74127835e330c65e808b193a00040aa8cb11836021c207856d0c9a0dbc28c851500ee11d409392d30caa32a4217956917320ea429885331b9d022e60d808700520eb404541af997a0554658808706de306c28b85150ad206bc18c8cb9034a53cc61241af810e15a4000857118361c6c95c81af195255a41d483b5075a0ee465a8c9d18021b1402a84750caa0e920d7c41d0b824d7400d87be82ab306c043800108a6211c424883710ce208445b8cc3035e05540e084031952170460f41c18b4e32f20aac08708a6211c433836f1836145c28a831902a906be28b851507fa5644654841d02ab43dc65c4087810e0ea4a9d8c9281d751b436992fc81931c6c369867e810f007460d8c93186a021c0648c1b1972069407580010aee0e1a075c0010aee146c28b85190a2a03ac1be8155144628dc51a83e709a2488a0aac51b0a3228843de8a2881d7146c28b8515140e28348678a0a8193312ca9d8c350a36145406480eb1446068c63f40eb882e00042bb80eb0726110cae8864d21f903ae28c8515177d032628b851909e603243de8bbc8193146c28b8bae810f073462580010aee146c28b85190a2a2df420b84fb0a020df45dc8bdb2b5e03ac32b8436803b42cc000c1d5035e306c00091a5192500060ea81af1836021c6618cc70a2e00dc00e80c9196211441518001186a563465440c9980200942b580c903820de440d901f02aa084c65441c1806e100418140c98336070c61a8c7f0dfe1d346308659025213f495e8829172e1004654401d835e306c01b81d5198e021c6618253186a0a8c65880c9033607040dd844d18fe1bfc3a68c610252007404c825d18a9032601b80c92076206c80f8155060739e465440c987fa1004654810701910a8e2288843114640fc63f4253835e08ec60d41d5998e021c661856b035e306c65c81d51926102c275886910420de481d8025186a300411dc1070d5907560d78c1b1972021c6618cc70af600e480e8fdb07fa219465441af810e330c1308c7e832b1ef45c6408b85460752043ccc722560d8c0458c930ade0ea460d95691952021c20e823b1971021e0148cbd010e094c65a4087875200a4acb8cb10ade55a46548cbd00520c0c1b28c9d0de6021c1b08cb881170d8c1d4912b01160efc60d8cbd193a0e34415883718960ff420c95911951022e1b1912b198e145c28a8c1b01160ff420c842306fa32a465c9591107221244348451071613b465895991869022e65a912b183615cc1b18cc7032a32a404581af0d5e32f20d7c3a90a36145c28c85150942216c42e901f114a56c41f28c550a8215345a4933e832b32d48958c1b0ae60d8c66385170a3214542e081af105a0a2c3b08cbd1eae1abc1bf83b7032a0fcc1c98bdc876f2e94059895686ff15cc1bf43738a46362c8778477097e0ec21b1c37319260d8c663856f06be44ac60d436386c632a2129c5190a2a094a1c5c5170a2a101c87b438390420694add437386c644ac2b98c1b19520dcc9578cb886e7145c28a84072b2220e4434900d21ee30d21b1d12b198e306c1b1919119250d8e65e83650de60d8465c87130e32107401485c1060632741b18821116230042ba93c100aa3b521b2c5c1047632e420e8f6286c7146428a884910be11446588087196a1abc1da84a0847708ec1b0c5170a2a555420694f486bf100cac8883526e10ca62b7947720de20742a388888633306c65c840d19250c0e1d69477054741241c64253876a2fa4a3b423b8e0231fa0eac56d2635055620083dc821b3074ad090d4820b041418a899c820b094c4de40b9817204341438105008a041c1038031010201442358581129904369b480b98172043415181551a1a09846814155a7423742086c10d0172081c14391871b8504f66ac83ce821b02e41438207021a0394a0e8301049e431c0aa9415286e0bf439e86a321be4fc409e83cb131505568639403162a0f2caaf95d7096902fe163810c817302e48958d031a1a0a1c640825d047502e697580c3040e07549e180b900be0a2c69e912b18721bdc66f40b9817202fc06181031b5a47bc95885510b2a2ff419483831a7a055418141d582060c6405c80bf040e36b48f792b10aa216541e083cb2072075218cc05f25d60f2a187c46b05510b966558e54818f15747e740b1ab1e1e0a044c089130e031c0588a5127960c245668319159d02c60588af284e30a3c99840b1811209c405889f084e3261c063955f159a0c3c52840b181125524576898701c6246c8e488730f260d8a044c08915da038c48d898701622b6c037849b0106356c05880e3018e2b6c0448aed1236261c03781dd15e6126c137954f15de020cab5872b04024ca41388acf029e47b43d187a90ffa1e4c172903315ce183c25c8ad52aa2) (ReplayFast.packedGroup 6 0x1ccc88e40f3a18e03cc02c4451a31a4f9221cc7651b021b8438f4423a19a463458a920515491016084806a873307341cc43ef8036026458243b58062093a00ac67700290eb600880170292577a13ad083101209d21d3c0452145002e85f800a87333c6450a43758746129c1d34047808e0f42010c78310360084059837484df126c1379412859f1d7c8c482cf080a560a110d205044243348c68aa48707001c81890cd0b750ca6a01942308910b669bd8c30809f013c06f42798d9e31120aac03b000e4aa20a5c6b10651047e74b88b081bf047c040405b8062014e878805312e1016681081e9217e1d94005828d0c3601641ca85710e1e305402d89e719962eac930405b8b86170474e949a80b30a3485f800b0eca01642e185c1278a281202cc28d0eca01642b888ba80b31d942ba8c6a801715d402c800b00b642a2005c00b204201640f4828d19ae17a43b2815501be3a6c33a918c81bf1d9481081e9051a335c2f481550e1e005466593690769016e005902100b207a41468cd70bd209643b289a300b60a141d886e5218e269a02dc3830969002e02c936902120a34005805b0eca194c1278c990502154c13c90bf20420794666814b218e0f2c8c693a129fe0b62005c00b0519016e664828d050209e43b285f101be158483c846d1aa2005c00c839906ae1c8487f83ad00b50e663b2828d0502037c12c872081bf148406f405980b25442005c7650b1e164c1cc84390dca08bc005918c875b13e4282819887331c3c1f7438b839a33ec50a43739b8a376ca2083ad216a373212cc5ef2a221c6c12c837f215109662f785f10bd2544438c871b02ab31ac1ca40b78eba4f74295400ba7421c9c09c80130a05000e22a87190e36000c2f485f118d6002c1ca800b0e361c6400185e90be231ac21184ff08aa1c4c0228a1b079612bc1cc83931996187413680e280171c6c38c80030bd217c463584ff1065000e228800b016e000c37386631b51000e05b871b00063c74ad68154816f1c6c00186cf08aa0e2c61d400b8e36000c3678f1d08aa002c61d804507a24aec9c18dd0801745544d64003a412312c38d845b164a36c46d7856708be115422886f31b4a002c6d580b70c76384c12c8c3b0d5212a433281bf0a12228c00184b70fc109662b38045028e3364156825880172c9422d8da508be115422887190e36002ca888c3a8017368c6d8953d2b060dcc2318e131b36385c015800a816f36c46d18da51b560b0431d80b688b7482422d445f8e321c6c85f8cc488b7544457b44558e2611542f285eb0e5e352c8fc86e888ab429478e85e50bd61c4c3978d4b23f2523a228d0bf0752114495795251e39114622895c488a7405413c8a5888a30ea438d9299255e3c4c85a94fa88970af415d8e3a88872c1c5858991161a298c493875d09222e9a21bc4a52515008e49a8023181625da0c7d449031d109eabd9580884b42e499592c8883338d478f8fb91aba3f241f68fcc8247429c55840398072048a206cf4d0dfa3d22042c709010a2c12203c9970bb62662200cd7f1c4e103c71c407f8062410403f43ef8e2a0ec21f2c209246d0f761819360873715a41cd43c78c7a0ae4a5e43c18b2a017c61741618a5e1d5c0b043b79f961bfc7e643b5895e093a13ac181049609d21d2c1fb062650fa121c227250a200c3e98242871b0c54346904b029e089c8e8438b808a093a080c755071622bc08086b911861cd49ed438b8eaa226446095e6870f31347f741cf88c650540e743838c2a1864a9e8cbb0ae218421bfd0bf03820de63b58cc486d710e49fb4145aa960a32027c04f00a205121b2c98d0bbe265a1b1d0ab10f90d8605381d085ff3ffc29742e784de14a2167c7430d320e92164c3b10dd65062152c4750999075e33b86711d3635e20b2c2050eb601b424e831516a649a48f0873703b6075c0b241b78592481a0a5c2f50b2608dc00c850282073ffcaa740bd8e360d8c387871502060ec4397857128c6030c213814b036e02f40799208836f193c74d828c82971c3c38a810307621cbc2b894630842462c38d864d254230b4104922a817b1c3c38a810307621cbc2b89463018a02f421384210e3602ec8aa86f3033606dc33a82531d36052a0dbc70f0e2a040c1d8872f0ae2518c06280bd018602ec146820906ba0a0417f414b8762194c30e8741101e5304259836a82071c6c1b1814b0c921c6c05d82a5037a06dc01a82cf02062ff406182e71e0a4b6c35342cf854a4e141b292a125960d842b8871b01764554379819b059e17a434f8d4b1fe612bc1b542cf854a4e141b292a125960d840a585710e3602ec8aa86f303364cf40da91e3059e11fc1b5cfb71f823ea47bb91191dd50a961b292cb0e921c54152820729b601641ae42a582960a942b8871b185a1c54613820906ba178414642ab95962bfc49093b716010a9638d8c2d06ca052c32487490ae21c542f4869f01be030c0628d4b054a082491b82ab194e2fe414642a584120a921b2c6490e921c6c8c58ffb06d617042c886a123d207342108c2a86c302ec1b085710bd2352c8aa948e86c31c6c1b08363a16607321b0c48b0e3602ec8aa8361135a0f841e8414b8c921d242b885e513d2352c2f285ef051615c438787150e3602ec1b095f72b82052c24983628297462ca48814b03d24d221b1c9df2a6a)) (q (ReplayFast.packedGroup 6 0x442086c25d197e345205bc195007e065405b8a9d02ce08240cd89b7021a250c03682ad07524334863821d201e303ca45874f0aaa3a2c5a1830f0676082c70e4195816e2a749e589b7021a250c03682ad20623492086ca9d016e4f2c145800902ce0434791920917e5043608680b7153a059c1068009008a0a1c156842306920cec5cb8b431b024f3c0db860a82cf0ab450a81670645043654e80b7279626dc3b8810d12860a2ca3780e305a62e4c5ca93410c0a2e34afe87592ab63c9c0a888b317e61eac8aa83a51429043654e80b7279626dc0368201032a10548529451172a122c5c681790d16463c50a87ab22aa22cca008b96816f2c0c4db8a9d016e1d94086828b0512250c04482431722095c590831705324fc43068bc31686285457b8b9506820c546d1425780da0e3412b837c84874554aeb8a1504ae2c82086c765136e2a745c980f923ee575c5ca9341021a2c843ac894301c60b4c11395fd119503e65c989b71722080c07c894301c6587430290d526822d4a07ccb91172626dc54e80f502ca2e54aaf8371236502de58189b7153a2e5c07c8b9317e6090c5c880b7128605948ce837d972a557c50a40b783e22e4c0718605136e2e441018a9d172a43549a08315117e3c9c88380b716422e345c28c6902ba0f7a121cb9317e626dc3b88195128651bc14380e305a62e549a0848f0c0a2e34afe8f26832b1054086c0f5172626dc54e8b951ff247cc0ca40f9960626dc54e828b0512250c044806d01f242fca288301062e2e341218b2081f30a2c4a180d9136e01b43b78b9716062e4407c8b9521aa0e34590829927e22d0c1b48a1481f3557c18e8a1518d2043407c8fff17d909e65c88b95136e43540b2820316a609e44a14329935608c6118807300e223ca118c90f00de25ea02bc23100ae0ca2034c37d00d237021ecce9504b63682110c03f04410eceaca947a86270c4c78e439186de04421bec0690c550de605d864a86e708241f281af21b50dc618e867900b20de4b0c436983fa40ac83f849484ef139c2264257861209da0bcc06d068e05e409991228453115435484b507063c7418a8a9882230ea408780831a79043e1148d3d07520e0c0888f9d020e043c62182870ed6216482086cb18e2097c1b94111875234f41c1810b02221da41ae411187520e0c0884229a6d234f2088d0bf021f0ea425a8b8081031dacac140559fa6020402a8045051a0ea4088803f0d9e4294018805b030e037c0208051021e3f7c7438f951f4e162ca478fa71fbe11a424383910e7a1dd4639881b0f9e4a446f7410f84da043a107c2571609043e36790a50452083c55a86b51d063e2c7d1934f021e1f2c2ef882306e108a672e8f1704521ab4152cdb104c23c1a114cf111c76300c40d877520a611a48ab420f847a3a0c35a820f02de2722107ce3b0d5a39a41308d8e810301541e2909f078601141d4803f00620a34136805b01be01040408c272c163f4473a8f251cfe3dfc6ef823d045200a49ca408180aa011487595a300b60f0c146926104da00c416883c5213e0ea401f83fd041e43b40408e3a841f00c414680ed02d2154c01f820929d2156c2358ca681033f447928e7f1f3e3dfc11e934f0f02117202acfd30062020402a8111007e020c409951124961bdc45c84e12b8d00261d9828b00121d0c39d865a801315d40228109049e0da414583b326a654cc1ec85f30b82431c1e5820f274244ac21680091bd2142a107c0450796083c1529428841f0f64022842909e6461c6c384d280130114acd820f00110da608486c086cf0df41b4836687b7129c36743d9851617dc1d9c1092a210dde02294d284f3181407140ab891619743598278801b07ec248902b10e21e9c8c7886f107621b443088af10a6234409781310eae139434593590cbe198494194272ab601241d9858307b2115c4268849001a20842a780ab06ee0f6c20943d9a30a21ac1ec838e89830c0463942df840614ac83f82de897f13a43db44bda01e3a2a1efc045190e1a241c983df287112e61fe85f71179112e9b483ca8563112c15844b7896e1ac46b6816b1c8d12de71d816b1ae112868638e9084e743448188b1500d5048e25081230eca08249d384d50942048c90482730942135489581cc84e7303c392412384e6048a252c31315690726104818d23d606bc0e444a18942278c2748ab68943128455884a509be562c55744a5894209cc4f244a187fa451a24cc3e70d11125627380af0e71123e18a830d154e2a8c5268a71119a0a6453f440d922a123a0dec40d1e9d06be00381bd006a06bc2d5449383864a32247cce514da35aa050c48f24ee34d405042b9856a0ae470e447f96f22d0478e408f91521e7c0474473a19a001c9a2847288f73a7c2594477831a27aa239d0cd000e0a2c9bc828920be431c11a83ef00d500563af801488db0c349bb41658b420592168c1e705a111963ac8d008897112c6e944638b8a1fc21f7c10721010da634e8368876b00441f74397800e0ed2195c1ef0655006600c839688c3125c4d8405d80ba3422195c1e50655117e1c1808281931c6c9a98a430191116e05789450bba252222cc0b3016a241a22ac383217d113622c91c903b2308c4374427884e55fc52e43c981ce01141c9917b0c5e0f249b7941c85e7113406f41ff869a07fc27385dd05e6) (q (ReplayFast.packedGroup 6 0x4294245928d09aa00f45f9807101c60d545d9860707aa12ec8b5835f169a08fc0ac8d5680af2f3c4e38ab300ae2f546a980a101cf0b8c59540a1938e080c00680c10012011401e807101c602843b293f120e22f2426b951f10da20f48ed8bb3219a574a050c9c7040600f40388bd717e6138c9c490c510de2d3445382990e1a2c3202bc00d0ed6576c559800d2abe2c343b580e304da015c5eb8349044231ca02bcb2b001a557c586876b01820024071826d01764c943478c31169a41f492e400d801a0c0451780c1001200f4038951117ae2fcc274834d217e14447ad400d945e00f403880a1179e0034245820d0182002407180ef169a015c124812f01ce0e9c2e3935b0a120244199412f80ae0924071803d00e228bc006848b01422f3c0778b4d09ca271c0fd8bb30a5221b441e91db26b62f2202bc0e3007a01c4517800d091602845e780ef169a13944e381fb018204bc0d98b0d05322cac02b8bb322d2475a02bc20d04da039c1d380571566388c113935b0a12392a097c0e3007a01c45e780ef169a0834060800904da1ebc3da90830fba475c1348bb317ae039c1d386e504c6388c43140ef849614dca15818106821ca435b40a1801a122c4e38a2f0182128c5e0815101422c3406ec007217d0286060841517aa4a3426a803d00e2271c1d281ad0f490036827820d01c609b40068d53254e44243608ab31d4e2cac18e82271c9e051c6fd400d945e00f40388bcf09ca271c0fd80c10752038c07a88e51e3a00345e083c91766181c070852910e221b43d3883d087e47641c483d724722cac0a7912702f604c4727812f0eee0c741718bd4801b271c51781fb01c605440068bd5063a0c6c5598b0d1c9e2cac0bb923f1f1100364e38a2f007a01c45e784e503f6030400488e511ce1d6c00680a117ae19743b293068183030406e8b73007a271c1c18ab300e617dc5f981951a55030618089c715660c543608bd4807b030401e80dd8706544201ec0c127e603041bb8a2f007a5874061cb0d028e393c190403d807a2f2406091ad179e08341bb8a2f09b62acc1d486f3138e038c5ea8d5322de21b484180c3178203745d98807074e1a240be841f03e5037655980090182038ca6f91d7229645345a68249044a2cac87f8d81036e5052061d16f10e222bc42987a70eb6060c26d820306aa0544050918f0276509caad8dff074a019c0708818818308344e380e317ae03045e796132b9a22ac8528a2f179213540fd834d0db2060c06184a309522f045ea81510d161d4c55992f9062a2ecc07383a70b8e02a40d884610f65030e0608455179d030606183830d820e0c0608525138e2f5425a8f1d019f0c5455940c397ae033c58689c7040614940228009007a2f2426c80ef17aa354ca8f886d10c204fc06180dd230e04f209fcbc917ae1d5c2928a2f0a160d348f29185015210c2077c0cf03e22c32067c9c7055a0d24067803d179213645d08bd5031e030c4fa84bd0c81033e29289c701820e0c0678a2f0c822f5425a8312819f271ca0693cb1565030624589c716e650ec24d813f179d00f601e89c701c60834ae68bcf254e2acc06084fb09f228bc5eb902b10da20248e18b4d019e2ecc1038b0d27965032067c197105e0114ae783e701ce47d4489833901de45040af40c1841a2acc4e395cd179e080c01e92a7105e2f040a880e304da01144fe86ef169a064c5d980cf07ce039c851846701de03020c9c0e306aa271c07094df0fd6225451780c30172074a01ecab309322ecc01e84fb09f228bc5eb8193040f271c07194e5169a0a64aea8b2b051e053c184914d044e0b820c9cbd7145e271c5868147032500f601e8a2f04e22ecc00480e517ae038c136923129ca2d320f9d28d179e28bc4e38009161a051c7278e3f094e2f543ad904305be2f5c1318b4c81cb1b8c85d403d8012081c4fa80c3226a498c41781f301ca10d41b39293007a0dec1df848884e30e4c1f3922283cb02ec652417f84ea271c13680e312a24824aeb829920422acc5178bcf169a07940f3817f015e0d0414e827910120b4c5e48c3f20ba09c45ea42d38eca09b407189510dc6152c1698bb301b6425426a90bb1c821c82169c6e3179e186c8c18d7900e2354ca81427984da038c4a8878d220109d604492092bae0a648109511145e2f3c5a681e512a2092c06c8341015e09d48cd8f2b0f5e2ecc5e4942b230601c20bfc17f030250bc5a642578212093a121c4210199082e3608059185230c20c9c34b032503c647a88e9195d00563af828d002a170c32985c10d3203c40054015851a00541bf86ce802b1c3c00a419ba412042405d8c311852001c86680832c420e043928357075a1fec8368023021b3584698826119c103e605d8724816f554c05d954c80e32a7405b8b61021a0c0407c828b051242fc863894301122e4403880d91e521e343c9908310e626dc041956b00d61cb4a2540f9972602dc5b0819b17221d7454e85a3021a26dc9e590d704f2080cab58b0316a621bcaaf80f90e66229c50a870b172d066eaa4810d821a26da0cad21702cf4b1c088410d953a02dc5b0810d12860a2c1c18b930b463c82086ca9d016e2d8403980f5010604340b38d6104c234c20b3c1091a49043605b80f501062a745b0807301f61e5444f8ce1235e34c408695271ac22e4c20282892806) (ReplayFast.packedGroup 6 0x2dc480803d129e03044aa81ff0019030601e80c10dca030c1b88c32818702dc480814717f60c8449340c1816e240449980c1126602dc4808679063a0d041058083065234c2060c14717f60a0c49340b7816e243c05b800d2abe249c3b58641048a04240618955069217740608063070d030e497892701764c94b10868f01c624ca05bc2092abe00f40e8800d040202dc061875d01ce01b4320824506020424927812f01de13541b981c901f22c445978bc516a22f340a2833b24762edc4088795206503be036875d225a44e485e887103b602a43d391b102e6122c096911b039a04c458880ef06762d42098c0bb05b104be00681d1016e030c01e80e70c820c04036875d0412557c379812f225a44e485e887103b602a43d391b102e6122c09681c524e6522c0c680ef0bba00340e88201007a1dac92887330bfa4b0c2e882c11382110a097c6f30c82557c26a81c9161217741a480c081df01b43ae8201225a44e443891c703b6036c3d3808922f22c445db87f30c36556484740e7801a0744100955f0ed61904122810914c6039c55b85dd069245e45bd84d503922aba073ca6314e602ec99296210d1e2a04071c07106760a442ef8eda818700f4aaf8b0b03a21dac0068ab100da030c05d920902124c94b108b4b00e20cec2ef80c0818700f4aaf8b0b001a0744558806d17a617741a486410183042401f8d38816f00f405b8ab1016e003401e819b29760744aaf8201156e0ca45318a8f0bba0d2413780a109360afca6a873302c102de006803d033652ecaaf81d100da020c05b80c103a20034a5d8b712abe2bf49e5924f16da1a643b585dd018604241bc9353198a5842060c1d12abe066ca5d80b700da1dac2d180c1098209ba060cb0b2796452469440b796222f4c5bb93cb04dd00f60e8800d007a02dcaaf80c11622255455b93cb00da10545bb85a3048e1f543e887ab11324484a938bc5086e2fca060c0b70ed645f406040cf865203fa060c0c1016e00f42fb8bf300e2557c059841501060ca48668ce881872bf41a48d38818302dcaaf8927007a0034b0985f7069217740608415127103061d48231010634e205bd1f7018202dc20a8a08816f074405b8bfb00de03041d4800d2226278a060c00d03a200f405b80b917f608040998a63015e177484b841515f902e65198133162102de0a3803d1c3a02dc5198347162102de70e834920d500f685f810926be01c48aa800d15ee177ca42400d807a28bc00680c2813b022430d83b0801b033c05c8bc102a602745ea8ab306161a341a980b717ae1d4c156800d12a200f451781fd11ca271c03684970d260f8c06093f50b0616745a687a30ffa213c430923508e20a3c9c095d50dae2f2415185b7230902e64e380b901c6429205cc00d1566254403680cf016e2f5c04e8bd5007a28bc5e780b90cba11b2071cab3001a2544036809d17aa033c18580b717ae1d4c01e8a2f03fa122c2518d55205d033e05b8bd7013a2f54559803d145e00344a888e51656271c18b8299169a0d140c086db01822f0481e828f064a204443a9019217e2f3a060c18106a20c54036875303fa1a2c0a8849727ea0f8c4cf902d07ba1e8c2d2859b0b3a197c06b80db10120c641c785b9238102de04e89c7016e2cac0a78353001a2acc5ea831512a201b401e8a2f03fa0b8c5e7935f217e01c40848b9b239e1e443c68bc90f4e060c0bd93f5060650ec5e080db0f7a2eca05bc31702fd0276559800d12a200f451781fd23ee2f3c18e809d17ae19e410589c702fe0dc45b98b2b0e4a126c18484d505cd02768fb8bcf001a254401e8277145d015e33c820a807b038c4e3809d17aa1dac02b8bd7007a2dcc006895100de13040ee409d80ae2f5c01e8b73001a25444e3806f019e077202bc03d16e600344a8915503362f3c5ea875b24120c0413789c6807b271c071803d17661494006895104022acc03690330f1a1e4c404887327f22f543b5805709164a9c04e852d09aa1d2caaf8b0d02120c6c1b980b703922cac5a68bd7067e2f2204ec75703ca2f5a02bc00d12a2080403690330f2621cc9fc8bd52abe2c343c887a70fe632440a7805706362caa01ec03d01822f5c006895101ce2c34aaf8bd5013a552c5598bc102a244f2073c0c117ae1d5c006828d001a2544aa58ab3178201b49e5924e8183003490481090181038e5e7961300790306b1080bb17aa0a348aa8bcf001a2544aa5926115662f041c488dc8173271c5ea800d12a22f3c6a9836920322d3443882990f4e2cac43c830d042a0a3c14940a1840a55ac8988c9480af1d5c02b409d801a0a3202bd20917ad00f60388ab3007a4824084800d12a245545e782050eca02cc8388bc909ae271c036900301f61d6c3c98bd510e602ec61885290e4a122c9bd403d956600f4586800d12a201c40598bd717e60d2413587df0f2a00344a889c700da03ea01ecab300ae17dc01e4057aabe2f543b2915527e22f3c07389c6807b2acc006895100e202cc5eb8bf3007a36fc1a18b4d0e9e4754a6589c700da33a201ecbf32abe2f54104800d0d5a4f0c01b905f000e11fc60280cb0aaa31cc85f91b7013a026c39d84250a0d0036006803d01722aca01ec0c1008a015c01e9397012242fa01ec00d00ae45545eb877122ee2f2436c80c100120114559841517aa566c5e0868b0ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x122c09a8ce102da403c6bf413582620dbc197845e82671bfc6db4131a18e3712091c03f1b5103ee03585f681b301ac2f940bd81f602f406c85e90e1e1c6c38a806b021210ec14687d7096212d4665853b1d36079c326848881f703ec06c40bd81b203ec05e8123141204240888385049d048e08485e903721c6c05e95ab021254444d68fc11e8e06a40d38dd70bda38ca06cd0c702222d84059d0c7089501ae319806b0262183c22481e902120d72035d36900d6431c098811080d7431c08480b308e601ac068c0d91bb501ae084806b1fc6035412d80ea81670424127848b02620f2c035822505162a3406880b30bde2a640918a6b237e2a4c102852f051221b493e8a4a82472a6485f8289152634cc10282fe816704245458123016642fc14486be82634da4534810922e104be9b48256825b0424904412b8ada15a47e740938126358208ac147069e384a089c26107b1040e3588ab481ff167c2d18ab481f717bc079c00901e503e67a586ff1fa103dea9d805881df1c0c1db40eb811e3c02073d0c700b1038e67b8e370482384a06ccda90482338206ac0d51d31035e1ac8357065a09ec18b82ea81ab3af41208d14811f34c41208f4a80a739eca7e8d07047a357a019c03300a501e6004839480b3039c78480591b8a3dec03c8e270d5a041c6a0824121663d9c03ec6c1156901e602c8dc51ef6039c78480791a8221647b3807d156a08f402d8e6c80fb19041f7407980f23df40738f0902d601646e28f7b048200dc79992b7219a3dfc7b386ff156a314c4c1407980b244ac6e2405981c63df402c93a11c4d01660738f7b00b23d9c7bf80e31efa3c2479980d501b24da46a085751e12035c9cc8cdb0de609647bc808f0a85016605480e31efa4da46a090110aea039c7848f3301aa035c8598e2700b20be403c807d026a3b7c08a8fa1059a3dd400881cf26762fd203cca430f361e1403c8f6501d61c543a0825b1d5e25b464640eba7320362073c007219a039c6e240d788e6371406b80e782123df4071c2611e65035e2398dc501ae2164903806b1e66094406cc25b1d5d035e78480d70c6218cc39393691ef63d9c0078d4100d609040938ab481af3ccc7be84730c25035615e82bb1efe42cc71340d182220f2c48540c7818e058c11e8d891cfa102473b40cf948615c407540c393420ad477982c11c15030633580d08173005c00880de816f041433440ad9b52068c78040a7813656f2013c603004d02860959348813b3e946b040599a8205ac71340578c0a009e3ac862c802b074401e80b7018202840138059013a02242d7805716e201bc07d87910f4e00545a5829916522ac418491ec802b0744060803d004e027404480a100ae2dc403780b70b5e003407d8795113e1e3c3d88a2d063a03c48b284d5014e2f4c33c80150e49029e2ee8264813b00f405b8027145a0304006809d17a603643029232813b09b4050831d1a85016601e80b7004e16bc24580a1063a03040e880f10ed6003402c869b0d322ca40f58057011238545584057807a02dc01385af145a028406081d101e2003402b8bd317e217745e3809d0a2646045d8409d819a027202bc31d00ad027663485110bee37aa02cc6cd29762f4c2ee8513239a2ec45d1809c804f028418e876b004e1a6405380a1063a009c00680b7018202b43ae954f10e61e4c64880fb015e016451040ad80c60ca4253824e80b30034060954f10e61e4c3b581d1007a02dc050831d004e016404480fb015e278caa58a092ac620c202cc69901e20164053c48b0da1016606c954f10e61e4c3a580ce804f030401e81d1016e03c40068027011201643ae89e326c6318a013c0a1018200343ae82ad007a074405b80f10ed6016447088e313c628a49b1806d02a2553c9278c9110e221b4439830914421e9c42988090f2627ec30d817501fe03ec14c851d03b2035406b80ad14021b5401392fb08e2044c39a832504c2535202cc0a1063a03040e8800d233a02bc05390bd00da0ca455b805918a5029e05080c1016e00f40e8800d09aa029c33c83710e49029e8ce8d65211e040c88040a1818200f40e880b7001a028405c80a713ee28a49b181512a9e21c43d389e300da1fca053c03d016e074407880c1014202e40068147018604cc58384912a9e21cc3c99101014d030e006875d03a2030c180831b143e0ffc55691ab160d030e0e88e13018612440fb93cb160d030e3ae81d12a9e21c443788730f4e1ec43c980c3015e4a02061c1d903b605d403680f714c606ac469833d09aa136c540921d155d02e60a380b903a1028605b8147007a074405080b9945a068458540a18d32030401e81d1016e03c43b5800d0eba02844fb89e300da4f2c1378a09094e02e404481571442180c06d903322721e3426a883d0e961b24856843d02120e241e9848101861a1493583cd07de10ca061d5530e4502e63b580b9110e1d2c50440b98636278c2c489fa81430a3405c80c1001a1d7434c80b703a21dac061806d01420c04084826f01c64784245833481c704cc0578afd217a554c8e240a183a2030405b81470172030c036800d0eba028409980af235242f457e84d52aa6016485d40a183a201b4006875d1c2602849e5830915fa2be4aa981d70415030e0a383610642298a05cc0b7028e03040e8800d233a02e41908b108183) (ReplayFast.packedGroup 6 0x1404541a7800a0b420d0c0050381067e0028af6833b0014150419b800a1ab20cbc0050ab5065600290a8832700140da4191800a23d20c7c0051821061e00288f8830700143734181800a1c220bfc00511d105f60028c2680470014011417b800a4de20bbc00521d505ce00295bc82e30014628416f800a2fea0b6c00527ad059e002919682c7001497b4161800a43d2065c0050195033600280cc82bf00141464159800a23620abc00511ad055600288f282a7001446d4145800a249a09fc005123d04f600289208277001448e4135800a24a2099c005125504c600288ec825700144864123800a242208fc005122d043e00289568217001449b4107800a2462082c005127503e6002890081eb001448740ef800a2552075c005125d038e002895281a700144a540d1800a251a064c0051249031e002894e817f001449140b1800a23ea055c005120902760028906812700144814083800a2562040c00511fd01fe7f58c72808b0114041407d881a0e2a03ac3ef049d0186002890b13ba09dc5494041885619bc21a401f81a6076c979400581560012004c63f0c860a8a002c28b050e350c004800503a202c414585f7013a35bc18a86c11759002605893a121664bb49df85510aa60a1ca88843b0d821cf439d94732132189c4a690e100e90016004807f07fa074486380590162011407a812b003e05ac00280e327c21f140248dfb1c5e0a1ca0140058162074400f816b0012431c02c8045049e04ac245807f07fa03d4859803b25da4ecc9df80d1260200147e98fd1033e090473f93e1050e010411a4005855e431c02c812b07fa21dc410889303a202c4002807d00c23f3a03ec0b10d6201f2030c0f92a0a3eea002c059062a090418480051ddd007e022807f00c2014c7f18d15001201148578d6080130a2ca88953300124d4c2ba85f30b8223dca36807f218e0164058804501ea093c10f905f231a003c00f941d230e04f421683a31b2203244758f4b011e34c40f0839b1e7d01fea8880bf218e02c402c83a9021e01141dd807f041a0a1c8519403225643349e1809301021b042584081ac36020205fc3a9218e02c402c810f017e01fc267839f0746003c39392b70126020604085dd0c4d02fe022855120be02fc10690a2817f01fc02280b1218e0ea40e88551277e2f840b58d5f01fe043c2ac905f043e004414595330b1a0e84261876b1995024e0228092813b011404e40b1817e26a474c912b016102fe0228d2500fe03d479185d9218e02fc02c8e5704663c8205fc6c1050e0114863828b29f6093c245807f280608341e59511018e3c8c8959533017d031e2ee830504522e0a058d1e700950186058804500c2349406380091ac201fc2ee95110d82189a030c045041a018404890a2818f0e0c05880451a4a1b042424045808a041c9b48c43129a0a1c82040b18162031c18b80450216041c9b4816900b606444a6855303be157a063c0c7016103466f48c5d24e1031e20d8d310602031c6b0826104ba012c68a803701323f8c8d0873d0875031e4d48d1504b644ac02540b1a06243348c6810c80ff0a1c05880c702120c7403f40c78d8202c61458287156602ac05881072256320407580d504ba33b2058c28b156602ac0588287041a031caf793692a6607bc95f8052818f0a2c55980ab08761cfc14380d101ce0dbc4a687e5256a094406394db085e077c73d810504a902ae14380aa81a32c54818805281630a1c1458d4301570424003807f81221f6a03bce051b06097c723407581de06f202fc473051201ac145805f00fe253202fc05f051209cc02f806b1a8a0a2485f824f094212d202fc007051201ac3ed404fa41a07d2025c13106de012c1d481672881012e027804b00be319403b8ab500ea30a400f821f0e4e086c2a885531bba35146598ce3156501de0278da91bb6034411e805b1b1101d602f8ddf00ea013c6d48ddb029604c203ac04f1b520ab415f93b31afd017e02781311bb615a402590b3240e4adc4fc88591afe0ab4009801f19c20344a868dd525ce01dc2348dcd01624b42027c0071bb6012c098836f201e481c01f821d043635fc6ef8ce128821554009805f033a0b6c1538d9e8097012c807804e8097012c02790b318c9013e6bf804b0d5204c40278ce102d636a4003831f05b601d40558d9f05d2362408f8dda815704c46ef804b0d5233840b58da9000e0c7c16d802b06de222c3fb8823288251da03ac04f19c205ac6078da880bf04c446f811f103636243f782e91116367a027c12300962164a21402f805e013a025c05f10b2012a02fc04b007e376c0988ddf00960dbc6d4805b1b12017c5ce822b111a367c41188df1afe0474165920e80bf0ea40b3404b82623384012836f0156377c02f81091bba376ca20804b1afe05546ea863b026606fa025c13111be0f1c40e8d9f0ef2012c1748d8880bf01d46eb80ab19c236a40b58d7f02620dbca2080d1151e377c6d48ddb02620dbca2081351b12034401d83cb0b2a017c7fb8ab523321a6c25384a906ea084c67c83f107d6141c10b8dd8826b00ec11595b31b3d02ae6708c0f1b5205ac09a40758156377c09d8da900ea33840b693b51afd04ee0558ddf02de04d68598d7e815704d46d4817119c205bc6bf805b1b1236a409881871b9a36dc1d582bd05ba367c16580aa826b)) (q (ReplayFast.packedGroup 6 0x3bca7586df0212044401c80c5035e010446489be822306a40d08f4105aa474a084c12d23be53ac05a8765041241ec23181ca820b042408240c382f6526404240c19c723ef47e78d6107da3c8a051ce5b1e1e0ebc78a40a1800e3132045cb770bba003202fc131015e257a027c05f083e13e438d804f08de2532027c04f05ae0b3405186750cfa017c04587110e2e02ec1f48253030a332c3a092d309560e5c05040a38e2e1c44045805f009e19f420b80a30e8205a41e540a3830a171433e80bb02d20f2c72183d0809f1c5c02f84f9014602ec9068579009e088c220936a81474a7c02f8417083e022c38d83cb017615e4341864f096a08e44d6897c80bf1c5c05180c3019a028c05d80c1241a1c5c061871b03b20fdc625804f253e017c732811103a50766052894c81831c5c05180c3019a19d433e87170e221c6c4a6937d0e8243ca051c08b0146142438b800718e5028e05d920d20120fe4833808b0a1205241e7408ba17e13fc27a87110e2e4294299808b0cfa19d405183f502820c5c229405f80be030201ec05f0079003602f800c8373017c55941b380be06ca0d6c05f1759067602f84b880ab017c02a406b80be01aa0c9c05f06c9062602f819c8307017c87d416b80be2e7a0b3c05f147502ae02f80aa82bf017c58b40ff80be25a2041c05f010503de02f8a2481cf017c52040a380be4ccc04f80a303f20dac0dc815e8117017c38b84f509fe02ec85285330e22483480483f30f9a07e41b581ac8113036c8fe4073ac16100415f9520809f06a40274061835212d200ad0c7217e017c00280f700b2011400a8d4d01ce48240454015808a42fc02f815f000a133c30d8015241203340258183030e53ec0308053136e08b48c480890066583a00ac05f002a01ca045c6f71c723c8c6768d6102d625d2039c045217e017c002807301161bdc6768a8e8117017c9a390bf008a022c00280ff00c206245594073a17e022c02f80051e423f3c6af86f71ade2eb4011807300660c4420340e7819a012c0c1839101cd03de85f80f7032a05740c9876b009631cc0a38033030d03de02f90bf01ee1a6c3b590ca81ef03dc1b78005091a12cc7e18fc5268e422c846816729710626866803380be431c0ed80712c360c5c019903d000a05741e883cb094e361ca01827f01ce33b4207840b100a0b2c025841918420332019c317207a586c002815d0d4a00cc93c9051058a49bc45e85c903b1050e18b903d0536586c0ae86a50412050c16381f903120634687947f06d9076e18b88050f16065625a819483b31444997820903f209fc0af41d782ca348c5c341d38306012a0e7c59f0eb2127c0e788a1116a559ca5441cf8f2e1eb413381db248d072645e8398838310d40c0817b076506b680a815e8353017c00a41a1825a225a0a0c05f02bd042e32e82b8820b42fc00240438212010a07dc12d2c4103be09690ba819f04b438e40c3825a41c205ac12d0eca41c2059c2c30a210086012802081131654167408780064c1a02ec05d280501e60028c5680d702d40d64061938601641dc9064805b39345f082c129d900a615b80c31e960ee4698401d866219ca005c02b005238e40cd8ddc800b0014067812e800b54ec097800b26d2122c016800300d6173c00e8d3d07120034a5d8005145a03e49db8ca3011228848c0850b052e4bd2002c06b0016003400280ef03fe031a002d369003a34f4005806b2a6600b42e780af03fa012c002817b0746111c00694bb239a022200ec02d00160074035800d025e122c00185cf00c21074214804b00f2149c302860301f6111c5b5810b04ee281a03cca0d015e0412030c02d001600749b481091e3e3f246ae824100c100b6005806b021200b40c58d910ae2021c03c81a10329021eaaf918c805b01ac0af800b00d64d4c8c6802d2abe4b549b4806b02120684127402d816646340e080030016021c0359533021206a4a3682b3019e0504104915f039a00b4127414180d64d4c0a0814321de120c58240cf801601ac05984a7019e06820d4c571016604241ed81a8838354ec2ba800b000601ac2f985c120be10b2043c06b273215cc4d3400ba31a000c005870f010d002e084902103d2000c3b285f104b202cc6f18617001502f6a268e991d82052c75e40b380d602f4627857528da54cc2f985c10166057c2238fc6816702cc9b484ad04ad06a60358078817b002c05e84af025d02f600185f10bd204240d493ba801701ac084800a810f17c41fe8675010e02f20d2c13300de26520d1cda51b4e36bc66c8d850ad20eba083c109217d03ee56f8add020e46744f640f3a26e553a001d36901e603ec0848bc3218e03ec9d0806b199217040258059021207040019209030628545f081a525e9000e08480032812060c50a8be1034653b20e0c109080653247009409030506fe4c087671c2106c60d88a15015e0342079c06b0bee01ac07940cf80d6033a030c061153106a603586710e1e021c0d4414f87864982046d3f910e222bc400849d0eb60c340a7942d011a0a54970413b82662f7c09d41bda2aa03320dcce9b050906de07791f3178900160028242814f001405341b5800a109a01ec005007903c600280f0836700141554015800a00520d8c00508b106b6002845a8073001401c41ab800a4e92042c005010906a600289b48117) (ReplayFast.packedGroup 6 0xab409c8299089e13240cc84c50092058403e405180aa0002026c03b00260044007801b028209fc140800314720744026822f00a208742a9805705de30dc1fc8357099607e202bc00102820a0482d812700ab4e3425240518076004409c821905ea0b22026cc4d046e04e42ac85930a0641641fc401b8136006a021c03f0086093c1048641217e01349d993bf0aa2154c2578ed102860752026c043041242fc904910b03990126034909f0d6201dc7a58d971faa3e4c25b950c808708240a0828101220d6405082f1201e118c0e24035a2ba029a015c02b0086046401a8209035e190403f8493038612bc0a0811d26da45fc07680990bf611aa021d05f006e43342a88299008605ec2eb817302e208dc19b80950e8a01161428140808743349e18139053e024485f829920be15542a9803700560f94aaf8c730e760504914824d1842056c257402b8056062c04b817280570244127802b0412450a015c09100e9009e02c89cb00420974701802b017900860608fd2803f1d54274834d097e227c4629174803700dc0654019aa960502000c9910032000401e8b0f028a2bf400681cf062a298a00cc145000200f4587959b160e011400640098d1a0b6c3548147060e0c7c7d98e130b420d82000c00d003606a4587805b003204c49fc887311360004004811f024601ac0da40098002010c0d48b0f0036006409893f910e6226c436883d2106127410180510bbe02fc1aa860508ca52a405480c9233e475c8a580e129be09240268303147e04fa000c04303522c3c00d801902624fe4439889b10da20f4841887110a621d424e80510bbe02fc0ac815700b6174c2ec875d026a063c0a8868b284e0e24024801f023e0d543028057000252a400485990daa21fc1c780cf106e475c07091d90162520c960401f8246454493080c88033016c02181a9161e014400d8005040a0084589954f276e21c443988530f26009c0c9898500e6264c4c7861b161e1a2c0da8019003e017c07e4027803606a40108b132a9e21c4429805b161e01bc0b2802714c22994a13838924c206a4589805b00c656240d940278352006c0108b13276e0144aa788730f2600148fd84af00a9008602d81a9161e01442ef85d9003611a4030954f276e21b4439883d0f26226c04f806f02ca019452f80a914c242b48fd91cb004e50f412f92ad0eea00848688ea11fc6397a054c0a92a962972054c043035200140d98393003204dc9a881731299027e9db8b0f130a01cc4c7954b036901ce102910712dd01860d48ea480b706a475281a9161e006c02d813104064fe409d88731136018404f923907120ef4039813c813f016c02181a9161e006c09893f910e21e9c101813502a24fd40ba940902dd01860d48b0f003604c49fc88731136018425780738282048c035d54b22a2032202dc1a9161e014400d836304c200fc6984055815209844be803f21a23f8c6988f351e9632ac731405180a2010e0218b1080a3014426a845080a301440d48b0e80a3006c0a2912d10e6226c3148a62808706a40028043161e168453140438bba3f3a00dca67003606a49c68994803700fc02883a90036057c099800514ce43348689207201e086c00881a9161e16847a580430bba01546cb4043a13e010c6f68d6d1c8e02bc036885680ab10e458c40518036014457f815f14ce168c0028f4b08be35b413090cd19cd01460d28afe8037006c6928133132a01b4533401b80a2006c41940518c820452025c01b1a490066067850501f61b7c00c91d3085501168f98a62807f006c022403387fa03346dc4031a6be45540de819f009500be9de813880372164017803f0016006c097847f07de29140df402f807e00c410f855300b602e40bb80df028203b40cb805104124a9200dc00b007e1b3c018812f00c605040b490a50aa6006c63982090e7e0bcc02d8c9680372f44071800d146206ac13b90bd17b213540728bca801706a40059369007e006c1fe83c3078a00bc42c81690aaa00cc2178435013e05dc3dd84af270e11a462d8f1a8067016c0b485530062069c1e2801b005e00fc0a0817707de03b41048117032d00be9b4823b005e10d2005c03326d2006c1e281692062154c005947b038210d404d8209033614d41fd400b855a4da442c8055078a016401f801b0916018c1d4806b013e01cc7e7800b029501ce26a81b900c61774558807301e9027e01f90be80e706e43ae90bd015202bc64889e103422aaa035c1b91e46177407a8aa9156e036c07984ff156101061f290d8807309b40a04033829e050200dc03f26d20f841e183c50752006c01981c921661c92019d2090de64da40258059005e00e4019906d081e10040278fd3196e01cc88b403380c600cc3b29209217e021a019c48b009e02ec85f902103d212bc05b8de1088a00cc0354039aa42384c0568a1480374da41f083c50786122c0a09261003606740d4928d0096018c035803900c64a3403589b702ee02e410481c7031a01047908f231e3e06240d681d702d501ae0c18aa10256324454d4041936e0c546398ba501a22e2c3a88c9080370f8485f801a807306c44db8a15062a01ac791401b805e144499783ce803304b41048765016a00e407d915928ca049423194190032004400d809b013e3b4c7a2814907264fc42d64039816a4824104812d009e))) (q (q (ReplayFast.packedGroup 5 0x4a41fe8033004d006e0cd8037014e006c20f802b043e45742a98a5a8057006c20f80a70336000c02086968053004425180230a02000c0b1816d02fa526458240238006030a010c0910029004600886a9002642fc0ca4013820a001c0488c0f201e086c000894d1d9e004c13e82ed01ad007613e905f013200ac3f380030aa608641074011805a008401f8011000e431c607900f0002086c10e878b1c9200a2008d53b000600b43b5835d03ce50dc3208011033600ac0c0801d2a7a140c007401da786004602485790076008401f802d006a0414637803d0282087c903827d00220074369839d00f2130c011810c8093008401f802d006a1dac01e8cc480873f4c1308cea8077008401f802d020a31bc3b5835d03d205043b580030d2e0a14a4d851f0c32439201ac1050c6a52ac1308f9a801f0ac4007402d806a117c01a8021218e403c0038c0f005a000201acab5000600ce01f8052804b00ac3a7402183520414001803f004a022c5bb8021000e2ad400083491fdd009601f810500062ad40298091000e303c4a6821b002210e2010c03f01162a3c002c10519d9000e0028107000a08443b893a71fc6000c85f8c0f05d2001c0348001002f042c00b81131db6097c7464017821636741608d76802b00fc12740059fc600144a68003800600fc7f190c70336024486693c3028244ac12782ad05020054104821106b603340bd812707fa11ec234824f1b0e008478d8059002e097406a8d15004a02f200bc02f1e9d005601f8091049e417c2a8912b02824f0c01b819b218e000c00a8017037605c200bc27f050207e40ea805d02ba1e2c96b40158856032c066809722b9000e00190c702820a0413f8015002e026c20f819b006e417c05380350aa608241e08476802f005451c894c802b001401885c10aea0362007c1390001000e00a8c0f002e06a40a0827f0502005400190bf2166481c2bc93c3256e0b340078011006600ec85f80430eca1ba48ef83270c2e0b22021d08920c208da01dc04f0a2100ce85f8c73039a0f3c39e807a802f27e400ac03f002a086c003801b0086000c51c905b217e005c0d481d1000601a40178033010e06c40018989035a28649ad850d1bd500ce00186b1062a365c0c39606805f3d2c0478102802f005410d8007003628e4001905b00d2087c2a985510086050413f873d06b6005c1168121005e0bea00bc7650ed60d6c00d90c7000628e411b81d5002e40241fc935b016e00cc20886b11311005600d8043028209fc14090c7007e28e40078011002600ec026835906b61dac00a8c4d046e04e42ac8f5302990056001905b028200540e883a900a2) (ReplayFast.packedGroup 4 0x74006942510e222bc0118a73011a0022011c00d02ca0b8c075401d803a0032010c0032c36078c000401d956a1d745968161271e50c2009c4a3094e122c0094017800e012a009c191000600345e880c70eb22ac40bc806d0b420004a1a961b1651003e4ae80ff02aa4edc4b34005802e557c00390bf096a005c0038c730e7e1cec85f801d2abe0ab4104801300060ea40108023001e072c0e281f9095e42cc16594151e1a165c23e847900fe029479b932d07fa050401f800304da03a48638563004a0014698802f1e96368c1728cd2800b041400180050c4e1bfc1a18d0d1501001608280031a4a009c13080050145009e08d81a2804b04147798025054a3cb2012c1050006189c01380251bde09847f340279ea23d0c04787c71cd100961a1802504821bb2012c1050085003e00b800718e61cf4aaf8013000607b40c5855f05fa154c19593bf25fe003a011c021002e001c639873f00060112010c017003a3c2c0a04017803a00041048105240e08749d985530aaa009474582f70552005c03440118022050200ec01b0281004e0a080132411006e01b8003003a02143a280cd02f60044010801b25d600fc08283cb085600a4011847501664f0ca3c401da5d602440cd8037007e041400190cd27860ab400e8c73001e1cfc1da8b050196)) (q (ReplayFast.packedGroup 3 0x19c069815318923c9c30185ff0c020e3a009c1d1001e00c424580130372020c18a817900da005c000401383a2003c0188009036e2ada007c1d1007a038c01e8ab5091605e406e8000800b0024002800f007a278c518896501f200348f98a28801f00144b380050126059c0048a3513ca47cc0d48a3c8013001424584a709460024007801302ce024c51e803913e62794691954b1445004e2458005094e128c004800f003203c400981b901ce03dc6ca80aa8027004c4f08a2702ca0202009c9e3284a21cc3c9910701120272007c00d001e259c4b5954b02fe256c8838962801307442518191094e001424580130042) (q (ReplayFast.packedGroup 2 0x2c00b80af0006000400d80068007050400583470006006c3b140078006001c08d40178352043a009c00f03522ad2007c6a9000a003400484ae801b0504004800b0916003c0e881fb00260d3400685dd002e03d4057801f17e2144c5548aaf230201c200bc5dd0ea60ea42d08315020234c4330865f00da) (ReplayFast.packedGroup 1 0xc008803f0002011a001c011002a00060008525001206a425740018026003c002800d0282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30229 : (runProg 6 (evenMask 217) (s30229,get4 s30229 0) p30229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h82 h84 h86 h88 h94 h96 h104 h106 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30229 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z5131 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R (R Z6003 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R Z7071 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3771,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2236,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2236,Z2236⟩,⟨(R Z3014 u106 106),(R Z7389 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4761 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,Z5548,Z1394,Z1394⟩,⟨Z2389,Z6764,Z2389,Z2389⟩,⟨Z3196,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4935 u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1760 u106 106),Z5787,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2596 49),Z6896,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,Z7757,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5165 u42 42) u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨Z2860,(R (R Z7125 u94 94) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5281 u84 84),Z1268,Z1268⟩,⟨(R Z2263 u42 42),Z6580,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7434 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R (R Z5618 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6818 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3226 u94 94),(R (R (R Z7670 u40 40) u104 104) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z683,(R Z4989 u76 76),Z683,Z683⟩,⟨Z1813,Z5810,Z1813,Z1813⟩,⟨Z2665,Z6969,Z2665,Z2665⟩,⟨Z3420,(R Z7788 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨Z990,Z5190,Z990,Z990⟩,⟨Z2015,Z6256,Z2015,Z2015⟩,⟨(R u49 Z2927 49),(R Z7164 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨Z1307,(R Z5308 u84 84),Z1307,Z1307⟩,⟨Z2328,(R (R Z6645 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3101,(R (R Z7473 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z491,Z4867,Z491,Z491⟩,⟨(R u22 Z1508 22),Z5671,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2510 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R (R (R Z5036 u42 42) u76 76) u106 106),Z712,Z712⟩,⟨Z1848,(R (R Z5840 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2732 113),(R Z6991 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,(R (R Z7823 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨(R u22 Z1096 22),(R Z5227 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2131 u106 106),(R (R Z6423 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2976,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4161 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,(R (R Z5474 u42 42) u106 106),Z1362,Z1362⟩,⟨Z2358,(R (R Z6724 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z7594 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4911 u76 76),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5754 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6867 u40 40) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R Z7732 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5065 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1894,Z5865,Z1894,Z1894⟩,⟨(R u22 Z2773 22),Z7027,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3534,Z7848,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5150 u42 42) u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1934,Z6024,Z1934,Z1934⟩,⟨Z2829,(R Z7096 u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5257 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2241,(R Z6525 u94 94),Z2241,Z2241⟩,⟨Z3018,Z7397,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R Z4770 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1402,(R (R Z5567 u42 42) u106 106),Z1402,Z1402⟩,⟨(R Z2396 u106 106),Z6774,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3200,(R (R Z7645 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4966 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨(R u49 Z2609 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,Z7761,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5172 u42 42) u106 106),Z940,Z940⟩,⟨Z1970,Z6100,Z1970,Z1970⟩,⟨(R (R Z2882 u24 24) u40 40),Z7131,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R Z1286 u81 81),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2285,(R (R Z6603 u40 40) u104 104),Z2285,Z2285⟩,⟨Z3071,(R Z7442 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4820,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1473,(R (R Z5634 u42 42) u106 106),Z1473,Z1473⟩,⟨(R Z2476 u40 40),(R Z6826 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),Z7680,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,(R Z5012 u76 76),Z691,Z691⟩,⟨Z1818,Z5814,Z1818,Z1818⟩,⟨Z2670,(R (R Z6975 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3436,(R (R Z7798 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5210 u84 84),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6276,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7296 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z295,Z3880,Z295,Z295⟩,⟨Z1318,(R Z5312 u84 84),Z1318,Z1318⟩,⟨Z2339,(R (R Z6652 u40 40) u104 104),Z2339,Z2339⟩,⟨(R Z3118 u116 116),(R Z7486 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4875,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u22 Z1518 22),(R (R Z5688 u42 42) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2516 49),Z6846,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5040 u42 42) u76 76) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1866 u104 104),(R (R Z5844 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2743 113),(R Z6998 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z150,Z3746,Z150,Z150⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5232 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨(R Z2988 u42 42),(R Z7352 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4733 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5488 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2368,Z6729,Z2368,Z2368⟩,⟨(R u127 Z3163 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z577,(R Z4918 u76 76),Z577,Z577⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6877,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),Z7739,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5071 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,(R Z5910 u94 94),Z1900,Z1900⟩,⟨Z2787,(R Z7031 u116 116),Z2787,Z2787⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5155,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1944,Z6052,Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z7107 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3820,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1236,(R Z5272 u84 84),Z1236,Z1236⟩,⟨Z2249,Z6536,Z2249,Z2249⟩,⟨(R u63 Z3036 63),Z7417,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4780 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1409,(R (R Z5571 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2400 u106 106),(R Z6782 u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3209,Z7651,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,(R (R Z5798 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z6935 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,Z7765,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3654,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5176 u42 42) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1974 u104 104),Z6132,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),(R Z7149 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1291,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1291,Z1291⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6631 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3086,Z7448,Z3086,Z3086⟩⟩,⟨⟨Z470,Z4839,Z470,Z470⟩,⟨(R (R Z1494 u94 94) u95 95),Z5648,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2492,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2492,Z2492⟩,⟨(R u63 Z3237 63),(R Z7689 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z5018 u76 76),Z695,Z695⟩,⟨Z1826,(R (R Z5819 u42 42) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2701 49),Z6981,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3452,(R (R Z7802 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5215 u42 42) u84 84) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2104 u42 42),(R Z6308 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3884,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u82 Z1328 82),Z5441,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2345,Z6709,Z2345,Z2345⟩,⟨(R Z3122 u116 116),(R (R Z7571 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4886 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5692 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6854,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7722 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R Z5052 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5848 u42 42) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2755,(R (R Z7009 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3510,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨(R Z1150 u24 24),(R Z5238 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2212,(R (R Z6468 u40 40) u104 104),Z2212,Z2212⟩,⟨Z2992,Z7360,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R Z4742 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R Z5492 u42 42) u106 106),Z1376,Z1376⟩,⟨(R Z2374 u42 42),Z6735,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3175,(R (R Z7616 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z585,(R (R Z4924 u76 76) u84 84),Z585,Z585⟩,⟨(R Z1733 u42 42),(R (R Z5770 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2572 113),Z6883,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7746,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5095 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨Z2796,Z7036,Z2796,Z2796⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z910 82),Z5161,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1956,Z6068,Z1956,Z1956⟩,⟨(R u127 Z2850 127),(R Z7118 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5276 u84 84),Z1262,Z1262⟩,⟨Z2259,Z6564,Z2259,Z2259⟩,⟨(R u127 Z3050 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4803,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5583,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6791,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,(R (R Z7660 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z4978 u76 76),Z669,Z669⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨Z2652,Z6945,Z2652,Z2652⟩,⟨Z3412,(R (R Z7777 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u81 81),Z5186,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1989,Z6168,Z1989,Z1989⟩,⟨(R u49 Z2917 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1298,(R Z5299 u84 84),Z1298,Z1298⟩,⟨Z2300,(R (R Z6639 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3093,(R (R Z7454 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4861 u42 42) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1499 u95 95),Z5664,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2503,(R Z6837 u94 94),Z2503,Z2503⟩,⟨(R u63 Z3247 63),(R (R Z7694 u94 94) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,(R Z5023 u76 76),Z704,Z704⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R u49 Z2713 49),(R Z6987 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3458,(R (R Z7819 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),(R Z5221 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,Z6404,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z7338,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3995,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1337 u94 94),Z5464,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,Z6719,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4902,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5703,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2530 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z7727 u94 94) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5059 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,(R (R Z5852 u42 42) u106 106),Z1879,Z1879⟩,⟨(R u22 Z2766 22),(R (R Z7018 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3527,(R Z7843 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z165,Z3764,Z165,Z165⟩,⟨(R u88 Z1156 88),(R Z5245 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,(R Z6496 u94 94),Z2219,Z2219⟩,⟨Z3004,(R (R Z7378 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z374 u24 24),(R Z4751 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1389 u95 95),(R (R Z5514 u42 42) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2382,Z6743,Z2382,Z2382⟩,⟨Z3188,Z7625,Z3188,Z3188⟩⟩,⟨⟨Z589,(R (R Z4929 u76 76) u84 84),Z589,Z589⟩,⟨(R Z1737 u42 42),Z5775,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6889,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R (R Z7750 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5118,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1922,(R Z5988 u94 94),Z1922,Z1922⟩,⟨(R Z2804 u86 86),Z7058,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z5136,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R (R Z6004 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R (R Z7075 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3773,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1171,(R Z5254 u84 84),Z1171,Z1171⟩,⟨Z2237,(R Z6512 u94 94),Z2237,Z2237⟩,⟨(R Z3015 u106 106),Z7391,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4764,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R (R Z5552 u42 42) u106 106),Z1396,Z1396⟩,⟨Z2390,(R Z6768 u94 94),Z2390,Z2390⟩,⟨Z3197,(R Z7638 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4936 u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1761,Z5788,Z1761,Z1761⟩,⟨(R u49 Z2597 49),(R Z6898 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z7758,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5168,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨Z2870,(R Z7126 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u81 81),(R Z5282 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2273,Z6584,Z2273,Z2273⟩,⟨(R u127 Z3062 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5622,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u94 94),(R (R Z7671 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,(R Z4990 u76 76),Z688,Z688⟩,⟨Z1814,Z5811,Z1814,Z1814⟩,⟨Z2666,(R Z6971 u94 94),Z2666,Z2666⟩,⟨Z3432,Z7790,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z5192,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),Z6260,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),Z7165,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,⟨(R Z1310 u18 18),(R Z5309 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2329,(R (R Z6647 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3107,Z7478,Z3107,Z3107⟩⟩,⟨⟨Z502,(R (R Z4869 u42 42) u106 106),Z502,Z502⟩,⟨(R u22 Z1509 22),(R (R Z5673 u42 42) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2511 49),Z6843,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z7704 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R (R (R Z5037 u42 42) u76 76) u106 106),Z715,Z715⟩,⟨Z1853,(R (R Z5841 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2733 113),Z6992,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3467,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R (R Z5228 u42 42) u84 84) u106 106),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z6424 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2978,(R Z7348 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4163 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z5478,Z1363,Z1363⟩,⟨Z2362,Z6726,Z2362,Z2362⟩,⟨(R u127 Z3153 127),Z7595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z568,(R Z4913 u76 76),Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5755,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R (R Z6868 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z7733,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,Z5871,Z1896,Z1896⟩,⟨Z2774,(R Z7028 u116 116),Z2774,Z2774⟩,⟨Z3536,(R Z7849 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z788 79),Z5152,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1941,Z6028,Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z7097,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3797,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5268 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2242,(R Z6527 u94 94),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z7411,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4774 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1403,(R (R Z5568 u42 42) u106 106),Z1403,Z1403⟩,⟨(R Z2397 u106 106),(R Z6776 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3201,Z7647,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4969 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z5794,Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6927,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7762,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5173 u42 42) u106 106),Z941,Z941⟩,⟨(R Z1971 u104 104),Z6108,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7134 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨(R Z1287 u81 81),(R Z5291 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2289 u106 106),(R (R Z6604 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3073,(R Z7443 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z455,Z4822,Z455,Z455⟩,⟨Z1490,(R (R Z5635 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2477,Z6827,Z2477,Z2477⟩,⟨(R u63 Z3233 63),(R Z7685 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R (R (R Z5014 u42 42) u76 76) u106 106),Z692,Z692⟩,⟨Z1820,Z5815,Z1820,Z1820⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,⟨Z3437,(R (R Z7799 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1025 22),(R Z5212 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2029,Z6280,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z7303,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3881,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u82 Z1322 82),Z5421,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2341,Z6656,Z2341,Z2341⟩,⟨(R Z3119 u116 116),(R Z7487 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4883 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1519,(R (R Z5689 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2517 49),Z6847,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5041 u42 42) u76 76) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5845 u42 42) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z6999,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,(R (R Z7828 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z155,Z3756,Z155,Z155⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z5234 u84 84),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2191,(R Z6452 u94 94),Z2191,Z2191⟩,⟨(R Z2989 u42 42),Z7354,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4734 u76 76) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5489 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2369 u42 42),Z6730,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4919 u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5767,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6879,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7740,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5072 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,Z5918,Z1901,Z1901⟩,⟨Z2790,Z7032,Z2790,Z2790⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5156,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1946 u40 40),Z6056,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z7111 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1256,(R Z5273 u84 84),Z1256,Z1256⟩,⟨Z2250,(R (R Z6543 u40 40) u104 104),Z2250,Z2250⟩,⟨(R u63 Z3037 63),(R Z7420 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4782 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z5573,Z1410,Z1410⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨Z3211,(R (R Z7653 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),(R Z4973 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R (R Z5799 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2635 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7766 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5177 u42 42) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1975,Z6136,Z1975,Z1975⟩,⟨(R u88 Z2900 88),(R (R Z7153 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u22 Z263 22),Z3863,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1292,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1292,Z1292⟩,⟨(R Z2293 u76 76),(R (R Z6632 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3087,(R Z7450 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z471,(R (R Z4842 u42 42) u106 106),Z471,Z471⟩,⟨(R (R Z1495 u94 94) u95 95),Z5650,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2493,(R Z6834 u94 94),Z2493,Z2493⟩,⟨(R u63 Z3238 63),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z696,(R Z5019 u76 76),Z696,Z696⟩,⟨Z1828,(R (R Z5820 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6982 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5218 u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2105 u42 42),Z6320,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2953 113),Z7330,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u82 Z1329 82),Z5444,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2347,Z6712,Z2347,Z2347⟩,⟨(R Z3123 u116 116),Z7576,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4887 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5694,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7724 u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5054 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z5849 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u22 Z2757 22),Z7011,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3512,(R (R Z7832 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨(R Z1151 u24 24),(R (R (R Z5240 u42 42) u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2214,Z6472,Z2214,Z2214⟩,⟨Z2995,Z7361,Z2995,Z2995⟩⟩,⟨⟨Z349,(R (R (R Z4744 u42 42) u76 76) u106 106),Z349,Z349⟩,⟨Z1381,(R (R Z5493 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2376,(R Z6737 u94 94),Z2376,Z2376⟩,⟨Z3177,(R (R Z7617 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z586,(R (R Z4925 u76 76) u84 84),Z586,Z586⟩,⟨(R Z1734 u42 42),(R (R Z5771 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2573 113),Z6885,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z7747,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z5098,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨(R Z2801 u86 86),Z7053,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5162,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1957,(R (R Z6075 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u127 Z2852 127),(R Z7119 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,(R Z5277 u84 84),Z1264,Z1264⟩,⟨Z2260,Z6568,Z2260,Z2260⟩,⟨(R u127 Z3051 127),Z7429,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4806 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1427 96),Z5588,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6807 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,(R (R Z7667 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z671,(R Z4981 u76 76),Z671,Z671⟩,⟨Z1800,Z5805,Z1800,Z1800⟩,⟨Z2656,Z6959,Z2656,Z2656⟩,⟨Z3413,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3672,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,Z5187,Z978,Z978⟩,⟨Z1990,Z6244,Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨Z1300,(R Z5300 u84 84),Z1300,Z1300⟩,⟨Z2319,(R (R Z6640 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3094,(R (R Z7461 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z483 u42 42),Z4864,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u22 Z1505 22),Z5667,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2504 u104 104),(R Z6838 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R Z7695 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R Z5025 u76 76),Z706,Z706⟩,⟨Z1838,Z5835,Z1838,Z1838⟩,⟨(R u49 Z2719 49),(R Z6988 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3460,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1084 22),(R Z5222 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2122,(R Z6408 u94 94),Z2122,Z2122⟩,⟨Z2961,Z7341,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4021 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5466 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2352,(R Z6720 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z7586 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4904 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5705,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2531 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z7728 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5061 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1881,Z5853,Z1881,Z1881⟩,⟨Z2767,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2767,Z2767⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨(R u88 Z1158 88),(R Z5246 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,(R Z6504 u94 94),Z2223,Z2223⟩,⟨Z3006,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4754,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1390 u95 95),Z5522,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2383,Z6744,Z2383,Z2383⟩,⟨Z3190,Z7628,Z3190,Z3190⟩⟩,⟨⟨Z590,(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),Z590,Z590⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6890 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3324,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5120 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,Z5992,Z1923,Z1923⟩,⟨(R Z2805 u86 86),(R (R Z7061 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z5148,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,Z6008,Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R Z7079 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3774,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1181 u95 95),(R Z5255 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2238,(R Z6516 u94 94),Z2238,Z2238⟩,⟨(R Z3016 u106 106),(R Z7395 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),Z4765,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1397,(R (R Z5559 u42 42) u106 106),Z1397,Z1397⟩,⟨Z2394,Z6769,Z2394,Z2394⟩,⟨Z3198,(R (R Z7640 u94 94) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4952 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),(R (R Z5789 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),Z6920,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7759,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5169,Z917,Z917⟩,⟨Z1968,(R Z6092 u116 116),Z1968,Z1968⟩,⟨(R Z2880 u40 40),(R Z7127 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u81 81),(R Z5283 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2274,Z6588,Z2274,Z2274⟩,⟨(R u127 Z3063 127),(R Z7439 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4818,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z5623,Z1470,Z1470⟩,⟨Z2454,(R (R Z6822 u40 40) u104 104),Z2454,Z2454⟩,⟨(R Z3228 u94 94),(R (R Z7672 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,(R Z4992 u76 76),Z689,Z689⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨Z2667,Z6972,Z2667,Z2667⟩,⟨Z3433,(R Z7794 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5208 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6268 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),(R Z7167 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u82 Z1316 82),(R Z5310 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2330,(R (R Z6648 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3109,Z7481,Z3109,Z3109⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4873,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,Z5678,Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6844,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5038 u42 42) u76 76) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1859,(R (R Z5842 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2738 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R (R Z7825 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3742,Z146,Z146⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z5229 u84 84),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R Z2134 u106 106),Z6428,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2986 u42 42),(R (R Z7350 u94 94) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4661 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5479,Z1364,Z1364⟩,⟨Z2363,Z6727,Z2363,Z2363⟩,⟨(R u127 Z3154 127),Z7603,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z569,(R (R (R Z4914 u42 42) u76 76) u106 106),Z569,Z569⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5758,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6875 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7734 u40 40) u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5069 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨Z2781,Z7029,Z2781,Z2781⟩,⟨Z3538,Z7851,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5153,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1942,Z6032,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R (R Z7100 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5269 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2247,(R Z6528 u94 94),Z2247,Z2247⟩,⟨(R u63 Z3025 63),(R Z7412 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4775 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1404,(R (R Z5569 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2398,Z6777,Z2398,Z2398⟩,⟨Z3203,(R Z7649 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4970 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R (R Z5796 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z6929 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7763 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R (R Z5174 u42 42) u106 106),Z960,Z960⟩,⟨(R Z1972 u104 104),Z6120,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7135,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z259 22),Z3858,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1288,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1288,Z1288⟩,⟨(R (R Z2290 u76 76) u106 106),Z6612,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3080,Z7445,Z3080,Z3080⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1491,(R (R Z5636 u42 42) u106 106),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6829 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),Z7687,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,(R Z5015 u76 76),Z693,Z693⟩,⟨Z1821,Z5816,Z1821,Z1821⟩,⟨Z2673,Z6977,Z2673,Z2673⟩,⟨Z3439,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z5213 u84 84),Z1063,Z1063⟩,⟨Z2095,Z6292,Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z7304 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3882,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u82 Z1323 82),(R (R Z5424 u42 42) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2342,Z6668,Z2342,Z2342⟩,⟨Z3120,Z7488,Z3120,Z3120⟩⟩,⟨⟨Z512,(R (R Z4884 u42 42) u106 106),Z512,Z512⟩,⟨(R u22 Z1520 22),(R (R Z5690 u42 42) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2518 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z5043 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1868 u116 116),(R (R Z5846 u42 42) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2745 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R (R Z7829 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨Z1129,(R Z5235 u84 84),Z1129,Z1129⟩,⟨Z2203,Z6456,Z2203,Z2203⟩,⟨(R Z2990 u42 42),(R (R Z7355 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4737 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z5490 u42 42) u106 106),Z1371,Z1371⟩,⟨(R Z2370 u42 42),Z6732,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R Z4920 u76 76),Z580,Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5768 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6881 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5092,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,Z5956,Z1905,Z1905⟩,⟨Z2791,(R Z7034 u116 116),Z2791,Z2791⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5158 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1948 u40 40),(R Z6060 u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),Z7116,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R Z5274 u84 84),Z1259,Z1259⟩,⟨Z2251,(R (R Z6544 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u127 Z3045 127),Z7421,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4783 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z5577,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6786 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,Z7658,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4975 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1797,(R (R Z5800 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2636 113),Z6941,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7767 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5179,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1976 u104 104),(R (R Z6143 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7154 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u22 Z267 22),Z3864,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1294,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1294,Z1294⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6635 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3091,Z7451,Z3091,Z3091⟩⟩,⟨⟨Z480,Z4859,Z480,Z480⟩,⟨(R (R Z1496 u94 94) u95 95),Z5652,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2501 u104 104),(R Z6835 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3241 63),(R Z7692 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z697,(R Z5020 u76 76),Z697,Z697⟩,⟨Z1832,(R (R Z5821 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u49 Z2707 49),(R Z6984 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7817,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5219 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),(R (R Z6323 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2955 113),(R Z7332 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1330,(R (R Z5447 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,⟨Z3124,Z7577,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4888 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5698,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7725 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5056 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R (R Z5850 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2761,(R (R Z7016 u40 40) u104 104),Z2761,Z2761⟩,⟨Z3514,(R Z7840 u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,⟨(R Z1153 u24 24),(R Z5243 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨Z2998,(R (R Z7363 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z353,(R Z4747 u76 76),Z353,Z353⟩,⟨Z1382,Z5506,Z1382,Z1382⟩,⟨Z2377,Z6738,Z2377,Z2377⟩,⟨Z3182,Z7618,Z3182,Z3182⟩⟩,⟨⟨Z587,(R (R Z4927 u76 76) u84 84),Z587,Z587⟩,⟨Z1735,(R (R Z5772 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6886,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3318,(R (R Z7748 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z5100,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨(R Z2802 u86 86),Z7055,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5163,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1958,(R (R Z6076 u40 40) u104 104),Z1958,Z1958⟩,⟨Z2855,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R (R (R Z5278 u42 42) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2261,(R (R Z6575 u40 40) u104 104),Z2261,Z2261⟩,⟨(R u127 Z3056 127),(R Z7431 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1433 96),(R (R Z5591 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6811 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3224,(R (R Z7668 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z676,(R Z4982 u76 76),Z676,Z676⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨Z2662,(R Z6960 u94 94),Z2662,Z2662⟩,⟨Z3417,(R (R Z7780 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5188,Z979,Z979⟩,⟨(R Z2001 u40 40),Z6248,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7160 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z282,Z3874,Z282,Z282⟩,⟨Z1301,(R Z5303 u84 84),Z1301,Z1301⟩,⟨Z2326,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2326,Z2326⟩,⟨Z3096,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R Z484 u42 42),Z4865,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1506,Z5668,Z1506,Z1506⟩,⟨(R Z2505 u104 104),Z6839,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7696 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z5027 u76 76),Z708,Z708⟩,⟨(R Z1843 u40 40),(R (R Z5838 u42 42) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2727 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3462,(R (R Z7821 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),(R Z5225 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2125,Z6412,Z2125,Z2125⟩,⟨Z2965,Z7342,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,Z5469,Z1343,Z1343⟩,⟨Z2356,Z6721,Z2356,Z2356⟩,⟨(R u63 Z3140 63),(R Z7587 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4906 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5707,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R (R Z7730 u94 94) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z5063 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1892,Z5855,Z1892,Z1892⟩,⟨(R u22 Z2768 22),(R (R Z7020 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3531,(R Z7846 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z180,Z3767,Z180,Z180⟩,⟨(R u88 Z1159 88),(R Z5248 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,(R (R (R Z6505 u40 40) u94 94) u104 104),Z2224,Z2224⟩,⟨Z3009,(R (R Z7381 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4758,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1392 u95 95),(R (R Z5544 u42 42) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2384,(R Z6745 u116 116),Z2384,Z2384⟩,⟨Z3194,(R Z7630 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z591,(R (R Z4933 u76 76) u84 84),Z591,Z591⟩,⟨Z1751,Z5779,Z1751,Z1751⟩,⟨Z2594,Z6891,Z2594,Z2594⟩,⟨Z3325,(R (R Z7752 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z5125,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2806,(R Z7065 u116 116),Z2806,Z2806⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z5149,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1933,Z6012,Z1933,Z1933⟩,⟨(R u63 Z2826 63),Z7095,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5256 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2240,(R Z6520 u94 94),Z2240,Z2240⟩,⟨(R Z3017 u106 106),(R Z7396 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4766,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1398,(R (R Z5566 u42 42) u106 106),Z1398,Z1398⟩,⟨(R Z2395 u106 106),(R (R Z6772 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3199,(R Z7642 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1763 u106 106),Z5792,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2607 49),(R Z6921 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,(R Z7760 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z5170,Z922,Z922⟩,⟨Z1969,Z6096,Z1969,Z1969⟩,⟨(R Z2881 u24 24),(R (R Z7130 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R Z1285 u81 81),(R Z5284 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2276,Z6600,Z2276,Z2276⟩,⟨Z3068,(R (R Z7441 u94 94) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4819 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z5632 u42 42) u106 106),Z1471,Z1471⟩,⟨(R Z2475 u40 40),Z6824,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3229 u94 94),(R Z7679 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,(R (R (R Z4995 u42 42) u76 76) u106 106),Z690,Z690⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,⟨Z2668,Z6973,Z2668,Z2668⟩,⟨Z3434,(R Z7795 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5209 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),Z6272,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7170 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1317,(R Z5311 u84 84),Z1317,Z1317⟩,⟨Z2338,(R (R Z6651 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3113,Z7482,Z3113,Z3113⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4874,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u22 Z1517 22),Z5685,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2515 49),(R Z6845 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R (R (R Z5039 u42 42) u76 76) u106 106),Z719,Z719⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5843 u42 42) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2739 113),Z6996,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R (R Z7826 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z149,Z3745,Z149,Z149⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z5231 u84 84),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2135,Z6443,Z2135,Z2135⟩,⟨Z2987,(R Z7351 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4663 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5481 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2364,(R Z6728 u116 116),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,(R Z4917 u76 76),Z576,Z576⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6876,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z7736,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5070 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,Z5890,Z1899,Z1899⟩,⟨Z2782,Z7030,Z2782,Z2782⟩,⟨Z3539,(R Z7852 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z5154,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,Z6040,Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R Z7104 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2248,(R Z6532 u94 94),Z2248,Z2248⟩,⟨(R u63 Z3030 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,(R (R (R Z4777 u42 42) u84 84) u106 106),Z406,Z406⟩,⟨Z1408,(R (R Z5570 u42 42) u106 106),Z1408,Z1408⟩,⟨(R Z2399 u106 106),Z6781,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3208,Z7650,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R Z4971 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,(R (R Z5797 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6931,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7764,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R Z5175 u42 42) u106 106),Z961,Z961⟩,⟨(R Z1973 u104 104),(R Z6128 u94 94),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7138 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z261 22),Z3860,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1289,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1289,Z1289⟩,⟨(R (R Z2291 u76 76) u106 106),Z6628,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3085,(R (R Z7446 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z460,(R (R Z4831 u42 42) u106 106),Z460,Z460⟩,⟨Z1493,(R (R Z5637 u42 42) u106 106),Z1493,Z1493⟩,⟨(R Z2479 u40 40),(R Z6830 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3236 63),(R Z7688 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z694,(R Z5017 u76 76),Z694,Z694⟩,⟨Z1822,(R (R Z5818 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2700,(R Z6979 u116 116),Z2700,Z2700⟩,⟨Z3451,(R (R Z7801 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R Z5214 u84 84),Z1065,Z1065⟩,⟨Z2102,Z6300,Z2102,Z2102⟩,⟨(R u113 Z2947 113),(R Z7321 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3883,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,(R (R Z5436 u42 42) u106 106),Z1324,Z1324⟩,⟨Z2344,Z6672,Z2344,Z2344⟩,⟨(R Z3121 u116 116),(R Z7567 u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4885 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1523 u32 32),(R (R Z5691 u42 42) u106 106),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5045 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5847 u42 42) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2753,(R Z7006 u116 116),Z2753,Z2753⟩,⟨Z3508,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨Z1148,(R Z5237 u84 84),Z1148,Z1148⟩,⟨Z2204,Z6460,Z2204,Z2204⟩,⟨(R Z2991 u42 42),(R Z7359 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4741 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z5491 u42 42) u106 106),Z1375,Z1375⟩,⟨(R Z2373 u42 42),Z6733,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3166 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,(R (R Z4923 u76 76) u84 84),Z581,Z581⟩,⟨Z1712,(R (R Z5769 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R Z6882 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7743,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5093,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,Z5960,Z1906,Z1906⟩,⟨Z2793,(R Z7035 u116 116),Z2793,Z2793⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5160,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,Z6064,Z1955,Z1955⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R Z5275 u84 84),Z1260,Z1260⟩,⟨Z2252,Z6552,Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z7424,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4799,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1421 96),Z5581,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6790 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z7659,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4976 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,(R (R Z5801 u42 42) u106 106),Z1798,Z1798⟩,⟨(R Z2645 u116 116),(R Z6943 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3399,Z7768,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),Z5183,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1977,(R (R Z6144 u40 40) u104 104),Z1977,Z1977⟩,⟨Z2912,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨Z1295,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1295,Z1295⟩,⟨Z2295,(R (R Z6636 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3092,Z7452,Z3092,Z3092⟩⟩,⟨⟨(R Z481 u42 42),Z4860,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5663,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2502 u104 104),(R (R Z6836 u94 94) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3245 63),(R Z7693 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z702,(R (R (R Z5022 u42 42) u76 76) u106 106),Z702,Z702⟩,⟨Z1833,(R (R Z5822 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2712 49),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3456,(R (R Z7818 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5220 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),Z6348,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z7336 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3993,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1334 82),Z5452,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2350,Z6715,Z2350,Z2350⟩,⟨(R u63 Z3126 63),(R Z7578 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4899,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5700,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2528 113),Z6861,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z7726 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5058 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,(R (R Z5851 u42 42) u106 106),Z1875,Z1875⟩,⟨(R u22 Z2763 22),(R (R Z7017 u40 40) u104 104),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3515,Z7842,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨(R Z1154 u24 24),(R Z5244 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,Z6492,Z2218,Z2218⟩,⟨Z3002,(R (R Z7370 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z354,(R Z4749 u76 76),Z354,Z354⟩,⟨(R Z1388 u95 95),Z5511,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2378,(R (R Z6741 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3183,Z7621,Z3183,Z3183⟩⟩,⟨⟨Z588,(R (R Z4928 u76 76) u84 84),Z588,Z588⟩,⟨(R Z1736 u42 42),(R (R Z5773 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2575 113),Z6888,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R (R Z7749 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5108 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,(R Z5987 u94 94),Z1920,Z1920⟩,⟨(R Z2803 u86 86),(R Z7057 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5164,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨Z2859,(R Z7124 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5280 u84 84),Z1267,Z1267⟩,⟨Z2262,(R (R Z6576 u40 40) u104 104),Z2262,Z2262⟩,⟨(R u127 Z3057 127),Z7433,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5608,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6816,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3225 u94 94),(R (R Z7669 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z677,(R (R (R Z4984 u42 42) u76 76) u106 106),Z677,Z677⟩,⟨Z1812,Z5808,Z1812,Z1812⟩,⟨Z2664,(R (R Z6964 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3418,(R (R Z7781 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3682,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,Z5189,Z980,Z980⟩,⟨(R Z2002 u40 40),(R Z6252 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),Z7163,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨Z1304,(R Z5307 u84 84),Z1304,Z1304⟩,⟨Z2327,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2327,Z2327⟩,⟨Z3100,(R (R Z7472 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z485 u42 42),Z4866,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1507,Z5669,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6840,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R (R (R Z5029 u42 42) u76 76) u106 106),Z710,Z710⟩,⟨Z1846,(R (R Z5839 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2731 113),(R Z6990 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3463,(R (R Z7822 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),(R Z5226 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2130 u106 106),Z6416,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R Z7343 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z318 15),(R Z4121 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,Z5472,Z1356,Z1356⟩,⟨Z2357,Z6722,Z2357,Z2357⟩,⟨(R u127 Z3151 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4907 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5753,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R (R Z7731 u94 94) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5064 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1893,Z5858,Z1893,Z1893⟩,⟨(R u22 Z2769 22),(R (R Z7021 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3533,(R Z7847 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3769,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z5249 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2225,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2225,Z2225⟩,⟨(R Z3012 u106 106),(R (R Z7382 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4760,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),Z5547,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2388,Z6746,Z2388,Z2388⟩,⟨Z3195,(R Z7633 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z618,(R (R Z4934 u76 76) u84 84),Z618,Z618⟩,⟨(R Z1759 u106 106),Z5784,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2595 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R (R Z7753 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z5128,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,Z6000,Z1929,Z1929⟩,⟨(R u63 Z2808 63),Z7070,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30229 ok30229)
