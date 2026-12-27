import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s39874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958079) (lf 14093533220) (lf 57349)) (node (lf 160531180961796) (lf 12885450816) (lf 160531180961796) (lf 160531180961796)) (node (lf 8634004080183119200394) (lf 123157516910646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 1098983321835044876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731907719) (lf 3178789) (lf 107764488110136) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 963882483530252364) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206034056095482002) (lf 900818893198131246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980484301) (lf 1044946177043005514) (lf 16980484301) (lf 16980484301))) (node (node (lf 9346855575561) (lf 3457359) (lf 990899676335767620) (lf 9346855575561)) (node (lf 32439015923739) (lf 918833289694380048) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 864793388674187322) (lf 138003542139083) (lf 138003542139083)) (node (lf 13724936103172250566740) (lf 882782497342259212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698373275) (lf 3252619) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 7379562406379015110684) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 8265105227498765598796) (lf 141302345474209) (lf 141302345474209)) (node (lf 8389615723) (lf 909834881834975252) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1204359) (lf 17249050817) (lf 101166210285606) (lf 1204359)) (node (lf 1035923583015338118) (lf 16643981347) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 119859653066816) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835899593) (lf 105015708942372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3408175) (lf 891820483057057852) (lf 11476787339)) (node (lf 12349513906) (lf 136352529055828) (lf 12349513906) (lf 12349513906)) (node (lf 64327403610133) (lf 102266661666874) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911055) (lf 15838576735) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 3211609) (lf 1044943972181147718) (lf 5570224147)) (node (lf 68723570860061) (lf 9150485859658302554128) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294605) (lf 918839882737614912) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121147447) (lf 7453367388276404027404) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017759898) (lf 3441023) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486430125394151096454) (lf 8043708243428550230044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1135024762163740756) (lf 1876163) (lf 1876163)) (node (lf 16846119099) (lf 15570108436) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 11408998442) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 12080283715) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097415308) (lf 117661435084876) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040960235) (lf 11946156082) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 3244349) (lf 15570108476) (lf 9731940491)) (node (lf 101717107957927) (lf 1117024659922944112) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 109963243061320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177961) (lf 882780298318872584) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838921751) (lf 3514795) (lf 129756465823826) (lf 5838921751)) (node (lf 70922862567481) (lf 102265050841116) (lf 70922862567481) (lf 70922862567481)) (node (lf 105181121531399715726983244) (lf 8855419045659984740416) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 66528440393817) (lf 120955675049996) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1564827) (lf 1008895936393117712) (lf 1564827) (lf 1564827)) (node (lf 12101532535098123534344) (lf 12081020974) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047258149) (lf 12818571284) (lf 7047258149) (lf 7047258149)) (node (lf 139105067245805) (lf 93462515236900) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 11945869362) (lf 10134560903)) (node (lf 11745419407) (lf 1008913531397734458) (lf 11745419407) (lf 11745419407)) (node (lf 63227757764691) (lf 16643981396) (lf 63227757764691) (lf 63227757764691)) (node (lf 13429788193594314408036) (lf 1004418178778546244) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3162439) (lf 111063828348996) (lf 3154255887)) (node (lf 171531867463734) (lf 105562780467216) (lf 171531867463734) (lf 171531867463734)) (node (lf 103972048137830297584173128) (lf 1080977172347093070) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443662515) (lf 111059801817096) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165808402568) (lf 3260781) (lf 9003002015344788996178) (lf 101165808402568)) (node (lf 1728707) (lf 837768497206870044) (lf 1728707) (lf 1728707)) (node (lf 9298167940976811278492) (lf 1080973869248577608) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955257345633878072) (lf 120952453365780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12953329821) (lf 981874339434151964) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 13423247432) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986815079) (lf 105012755857420) (lf 7986815079) (lf 7986815079)) (node (lf 1007735) (lf 127550328635428) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 90119) (lf 8658067569) (lf 15838576676) (lf 90119)) (node (lf 1315106069256880132) (lf 13422362691) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 109963645616186) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500738633) (lf 12818284564) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13490069641) (lf 3309861) (lf 9002893914660080746552) (lf 13490069641)) (node (lf 133602945179827) (lf 1117004870861127756) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369429) (lf 9298023799943902789678) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211047) (lf 14966997074) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784716) (lf 3195219) (lf 8560280149878373056580) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 1080962876280012816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 918836584202731578) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104933028069) (lf 1062926485121433612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537319477269) (lf 3539321) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768226848834) (lf 9150449837458353291292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564941984) (lf 9150593979034708475980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8255332411) (lf 990899676335603732) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 11140562982) (lf 1335435)) (node (lf 58827831894059) (lf 16912769148) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 138551351017536) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 1826852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 3522863) (lf 107758045659196) (lf 13624500363)) (node (lf 16376045746) (lf 1008923977362178134) (lf 16376045746) (lf 16376045746)) (node (lf 64327135043605) (lf 1080966177230815290) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 16376389748) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3391835) (lf 120959835799626) (lf 12013756563)) (node (lf 1423205656064114716) (lf 927820693713305616) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 51133398229021) (lf 9150503900445091135552) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712130803) (lf 8117450174931155845132) (lf 16712130803) (lf 16712130803))) (node (node (lf 270363) (lf 89620667195420) (lf 270363) (lf 270363)) (node (lf 48933166964805) (lf 1008892084881096732) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 1117015860944044116) (lf 1892547) (lf 1892547)) (node (lf 68727732019261) (lf 990907372917112852) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 882798991359115306) (lf 13221568645)) (node (lf 1941645) (lf 123158390014048) (lf 1941645) (lf 1941645)) (node (lf 12322920488879339913230) (lf 136353133035596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 945860937456959544) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940485) (lf 3408193) (lf 990907372917112892) (lf 9731940485)) (node (lf 135802102669479) (lf 85771570872336) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1080973873812209736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1990771) (lf 1098953083653881864) (lf 1990771) (lf 1990771))) (node (node (lf 1761431) (lf 3228003) (lf 15838576728) (lf 1761431)) (node (lf 11806492703664705601568) (lf 113260167282716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103322218715) (lf 9298167925027583557696) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528440164409) (lf 8707809035685718540300) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1826967) (lf 10940022812) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 109962840309806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 105012487421960) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719069) (lf 11945787428) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 7748515314347014651954) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 107215269298240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 136353804124246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13429788193594314358860) (lf 1062957277017636932) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301985295) (lf 3424585) (lf 8707773037675025088580) (lf 5301985295)) (node (lf 136901614297269) (lf 9664364560) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987481672) (lf 131953475846228) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16846315699) (lf 127552476479496) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 3375473) (lf 1062977062656868440) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 927840489754443804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778331) (lf 9150566955237920948296) (lf 778331) (lf 778331)) (node (lf 141303956283625) (lf 11945787412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1843361) (lf 1116999920441557020) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 14362771542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 2105595) (lf 107758045659172) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 548883) (lf 8658034785) (lf 1098993765584617508) (lf 548883)) (node (lf 10847144912193109418018) (lf 1335380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132458688525) (lf 131953878499386) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196222757368004680) (lf 1564692) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033271307) (lf 3227943) (lf 12348751928) (lf 5033271307)) (node (lf 133602945163411) (lf 1008919579315667022) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158341) (lf 8265069182209072152622) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449927727) (lf 1826904) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956873) (lf 3342675) (lf 9003056050843736145988) (lf 9731956873)) (node (lf 138001260044443) (lf 8043618164838932889616) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 1135009369000935482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135043461982863588) (lf 97865930522636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51131384569869) (lf 3391869) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 8265042150715703230492) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 1008919572671791182) (lf 942181) (lf 942181)) (node (lf 16980599027) (lf 13288128532) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3162371) (lf 111061815083046) (lf 1089541)) (node (lf 10994736881380117200906) (lf 1008913530592428078) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 117661166649416) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227))) (node (node (lf 42332338626571) (lf 3424567) (lf 909835981346619452) (lf 42332338626571)) (node (lf 65424767508531) (lf 1008926174237950042) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400518164) (lf 927847088434823232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577380161132323242088) (lf 630578715964833800) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1243008891726479364) (lf 3244381) (lf 8707809069770579001418) (lf 1243008891726479364)) (node (lf 516155) (lf 1116971880478834704) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 9150512907644345892928) (lf 53332555767837) (lf 53332555767837)) (node (lf 16577880279) (lf 8707754992490189996044) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 98966986424336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964745) (lf 8043744272225569259548) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 8265123247394833252438) (lf 1925283) (lf 1925283)) (node (lf 68727329235005) (lf 120952453791764) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 11409227818) (lf 1006706695)) (node (lf 61026049810471) (lf 864793393975787578) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 123159127523406) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 115461539381308) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3522881) (lf 129749620555836) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 7895909104260166680592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 963882482523619404) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896947) (lf 93467615510536) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642887) (lf 3211625) (lf 134155183489116) (lf 14429642887)) (node (lf 1153027620231119008) (lf 123155772080156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053766813) (lf 918844280784126024) (lf 139103053766813) (lf 139103053766813)) (node (lf 66528305946681) (lf 1098955282677694476) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214830097) (lf 878304192388087836) (lf 2214830097) (lf 2214830097)) (node (lf 1044945627757707400) (lf 119858445107246) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443580645) (lf 882810539452432392) (lf 16443580645) (lf 16443580645)) (node (lf 1153060609606975724) (lf 101160975794212) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 120958225186866) (lf 7305658333200028598407)) (node (lf 1581201) (lf 918844286085726280) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491)) (node (lf 15906726093) (lf 909835989198389318) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892722831) (lf 3260747) (lf 120959433146436) (lf 13892722831)) (node (lf 12953526453) (lf 131951059927056) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961290) (lf 1135024765922148438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306159701) (lf 1098953083654438920) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537361555) (lf 3506545) (lf 9003074085033454960744) (lf 10537361555)) (node (lf 112713432342661) (lf 1008905283047260188) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827035) (lf 927853679062138956) (lf 1827035) (lf 1827035)) (node (lf 1153058410315284712) (lf 101160975794196) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1335331) (lf 11677491246) (lf 1335331) (lf 1335331)) (node (lf 113813212455051) (lf 16644472952) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257831) (lf 9396019212) (lf 15638257831) (lf 15638257831)) (node (lf 2105535) (lf 1098986069003108388) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 1098999263142838308) (lf 1204357)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 120959097602068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3244331) (lf 134152767569976) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 119859854393428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672078421) (lf 864791196093382710) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194319) (lf 15570821224) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3408215) (lf 120959567364166) (lf 1204243)) (node (lf 1126004372998013082) (lf 8265006115321614434320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555817045) (lf 900825484228100160) (lf 53332555817045) (lf 53332555817045)) (node (lf 1135041812513980596) (lf 9395732492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572230797) (lf 3539325) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497927) (lf 8043699236229295472668) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 981902372551442516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315739) (lf 1062960569982205972) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 129753513033766) (lf 4630585349)) (node (lf 12550758539) (lf 112162266964044) (lf 12550758539) (lf 12550758539)) (node (lf 990904631520952460) (lf 136352864600136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742763) (lf 105014769680426) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 1044946171204288572) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 1117015863829921888) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1008911881727639616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657395039200706664) (lf 76974940848136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10182981046450943836164) (lf 3408225) (lf 8707854105766852788298) (lf 10182981046450943836164)) (node (lf 1564859) (lf 9150593946049359642640) (lf 1564859) (lf 1564859)) (node (lf 68725718556749) (lf 1116998268757901376) (lf 68725718556749) (lf 68725718556749)) (node (lf 16577650871) (lf 8117477196528920117260) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 918841536031588368) (lf 1564833) (lf 1564833)) (node (lf 57729259970569) (lf 9298140883638609985564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672658288700) (lf 1098999263142838292) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 134151828045866) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 107214866645050) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 14362001492) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792478797) (lf 13154902084) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 7453376426261984362564) (lf 7526974222789667537028)) (node (lf 1515577) (lf 95667175669776) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 1135019268364009548) (lf 53332287332425) (lf 53332287332425)) (node (lf 111830139851395719213236274) (lf 1044909887320457224) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101165808402568) (lf 3342697) (lf 990907372917162066) (lf 101165808402568)) (node (lf 680003) (lf 810743600907665436) (lf 680003) (lf 680003)) (node (lf 139103053652125) (lf 9150503904843137646664) (lf 139103053652125) (lf 139103053652125)) (node (lf 113643749955258445950943288) (lf 107756703219732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830161) (lf 927831143905607708) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 9127583752) (lf 16443547845) (lf 16443547845)) (node (lf 1153060609204256988) (lf 111055640952868) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1188959098322862084) (lf 3359007) (lf 12348522552) (lf 1188959098322862084)) (node (lf 1466419) (lf 1117002671837872200) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 136355548954736) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980517101) (lf 13556768842) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3490125) (lf 945863679793578052) (lf 13892706439)) (node (lf 1116998273120780468) (lf 819754097892048912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825607806998102042) (lf 1135030263480287328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13724936103172250681444) (lf 9395404812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12550627475) (lf 3195253) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 837755298235498524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517664) (lf 1008918473160163404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153058410315186360) (lf 115454224334868) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 417827) (lf 12215148598) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 109963377180726) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 990896930777956364) (lf 16577781927) (lf 16577781927)) (node (lf 2056383) (lf 1062958370958917668) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90117) (lf 9445859000902036996286) (lf 720932) (lf 90117)) (node (lf 160535408844834) (lf 13087801408) (lf 160535408844834) (lf 160535408844834)) (node (lf 8634058123378647646346) (lf 131953610063926) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454243913) (lf 12818087956) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13490004103) (lf 3195173) (lf 7748515317645549535288) (lf 13490004103)) (node (lf 11289920815357025861650) (lf 1008918477656555596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133264076883) (lf 918833291707645998) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298240007368016167116) (lf 1062960575552520266) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035172900632860393480) (lf 3490127) (lf 1044942872669519940) (lf 10035172900632860393480)) (node (lf 67623924949035) (lf 98965710864400) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733373595) (lf 8265006138411358617658) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104933028083) (lf 909804095509135372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 864776895999770652) (lf 47834058006599) (lf 47834058006599)) (node (lf 140752589668572) (lf 9150548943038434689100) (lf 140752589668572) (lf 140752589668572)) (node (lf 8389615707) (lf 13153894420) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 17249018097) (lf 882796790993616934) (lf 1335431)) (node (lf 1035927981061849222) (lf 16644333688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 123158187999296) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905372803273) (lf 107764957872164) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3440943) (lf 909834881834975292) (lf 13624270987)) (node (lf 134152768102578) (lf 138551552344148) (lf 134152768102578) (lf 134152768102578)) (node (lf 64327672045637) (lf 963872586918969402) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040911023) (lf 15839518828) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3277145) (lf 1098987168514900038) (lf 5570453523)) (node (lf 68723839311901) (lf 9298059812248247402512) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605909) (lf 7896125303430559924288) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986896951) (lf 107761535320076) (lf 7986896951) (lf 7986896951))) (node (node (lf 990879889489084556) (lf 3473791) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466154191170060422) (lf 8265069172313467502620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 1008926169741606996) (lf 1876131) (lf 1876131)) (node (lf 9298289549712696230074) (lf 15838576660) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1062942977796046890) (lf 4630683653)) (node (lf 1400973) (lf 13087703124) (lf 1400973) (lf 1400973)) (node (lf 1695823) (lf 119860458373196) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 990896933328093234) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246859) (lf 3277117) (lf 15838576700) (lf 10537246859)) (node (lf 101717107957911) (lf 1117024662070427760) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 963880283500363848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952557) (lf 9126969352) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237139) (lf 3539297) (lf 134154512400466) (lf 1237139)) (node (lf 11806208975238779568160) (lf 105563585773596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 105180088500219139439820828) (lf 9150566950839874437184) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 66528440393785) (lf 127552744914956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1826971) (lf 1008913528579162128) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123517960) (lf 100067235512366) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7852630117) (lf 107764958093380) (lf 7852630117) (lf 7852630117)) (node (lf 139105067245789) (lf 11408850980) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 1062947375842558002) (lf 11208302727)) (node (lf 16040452263) (lf 1080966176089964602) (lf 16040452263) (lf 16040452263)) (node (lf 47834460741651) (lf 16912449620) (lf 47834460741651) (lf 47834460741651)) (node (lf 13429734148749317144652) (lf 107764958036036) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5301739535) (lf 3227975) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 171531867521081) (lf 109960827043856) (lf 171531867521081) (lf 171531867521081)) (node (lf 12691792317210438565960) (lf 117659824472148) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880275) (lf 115457848393736) (lf 16577880275) (lf 16577880275))) (node (node (lf 12349341832) (lf 3309933) (lf 9003074072938827055186) (lf 12349341832)) (node (lf 1613893) (lf 864790094971142172) (lf 1613893) (lf 1613893)) (node (lf 1135028616763637916) (lf 1135017065582329928) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 136905775554793) (lf 134148203511828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15100813469) (lf 1008895937198424092) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 13691682892) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274567) (lf 860280996711710732) (lf 7047274567) (lf 7047274567)) (node (lf 1007727) (lf 909834881834975268) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155655) (lf 8658067553) (lf 16375513124) (lf 155655)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 112162668904506) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 107764957872148) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 3326245) (lf 108863999754296) (lf 900799099506311300)) (node (lf 102816485367955) (lf 1135019269370642508) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995625029) (lf 8265042160611307880494) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211023) (lf 720959) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 3227987) (lf 8707854102468317904964) (lf 1224996691971784712)) (node (lf 102816351084699) (lf 1135006071808557072) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 963872580610719802) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104933028021) (lf 747674507984289804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 7600959364060951412764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140752589668512) (lf 9298167931624653324364) (lf 140752589668512) (lf 140752589668512)) (node (lf 8255266907) (lf 1044942872669356052) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1335443) (lf 17248952513) (lf 1062940778772791334) (lf 1335443)) (node (lf 10994520702000933650442) (lf 16912449603) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306960629963) (lf 112163608428616) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117020816129425608) (lf 127556167467044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 990899676335603772) (lf 7453250302387237781643)) (node (lf 16376070325) (lf 1080981571400237142) (lf 16376070325) (lf 16376070325)) (node (lf 102762974726248130400632900) (lf 1135009372759359546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 1062964973599031378) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161240211) (lf 3490139) (lf 127556905664586) (lf 14161240211)) (node (lf 1423205656265465884) (lf 981863889644453904) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718605853) (lf 927847081992372288) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130791) (lf 8707745985290935238668) (lf 16712130791) (lf 16712130791))) (node (node (lf 270351) (lf 1335363) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 1080949679992766492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1135030259721961556) (lf 1892515) (lf 1892515)) (node (lf 70926889492541) (lf 1044950569250865172) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 15839084684) (lf 131953476264048) (lf 15839084684) (lf 15839084684)) (node (lf 100949364644899552838074382) (lf 138552156323916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 107764957872188) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279629) (lf 3440961) (lf 1098993765584617532) (lf 10537279629)) (node (lf 100617327796375) (lf 810733704497561616) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1135017069340753992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 882780298319003656) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 3309923) (lf 16375513176) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 10469670940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890977949) (lf 9150666030031676768320) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621122617) (lf 990868890010189836) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1564815) (lf 10469531676) (lf 1564815) (lf 1564815)) (node (lf 128106595131529) (lf 112161863598126) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 105012487553032) (lf 7852564517) (lf 7852564517)) (node (lf 141304224653533) (lf 97862440861732) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 882803389405626418) (lf 11208417415)) (node (lf 1581231) (lf 1008911880586788928) (lf 1581231) (lf 1581231)) (node (lf 102157552558725185994768402) (lf 138552827412566) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091627) (lf 1062972120760156228) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3457353) (lf 9002920942854914785348) (lf 9731956875)) (node (lf 12953526455) (lf 117657408552976) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 138550545711188) (lf 1794139) (lf 1794139)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644179) (lf 3441009) (lf 1099005860212703320) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 98966516170780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 9150593976835685220424) (lf 778327) (lf 778327)) (node (lf 141303956283577) (lf 882806686598234132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12953329809) (lf 1134996726765027356) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 14631207002) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040927463) (lf 909832137485139980) (lf 16040927463) (lf 16040927463)) (node (lf 2105591) (lf 990899676335603748) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 120952453791780) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 14362894422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 136351925076026) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196226605860044872) (lf 778260) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5033287691) (lf 3326247) (lf 120958627840056) (lf 5033287691)) (node (lf 133603213598867) (lf 1080977171206242382) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1008901980485746734) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 14765514844) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3391829) (lf 9003074065242245660740) (lf 9731940489)) (node (lf 855786745484361882) (lf 9150422809263519252496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956933029609626) (lf 9150593969139103825978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298276040563618513076) (lf 101164465455116) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127537679366701088780) (lf 3416479) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 9150485866255372320796) (lf 127007486189767) (lf 127007486189767)) (node (lf 876647) (lf 1117005965339295822) (lf 876647) (lf 876647)) (node (lf 16980599019) (lf 1044943972181000212) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3187075) (lf 11140792358) (lf 872488965)) (node (lf 12550791339) (lf 102266662314042) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 119860189937736) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 882810541734133802) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 3211577) (lf 13288128572) (lf 15944059559941)) (node (lf 31339772698647) (lf 1008926176385433690) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 105565196550208) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171752) (lf 630578717038575624) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981046450943836164) (lf 3277149) (lf 1044946171204403274) (lf 10182981046450943836164)) (node (lf 516151) (lf 1134986279256752144) (lf 516151) (lf 516151)) (node (lf 68725987057741) (lf 963875879145603136) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577880247) (lf 111060070252556) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 837759150552727568) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 8265105201110486532124) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 9150593986731289870426) (lf 1990851) (lf 1990851)) (node (lf 68726792364093) (lf 127550328864788) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 120957688315946) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 918836589504331834) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 131955220676686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224444023324234301610) (lf 120959097602108) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3547567) (lf 134148203937852) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 8264843985735028801552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 981896881033134156) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255332435) (lf 101164197019656) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429905047) (lf 3228009) (lf 129757942218856) (lf 14429905047)) (node (lf 565315) (lf 131951865233436) (lf 565315) (lf 565315)) (node (lf 139103322218701) (lf 7896125307828606435400) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926621024345) (lf 8707854071681992327180) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 4362346525) (lf 864780749122306076) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 123156980039726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241477) (lf 891817738707189768) (lf 15638241477) (lf 15638241477)) (node (lf 1153060609606975708) (lf 1044936275599491108) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122313) (lf 3391773) (lf 129754318340146) (lf 1122313)) (node (lf 1974465) (lf 109964249694280) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 131956428636256) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104396091621) (lf 13288333382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 3293515) (lf 127556503011396) (lf 11745222795)) (node (lf 136902151184565) (lf 136349106503696) (lf 136902151184565) (lf 136902151184565)) (node (lf 104575551798932480008470554) (lf 1008926175378800730) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727597867093) (lf 76968230027276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361547) (lf 3539313) (lf 10537361547) (lf 10537361547)) (node (lf 125907571875973) (lf 1080962877085319196) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827031) (lf 8265069198701746569292) (lf 1827031) (lf 1827031)) (node (lf 9445854497302812360888) (lf 1098979471933243412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 1474595) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 16912908412) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911047) (lf 14966423564) (lf 16040911047) (lf 16040911047)) (node (lf 2056439) (lf 909835981346619428) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 1062977062656868388) (lf 1335429)) (node (lf 127005338427527) (lf 16107044899) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625468941) (lf 113262583201856) (lf 59929625468941) (lf 59929625468941)) (node (lf 136904835915977) (lf 129755190755348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3260715) (lf 945857082723811384) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 123156241842260) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076821) (lf 864793395116638266) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194287) (lf 15570108511) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 3424599) (lf 127556637229126) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 7527172381168909221904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 8265042170506912530496) (lf 53332555817037) (lf 53332555817037)) (node (lf 1135043461982748852) (lf 945832893065166860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 121506840682637) (lf 3359103) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 8265060165114212745244) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1008923970718318676) (lf 1892581) (lf 1892581)) (node (lf 16846315707) (lf 14093533204) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 134151559610406) (lf 1409392645)) (node (lf 15772115115) (lf 112162266251331) (lf 15772115115) (lf 15772115115)) (node (lf 1062962225558880396) (lf 138551887888456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960491) (lf 882810542271004722) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797112474236461066) (lf 3391803) (lf 14093533244) (lf 9887797112474236461066)) (node (lf 65424633258023) (lf 1117015865977405536) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 1080969475765698624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 8117197971152999383048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039678521843716) (lf 3440993) (lf 14093582418) (lf 1243039678521843716)) (node (lf 1564855) (lf 95667980976156) (lf 1564855) (lf 1564855)) (node (lf 51132995575837) (lf 1135012667535818816) (lf 51132995575837) (lf 51132995575837)) (node (lf 9150697582724241866934) (lf 8707773006888699510796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826977) (lf 927831143100301328) (lf 1826977) (lf 1826977)) (node (lf 57730333745161) (lf 9150593952646429409308) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 9298276029010826690656) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672121417788) (lf 1099005860212703252) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 990885382684606506) (lf 4764917767)) (node (lf 11745452199) (lf 963877535123947578) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 14630469716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930661) (lf 13154115652) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3260741) (lf 108864805060676) (lf 1171471)) (node (lf 66524816023607) (lf 12080775184) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 113261777944654) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577896691) (lf 7305793433487435923464) (lf 16577896691) (lf 16577896691))) (node (node (lf 10738647176) (lf 3178861) (lf 1062964968028831826) (lf 10738647176)) (node (lf 1614019) (lf 7379481341585722294300) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520908) (lf 927851480038883400) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 113643749955258445950812216) (lf 294932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6510092321) (lf 89620667334684) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 12215287862) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099008067021611204) (lf 945860934235734024) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1056891) (lf 491556) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9740205138888510980100) (lf 3473695) (lf 101160975827000) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 927853686511222860) (lf 63225878470707) (lf 63225878470707)) (node (lf 981902380672499858) (lf 138554572243056) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177933) (lf 14966931530) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892968591) (lf 3359055) (lf 8117513256112264724548) (lf 13892968591)) (node (lf 1531963) (lf 837768496401563664) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 8855301946572114755638) (lf 121510733439179) (lf 121510733439179)) (node (lf 13724936103172250681428) (lf 76971719688204) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698111123) (lf 3277173) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 8043618171436002656284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106390194929471084095537184) (lf 1080976068271833164) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058410180968632) (lf 5906071572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1368227) (lf 12483584058) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 112162400469046) (lf 129207314768011) (lf 129207314768011)) (node (lf 15503777959) (lf 1044940126306500620) (lf 15503777959) (lf 15503777959)) (node (lf 2023663) (lf 13556596772) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 14764703780) (lf 155653)) (node (lf 1315106069256880132) (lf 13422362659) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755017) (lf 105014769303572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731907717) (lf 3227941) (lf 882806687940509752) (lf 9731907717)) (node (lf 102816619602099) (lf 1008918479804039244) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 864786791604420654) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 14094426194) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 3539279) (lf 1062957271447437380) (lf 10035172900632860393480)) (node (lf 67623924883483) (lf 963869285968166928) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139035) (lf 9150449853951027707962) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641320629) (lf 9395535884) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 8043645193033766928412) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958095008) (lf 8265123241897275113548) (lf 123709958095008) (lf 123709958095008)) (node (lf 8389615675) (lf 945863679390810132) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 17249018081) (lf 891803990382575654) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16643981379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 131954281152576) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 1564708) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3457327) (lf 13153894460) (lf 11476885643)) (node (lf 134152768102578) (lf 981902379597906006) (lf 134152768102578) (lf 134152768102578)) (node (lf 51132995510293) (lf 981886985428484154) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040714415) (lf 16376127604) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3293529) (lf 9003056051943247773766) (lf 12013723795)) (node (lf 1423172670715281436) (lf 918813494458548240) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 51133398294557) (lf 8265060184905422045248) (lf 51133398294557) (lf 51133398294557)) (node (lf 7986798647) (lf 7748515293456293724172) (lf 7986798647) (lf 7986798647))) (node (node (lf 120956816408716) (lf 3506559) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486466157489704943750) (lf 963856087936303132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 1135026961187029076) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 16375513108) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7453367404769078444074) (lf 4630814725)) (node (lf 1941675) (lf 117660831875158) (lf 1941675) (lf 1941675)) (node (lf 12322920488879339946054) (lf 123158993305676) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906726091) (lf 12348547128) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 3350935) (lf 16375513148) (lf 112710479093899)) (node (lf 135802102669491) (lf 1135039058432458864) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 981894682009878600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248952553) (lf 990866690986377224) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237127) (lf 3162467) (lf 14764703832) (lf 1237127)) (node (lf 11806492703664705601592) (lf 109961632350236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105181121531399715726917660) (lf 8855446067257749012544) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 66528440295513) (lf 129751768203276) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237135) (lf 1080953530431176720) (lf 1237135) (lf 1237135)) (node (lf 128106595147973) (lf 102266258800686) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1564767) (lf 7315693637) (lf 7315693637)) (node (lf 139105067180253) (lf 93464394285092) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 7305793456577180106802) (lf 13355786375)) (node (lf 16040452239) (lf 1135009371618508858) (lf 16040452239) (lf 16040452239)) (node (lf 63228026200147) (lf 123159664394326) (lf 63228026200147) (lf 63228026200147)) (node (lf 13429788193594314408012) (lf 990899682979577924) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3154239499) (lf 3260743) (lf 909834882774548548) (lf 3154239499)) (node (lf 106115288719541) (lf 112159850332176) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498068) (lf 119858847760468) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880243) (lf 9127526408) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 3342701) (lf 1062970465587003480) (lf 1269787)) (node (lf 46734412161093) (lf 900818891990171676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232406172) (lf 8265105225299742343240) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 136905775554745) (lf 11140382740) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 1008913529384468508) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 13825900622) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274535) (lf 860285394758287372) (lf 7047274535) (lf 7047274535)) (node (lf 974959) (lf 13153894436) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155659) (lf 8658067521) (lf 115454627168292) (lf 155659)) (node (lf 30239724199943) (lf 13691543628) (lf 30239724199943) (lf 30239724199943)) (node (lf 42336231399437) (lf 12482936890) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044900) (lf 122608700391444) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 3162407) (lf 111063023042616) (lf 1138699)) (node (lf 133603213615283) (lf 113262784577614) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045651) (lf 9150485876150976970798) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584210991) (lf 1564760) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971768328) (lf 3277139) (lf 9003002007648207601732) (lf 1224996691971768328)) (node (lf 138001260109995) (lf 819734302656217104) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 1008908577555513402) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641205941) (lf 91268860657676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 900805693018800156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 963883575726997582) (lf 843877) (lf 843877)) (node (lf 8255266875) (lf 1062957271447273492) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 107763280150566) (lf 1597587)) (node (lf 10994736881380318601250) (lf 918841538044854318) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793849485) (lf 113263120072776) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621465800) (lf 12819152934) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1155085) (lf 3227955) (lf 1062957271447273532) (lf 1155085)) (node (lf 1499191) (lf 1117010368419266646) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 900825490670551104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186217) (lf 1098993770618060882) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161436819) (lf 3178845) (lf 129755928952906) (lf 14161436819)) (node (lf 1564735) (lf 1008885487811330064) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 8265069192104676802624) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712130775) (lf 7453376395475658784780) (lf 16712130775) (lf 16712130775))) (node (node (lf 221199) (lf 734172510832263184) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 1116978477548601372) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1117024657037197396) (lf 1990891) (lf 1990891)) (node (lf 68727329366109) (lf 1062964968028782612) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 107761535877253) (lf 3227913) (lf 111062083518506) (lf 107761535877253)) (node (lf 1433647) (lf 138550546030716) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 13825114190) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 1564732) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479126669) (lf 3473729) (lf 120952453791804) (lf 112710479126669)) (node (lf 135801968418983) (lf 7379400270195359711248) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 927853685504589900) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679251) (lf 9127100424) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3342691) (lf 127558113624156) (lf 14429642899)) (node (lf 12953526433) (lf 117658213859356) (lf 12953526433) (lf 12953526433)) (node (lf 139103053766861) (lf 9298239982621621616704) (lf 139103053766861) (lf 139103053766861)) (node (lf 66528306077785) (lf 1044912086343942156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191210140627507527822) (lf 98966986522652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556839325892) (lf 113261375242286) (lf 127556839325892) (lf 127556839325892)) (node (lf 6778560549) (lf 860280996443275272) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527069) (lf 101159096746020) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 8707746006181656166450) (lf 13355901063)) (node (lf 1433745) (lf 1080969474624847936) (lf 1433745) (lf 1433745)) (node (lf 102158438002440724053245970) (lf 123159932829786) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177963) (lf 1098986074036666436) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3162443) (lf 115461874925636) (lf 9731956871)) (node (lf 136902151184567) (lf 119856431841296) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 981902378591273046) (lf 51133398278219) (lf 51133398278219)) (node (lf 9224480056519836713138) (lf 134149546344456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107127819) (lf 3457393) (lf 1099008059235991640) (lf 6107127819)) (node (lf 97926681115943859833552900) (lf 963869286773473308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 9298167929425630068808) (lf 778319) (lf 778319)) (node (lf 136905641238713) (lf 12348489748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 11677319203) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 15033860192) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 9395757068) (lf 16577798375) (lf 16577798375)) (node (lf 2105583) (lf 1044942872669356068) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 127550328864804) (lf 1106053)) (node (lf 10847144912192639614982) (lf 14631067738) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468997) (lf 138550948364346) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282196226605860028488) (lf 1826836) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885902347) (lf 3162411) (lf 127555697705016) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 117660831105108) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158293) (lf 9150593962542034059310) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194347) (lf 14764728412) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3424597) (lf 8707773038774536716358) (lf 10805715085)) (node (lf 1126004372998078634) (lf 7379562399781945344016) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135043461982863540) (lf 882782497342455820) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 9298059818845317169180) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 8265123242996786741326) (lf 942183) (lf 942183)) (node (lf 16980599003) (lf 13556596756) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 120957419880486) (lf 1409359877)) (node (lf 11745452171) (lf 105565197197376) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255283307) (lf 12819185706) (lf 8255283307) (lf 8255283307))) (node (node (lf 42332338626565) (lf 3277113) (lf 13556596796) (lf 42332338626565)) (node (lf 65424767508519) (lf 1080987066810892384) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 963875885453852736) (lf 48934106587207) (lf 48934106587207)) (node (lf 1657395039200723052) (lf 630578718649188360) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1243039678521843730) (lf 3318163) (lf 1062960569982320714) (lf 1243039678521843730)) (node (lf 516143) (lf 9298122862643030704144) (lf 516143) (lf 516143)) (node (lf 53332555702301) (lf 1008911876090396736) (lf 53332555702301) (lf 53332555702301)) (node (lf 16577781975) (lf 7748542315054057996300) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 864780748316999696) (lf 1319063) (lf 1319063)) (node (lf 57730333745221) (lf 9150548916650155622428) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 9298167939321234718810) (lf 1990819) (lf 1990819)) (node (lf 114852675792889672658419804) (lf 129749620555796) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 127554758180906) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 918841538850160698) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 136353267253326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941613) (lf 909834889686761540) (lf 1941613) (lf 1941613))) (node (node (lf 13758472325) (lf 3178821) (lf 1098999263142838332) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 9150287701274697891856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1008918478797406284) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332403) (lf 9127297032) (lf 8255332403) (lf 8255332403))) (node (node (lf 12416376969) (lf 3260777) (lf 134155988795496) (lf 12416376969)) (node (lf 581699) (lf 136349911810076) (lf 581699) (lf 581699)) (node (lf 123709890863261) (lf 8265060189303468556360) (lf 123709890863261) (lf 123709890863261)) (node (lf 66527500640313) (lf 9003056020057410568204) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830173) (lf 918823944650850332) (lf 6509830173) (lf 6509830173)) (node (lf 127556839325832) (lf 131953073193006) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443613413) (lf 909832137216704520) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606910172) (lf 1098979471933243428) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 40133315338247) (lf 3490077) (lf 945853784188928050) (lf 40133315338247)) (node (lf 1974417) (lf 963880284506996808) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 136354475212896) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175177957) (lf 14966898758) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3342667) (lf 129755526299716) (lf 13892706443)) (node (lf 16711622837) (lf 138548129792016) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 1135026964945403994) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306045013) (lf 882782497342128140) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12550643867) (lf 3424627) (lf 12550643867) (lf 12550643867)) (node (lf 125907840311429) (lf 1135006072613863452) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827023) (lf 963882476215369804) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284664) (lf 107756703416340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 319523) (lf 1474723) (lf 319523) (lf 319523)) (node (lf 129206375243915) (lf 102266795671606) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040911015) (lf 945860934504169484) (lf 16040911015) (lf 16040911015)) (node (lf 2056431) (lf 13288128548) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597573) (lf 17249050865) (lf 1099005860212703268) (lf 1597573)) (node (lf 819750800901554310) (lf 16107462768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285601153092) (lf 12885590080) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136905372803301) (lf 134153237331988) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3309867) (lf 9002956965054864048184) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 123158389325908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 900822192135667770) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943823) (lf 15571083368) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3473751) (lf 129755660517446) (lf 3422724115)) (node (lf 35738222026781) (lf 900799095949033488) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 8855337980866691924032) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 76971720015884) (lf 2023543) (lf 2023543))) (node (node (lf 87971467575436) (lf 3383707) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486466157489772093634) (lf 9298077833243826683932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 1080981565829988436) (lf 1925349) (lf 1925349)) (node (lf 16846250203) (lf 720916) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 101166478721066) (lf 2483134469)) (node (lf 15771984011) (lf 112163273736268) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464460) (lf 113263388508236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255266859) (lf 909832140035276850) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887797112474035109892) (lf 3506491) (lf 720956) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 1135030262339436640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 918844287226576968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194349) (lf 74769206771720) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 3473761) (lf 120960372670546) (lf 1237015)) (node (lf 1564847) (lf 12080873500) (lf 1564847) (lf 1564847)) (node (lf 68725718556701) (lf 8265105220901695832128) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 115458116829196) (lf 2039929) (lf 2039929))) (node (node (lf 1269911) (lf 107212048072720) (lf 1269911) (lf 1269911)) (node (lf 12101532535098123534404) (lf 9298167905236374257692) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852597349) (lf 9298276037806919712880) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 91263491948580) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 101167015591986) (lf 4765048839)) (node (lf 11745452175) (lf 981886984287633466) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 15033172052) (lf 1728595) (lf 1728595)) (node (lf 68727060930637) (lf 14966882372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973579) (lf 3293509) (lf 891820484265033796) (lf 1140973579)) (node (lf 171528109367350) (lf 100065222246416) (lf 171528109367350) (lf 171528109367350)) (node (lf 66526426865737) (lf 981897980544761934) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341846) (lf 3195245) (lf 1098993765584666706) (lf 12349341846)) (node (lf 1630403) (lf 8264925057125391384604) (lf 1630403) (lf 1630403)) (node (lf 1008927827197264028) (lf 981894675970031688) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 113643491687329514818043960) (lf 115454224138260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319069) (lf 107212853379100) (lf 1319069) (lf 1319069)) (node (lf 58829979623499) (lf 12483723322) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 1044940126038065160) (lf 1892455) (lf 1892455)) (node (lf 1056887) (lf 5906071588) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1188989884648439812) (lf 3490079) (lf 1044936275599523896) (lf 1188989884648439812)) (node (lf 63225878437907) (lf 112161125466188) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 138555109113976) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980484325) (lf 945866985240674378) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 3408207) (lf 8707809066472044118084) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 864790094165835792) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 9298023804341949300790) (lf 138003542139091) (lf 138003542139091)) (node (lf 13724918087124272316500) (lf 1062926485121302540) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 3309941) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 8264979100320919928860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450695200) (lf 1117004865827668044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056315) (lf 120952453562388) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 12885426211) (lf 1400995) (lf 1400995)) (node (lf 8634058124478226456770) (lf 113261912113206) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9076870068535266164902) (lf 1062954524816015372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2023615) (lf 111056580591652) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 286725) (lf 8658067577) (lf 15570108452) (lf 286725)) (node (lf 1315106069256880132) (lf 13423108168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679437) (lf 105565599039546) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 105015306240020) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004101) (lf 3260709) (lf 8117450199120411656248) (lf 13490004101)) (node (lf 100617462112403) (lf 1080976073842098252) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610195) (lf 8265006131814288850990) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584211051) (lf 14093639762) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224988445433233416) (lf 3162451) (lf 1098986069003272260) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 1008905282241953808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 9298059835337991585850) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664576181) (lf 76971719819276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537051025429) (lf 3449251) (lf 33537051025429) (lf 33537051025429)) (node (lf 47833655336967) (lf 8265006121918684200988) (lf 47833655336967) (lf 47833655336967)) (node (lf 1153045214564941984) (lf 9298140910026889052236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8255332443) (lf 107758045659156) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1204363) (lf 17249018049) (lf 909818389160493094) (lf 1204363)) (node (lf 1400875) (lf 16912449571) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 136352327729216) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465828) (lf 778276) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624369291) (lf 3506479) (lf 945863679390810172) (lf 13624369291)) (node (lf 134152768102578) (lf 1008923975214694486) (lf 134152768102578) (lf 134152768102578)) (node (lf 64327672045589) (lf 1008908583192756282) (lf 64327672045589) (lf 64327672045589)) (node (lf 8855513644349823500462) (lf 16375513183) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3359067) (lf 13556711498) (lf 14161207443)) (node (lf 1423205656265465914) (lf 7896125277042280857616) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718605901) (lf 8855355995265201438784) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986667575) (lf 882782498684698636) (lf 7986667575) (lf 7986667575))) (node (node (lf 120957017759884) (lf 3539327) (lf 120957017759884) (lf 120957017759884)) (node (lf 1646665) (lf 981870486714220572) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1080987063388209236) (lf 1990887) (lf 1990887)) (node (lf 68727732084845) (lf 115454627168276) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 107763548586026) (lf 9463472261)) (node (lf 15906201741) (lf 123157383241824) (lf 15906201741) (lf 15906201741)) (node (lf 12322920488879339945998) (lf 131955086458956) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 12819300408) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472331) (lf 3375425) (lf 115454627168316) (lf 13758472331)) (node (lf 101717107859607) (lf 1135043458626453624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1008916279774150728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731837160) (lf 1062924286098046984) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1499287) (lf 3195235) (lf 15570108504) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 112160655638556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977997) (lf 9150593972437638709312) (lf 123709890977997) (lf 123709890977997)) (node (lf 66528440295481) (lf 134149814779916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1564823) (lf 10469269532) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 105564793733166) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 860264503768612872) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 97860561813540) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 107764085456946) (lf 11208351879)) (node (lf 96218744414351) (lf 918839888039215168) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026183699) (lf 131955757547606) (lf 63228026183699) (lf 63228026183699)) (node (lf 13429788191944845590604) (lf 1044942878508122180) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154239495) (lf 3342663) (lf 8117477227315245695044) (lf 3154239495)) (node (lf 12416639157) (lf 113259361976336) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601495457864) (lf 123157382692948) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846315731) (lf 120955406614536) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 3285391) (lf 1098999263142838360) (lf 3959660571)) (node (lf 97926090784102505085681668) (lf 918833290499686428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 8265123239698251857992) (lf 794719) (lf 794719)) (node (lf 136905775456441) (lf 11408850964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1581217) (lf 1080953531236483100) (lf 1581217) (lf 1581217)) (node (lf 99739700883462732043010058) (lf 1474644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798631) (lf 882810539720867852) (lf 7986798631) (lf 7986798631)) (node (lf 115457138689183988937637950) (lf 945863679390810148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 548875) (lf 8658034801) (lf 990907372917112868) (lf 548875)) (node (lf 56628540203047) (lf 13825761358) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625469003) (lf 123157785346106) (lf 59929625469003) (lf 59929625469003)) (node (lf 13282160193960349040712) (lf 111063492804628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885787659) (lf 3211559) (lf 115461069619256) (lf 2885787659)) (node (lf 102816619585683) (lf 963883583041880142) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 9298059828740921819182) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449960495) (lf 778328) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956877) (lf 3293523) (lf 8707908145663846449220) (lf 9731956877)) (node (lf 138001260109979) (lf 837748701165731856) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 1116994970223018042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664461493) (lf 93467883945996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51131384569877) (lf 3375485) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 8043681221830785957916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 981897974504915022) (lf 876645) (lf 876645)) (node (lf 8255135803) (lf 1098986069003108372) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 9482761497348356702400) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 107214061338670) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871693) (lf 13422461000) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621449416) (lf 14966636582) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 15944059559947) (lf 3277107) (lf 1098986069003108412) (lf 15944059559947)) (node (lf 31339772796951) (lf 1135024766928781398) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632852) (lf 918839889180065856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132323242088) (lf 1099005865245966440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 945853788618670227) (lf 3195229) (lf 134153975529546) (lf 945853788618670227)) (node (lf 532543) (lf 1080943082922999824) (lf 532543) (lf 532543)) (node (lf 68725987057749) (lf 8855365002464456196160) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130743) (lf 108861046964236) (lf 16712130743) (lf 16712130743))) (node (node (lf 188431) (lf 10939924496) (lf 188431) (lf 188431)) (node (lf 57730333745223) (lf 1134992876326518812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 1135043453861691476) (lf 1925315) (lf 1925315)) (node (lf 68727329366077) (lf 1098993765584617492) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3293449) (lf 8117477213021594533930) (lf 1105927)) (node (lf 25841409253391) (lf 918841538581725238) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 117661569302606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 778300) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758505101) (lf 3506497) (lf 127550328864828) (lf 13758505101)) (node (lf 7010591510958326464662) (lf 702640712344371216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 112162266316876) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852679219) (lf 91268592222216) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3178857) (lf 129757136912476) (lf 12282159239)) (node (lf 17248559289) (lf 119857237147676) (lf 17248559289) (lf 17248559289)) (node (lf 121510733389981) (lf 9298276011418640646208) (lf 121510733389981) (lf 121510733389981)) (node (lf 66528306077753) (lf 1062926485121859596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1318945) (lf 837759151358033948) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 11677630510) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906709733) (lf 105012487749640) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131228) (lf 12348489764) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 11946098738) (lf 13356032135)) (node (lf 1974447) (lf 1135012670153392192) (lf 1974447) (lf 1974447)) (node (lf 102158438020455122562727954) (lf 131956025983066) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484331) (lf 1099000917779185732) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 3244363) (lf 13154058308) (lf 11745239183)) (node (lf 16711622839) (lf 123154966773776) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 1008923976355545174) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007157) (lf 990866690986934280) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 3482023) (lf 9003056064037875679324) (lf 6107389979)) (node (lf 125907840344261) (lf 981883685282988060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 9150666034429723279432) (lf 1843423) (lf 1843423)) (node (lf 141303956185273) (lf 945857082320945172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15101075617) (lf 11678277678) (lf 15101075617) (lf 15101075617)) (node (lf 129206509478091) (lf 16107602032) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257863) (lf 12818939916) (lf 15638257863) (lf 15638257863)) (node (lf 2105567) (lf 1062957271447273508) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138821) (lf 8657969217) (lf 134148203937828) (lf 1138821)) (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 109964048269376) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803303) (lf 115461539381268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033517067) (lf 3195179) (lf 129754720993336) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 119857706909780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076869) (lf 837769598329110582) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194343) (lf 14967079004) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3359063) (lf 13288276038) (lf 720655664502898824)) (node (lf 1126004372998078618) (lf 864770298930003984) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 9298276008120105762874) (lf 1810525) (lf 1810525)) (node (lf 1117027414004498612) (lf 891789696731414540) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 85837127663781805736280076) (lf 3506557) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 918820091528314908) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 9150593980134220103758) (lf 942187) (lf 942187)) (node (lf 16980598971) (lf 945866977925742612) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 127554489745446) (lf 2483101701)) (node (lf 15772016811) (lf 112162266251299) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464516) (lf 131954818023496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742795) (lf 11409285162) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 3326265) (lf 945866977925742652) (lf 42333143965709)) (node (lf 65424767508503) (lf 1080987068958376032) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 981890283963367488) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657395039200723048) (lf 7231754255613330292744) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1243039678052057092) (lf 3375457) (lf 1098989367538155594) (lf 1243039678052057092)) (node (lf 1581247) (lf 9150566924451595370512) (lf 1581247) (lf 1581247)) (node (lf 68725987057693) (lf 1080969471202066496) (lf 68725987057693) (lf 68725987057693)) (node (lf 16577781943) (lf 909804096448970764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 918823943845543952) (lf 1319055) (lf 1319055)) (node (lf 48933166948361) (lf 8265123215508996046876) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 9150666047623862812768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672658419772) (lf 1044956066809085972) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 129753781469226) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 927843788759089210) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 138552290541646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930667) (lf 13153894463) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758603405) (lf 3195205) (lf 1099005860212703292) (lf 13758603405)) (node (lf 9076653868811560468630) (lf 9297861653864642740240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 1080976072835465292) (lf 66526426882121) (lf 66526426882121)) (node (lf 7718199347) (lf 990866690986704904) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416458889) (lf 3309929) (lf 134156257230956) (lf 12416458889)) (node (lf 614467) (lf 138548935098396) (lf 614467) (lf 614467)) (node (lf 139103322218653) (lf 8855355999663247949896) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943320) (lf 4026826772) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362346513) (lf 918841536836894748) (lf 4362346513) (lf 4362346513)) (node (lf 127556839309448) (lf 136351119769646) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676933) (lf 12818907144) (lf 15906676933) (lf 15906676933)) (node (lf 1139548161054703836) (lf 107756703416356) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 40133315338245) (lf 3522845) (lf 990889780731117618) (lf 40133315338245)) (node (lf 131954281660560) (lf 1008916280780783688) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361344659) (lf 138553498501216) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104396091597) (lf 13557555274) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222791) (lf 3391821) (lf 134153572876356) (lf 11745222791)) (node (lf 16711688377) (lf 7379481334988652527632) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 1080987067951743072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434676557187077582389332) (lf 909804095509004300) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 3178869) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878649893058) (lf 7379535384781250838556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843297) (lf 981896874993287244) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 491540) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 352291) (lf 1474627) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 105565330604086) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 105012756414476) (lf 16577781959) (lf 16577781959)) (node (lf 2056415) (lf 1044943972181000228) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 1099008059235991588) (lf 1138823)) (node (lf 1035927981531652258) (lf 16107044931) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249052438445024641036) (lf 117660629778496) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789388489) (lf 134155384815636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3359023) (lf 8560280143281303289912) (lf 13624254603)) (node (lf 134702591025331) (lf 131954482479188) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 918836590645182522) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 15839256684) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3178841) (lf 8560235114981610897478) (lf 5570207763)) (node (lf 68723839311931) (lf 8265042144118633463824) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 9150485886046581620800) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147479) (lf 7305793435686459179020) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084556) (lf 3408255) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7896134315035445444742) (lf 927827290783072284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 1117010363385823316) (lf 1990885) (lf 1990885)) (node (lf 16846250171) (lf 14764703764) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 882798990016872490) (lf 4630618117)) (node (lf 102816082649227) (lf 12080283683) (lf 102816082649227) (lf 102816082649227)) (node (lf 8707854107422429315212) (lf 13690896460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7181262891) (lf 12819251250) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797112474236461060) (lf 3522875) (lf 14764703804) (lf 9887797112474236461060)) (node (lf 93696104730989123407757334) (lf 1135030264486920288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 927851486481334344) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194345) (lf 74770817384456) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691175955) (lf 3490145) (lf 127557442535506) (lf 3691175955)) (node (lf 1581121) (lf 100066027552796) (lf 1581121) (lf 1581121)) (node (lf 68725718491165) (lf 8265123235300205346880) (lf 68725718491165) (lf 68725718491165)) (node (lf 66528440393833) (lf 9395961868) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269903) (lf 963877532305375248) (lf 1269903) (lf 1269903)) (node (lf 12101460469257547055112) (lf 9298275991627431346204) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047258181) (lf 105012756471820) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792886373586534460) (lf 11140382756) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 909824986230259762) (lf 9597689991)) (node (lf 16040452267) (lf 1008908582051905594) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 16107044948) (lf 50033618231379) (lf 50033618231379)) (node (lf 68726792429645) (lf 945863686705791044) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140973575) (lf 3342661) (lf 8707755023276515573828) (lf 1140973575)) (node (lf 1405189058732695606) (lf 102264245534736) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526963769417) (lf 1008919578309034062) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 12349259912) (lf 3244397) (lf 8560280157574954451026) (lf 12349259912)) (node (lf 1663171) (lf 819754098697355292) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 1008916274136907848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445145505848) (lf 5905874964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805813393) (lf 963877533110681628) (lf 10805813393) (lf 10805813393)) (node (lf 50032947060747) (lf 12886376512) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449944167) (lf 1098983321566609416) (lf 7449944167) (lf 7449944167)) (node (lf 1056879) (lf 120952453562404) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1188989885118226436) (lf 3522847) (lf 1098979471933276216) (lf 1188989885118226436)) (node (lf 11289668611578869858322) (lf 112163272949836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1089990970752647314) (lf 864790096179101742) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 15906676941) (lf 990902981514461258) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 3440975) (lf 9002956971651933814852) (lf 1187857)) (node (lf 67624059232299) (lf 900818891184865296) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439131) (lf 1080963973643927606) (lf 121510733439131) (lf 121510733439131)) (node (lf 13724936101522781798484) (lf 76969840771084) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698111115) (lf 3342709) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 9150422815860589019164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12987084341976450662432) (lf 1135019264605585484) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389615731) (lf 134148203708436) (lf 8389615731) (lf 8389615731))) (node (node (lf 1466531) (lf 12886237248) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 12214501430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1062972117002059788) (lf 1908841) (lf 1908841)) (node (lf 1958111) (lf 1062960569982205988) (lf 1958111) (lf 1958111)))))))
set_option maxRecDepth 524288 in
private def p39874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a422f84f2a5570d7c32885b68b0f15bc0f4881f0b0d473602591cc862f0ce418b52a988fe11e40a684c886ff10941bf52a7a5324a960ee81bd03414a8e94d929e847f0a74017823f254305f418c529f80c6088a94ec5710ae611e294dc5f90bea200a140c1f905014a660ee81589a1f2eb4687831d1a714a5e3cb8316a01f403c7ae848b1ec1403e2528493201d47fe40e91fe86a320841a8529586c211f2949c5e300ae1844948c07d251f255c427c935109d4a360a382d4a51707ec2f8821ea34b0cdc0f38350913f469444f484381c209622f3c5e70da20aec2cc82151086253218cc33906314a2619c879706314a1e0ba81a2a24316fc30850dd83ee023c1154f538c7218fc8744f3b8d461a7c2db4f39896a139a1b3c35306cd3cae0fb808f0461162e414858a9e533ca488183b321b93ca61dc83ad22413c867908f2b1e52102c7a94f2b9e423ce42048f2a9e73103c790cf3b1e72105479052858fe61fa43bc528390121ee2940c149098d442e208840d221549fe01f9276a4fb06cc0de815aa4f70ce436e86e1062949e60fb8097046149de2e2836c91bb24d446e5275836606f40b05273823e010424a91c924e3470409b526f926a21b2936c6c50d7e200a935c8df10df231443752038b4a169c3d1493f90320c741988937127e26744a088b9119e480c8b9827905b20a92423c5fb108d49a63fc87f5043609a2933c4db0af5252619b882d03de0d4244cc82d0b11224641087d490c3076440a85670d1a0cd407082fb126e24f44ce896f10f2227c4cd886112da499412c810902161ad435b82270bca015404780330c7216ec118889d113224d44c0883d129222440098599042a04fc39181b10fce05943be8318a4cb1a3419a80e104ad498e4068346a4c3159c40a857ca4bf0da432e860ea4bb170c92dc037040949662e187af0ccd495e44a8880a4ab1b3c250811d026e0a044558866a4a748ac40d8802a49720b492552518ece1dbc401524f84d2028c07d8400a49b025c11748ab931622aa925c56f03de162a924c1e5248f03c408b416382c643d42e4915682c7170c2e290f682bf057c0da8162857b0ccc15e5205865e4812110c1fb00de098c11052458582211a921d0ef082a4512148c02f230e0a441695241a1de106479f523f813e0ffa6c7c4731b1d48f62b99189005e05c40e6523b918e48e64ce889ea46f06e40e58116a46b159c2be8193246724e4439c99310e548c60f3922f82920582916d1a511f548ae3c987910b6d48a632486a6a44f07ec1105225813e1002423c1fb108d485e91190f5242e4382911d223081a102c7a25223a25a10647995221866e0d4290fc5d10eda189a90ec1ad0211486e3ca85510fa948660b484f6a42f104c2058f2288af15d407d8456a42b027c20152138aa21f5a908cedd1dd6106475c520fa41e43d420b8f44a41f105420d8f22a41b3d048a7841921e1482e2b381db240a15f4904c8cf240f250449f520583b60d2a901c78f02de0c1a900c3390f3e47fe34a8802a3fb15c419c87a1100547ee375812d0531069e36d85b70e561c5a0d2c1a50366069a8f4c59923d2199a8fcc4a9023a04e2103c5c1040d47de2f4805d071d47d605285ab0b5216941208179005d01ee102807b23e7220c425c98d109547c602b807c8ef71e5c40147778ef61fac3bb51ef903a1f3a8f6c95f110947ae41988d4a3d3256c4c58944840707cc10151e783e600f410451e58c6e198a8f1c6390cc547863d78664a3bf07740ae51dd86d2199c8edc8d912bf26044af51d98f5e1bfa8ebc73902a60b4a476c8ed131623528eac01f002e022a8e9c8ed131622028e8c5c9008612a41b651cf8b66167c8e6c43306fd472e24a811f027147262e58208a38f1ce40a984c6a38b0d64366811f08dd470e09c91c1910e21ae4b3886aa37f23b44c58852a37b1d8c3b48802a377012c1bd51b98f2a14428dbc56f0b1546ce1af91b28cd317c4163806b04451996334858f0cc946d631b840f0ccd46ce32880a9080146c63cf8314a35f16dc35386dd100546b62c9860e88af1a9422b47d98aea1a9422d437986b60de23ebc7d70fd21f628d5c14705ce05628d4c57508ad224e8c281cc9087210c44951a78fce1adc4cd91a5933a25a28d1c98b11d923861ad837e906720cc470519586b646528d0c037006a3d6a44ac98b1129001e00380030c7208ba822c149039922de42188b6921b18e431b9044907720ec486519f8bc60e328cec43106fd25463088837906e254237bc6110b2a1bda457c83b115d466e1218fc2a3330d6c1be51978cce23b44c5895a911f263444751958bb20dfa479c03700663c1241fc83f11e5225e447898d112d464e407875a911b262c44648ad915a46464c08898a31f04348c6c93d231725bc4305189829a05440175187829e052c0175185828a050c01751838f2a05dc288518181c2042a423c06f04450d261978348908b1a3440a856901c207642be8937127a211c422892710c225b427b810908261ad238dc0a104ba090238ac71b0b3e1c528bfc1b7037e068a102c1f3040945f63f887e904720c628bdc7f10fd205d418b5175809645d28bcc485092e3ea28bbd17722f200cc01b8ef2a2f345dc75e803d1d6145de01a803b00823aca8b2d1771e9e105c8b25177883210547a5517588520dfa8b9c1db068d) (q (ReplayFast.packedGroup 6 0x493619d928c8bcf07d42f3523587664a4a90cc1fb254507e60fc9254a41b075491a520b86be493a03dc03700f547fe26d92c4a3f34b9495f51c98ad24ab28cfc81124cd46062e591d8a2e70cbc905510ba41e48324d3c339260926962b892d6934715a496849a18826442a4cfc41924fd26763c991fe86ff0d7c1bf4843866a210a44cc56f1131264e1979262932307cc939498d86a649da4c5c63f2499261e2b4921893030d548cf496f808247224a0c5cb0409081e0f98206926b010c8fc427f83f209fa100c1f304010d2e197834a84af0cd412b422d83ee08b2118c1f7046108be0fb822e9257075c8c0457d8ace15f21c4c35507110e3e1aa838e857f0ccc15f421583ea0852108c1f50421084e0fa821284b30cd412c4253866a094a1f4c35707d1095619a8254845707dc115428383f20a0a469c32f22e50d1e1978346868b0cbc1a24343865e0d0a1b4c35306d10db61a9836c88db0d64236438b86aa0e2a1c6c355071911a61ac846888d70d6423544f38ad213ca27bc56909ed111e2b6844689e315a4278487991a621e2468c8d311a122fe46988be9153234c454486591a621920d8c941036121d64a0887491f3250447c49039282240a462c9411255218e4a0886280272314009488b918a222a42cc8c510b121464628850907b24d441e4925926a249242bc93510ad243e49a890e92db25bc4b6490192de2402475c96f11d522964b788a48db3261c36c4915930e245248dc987123523a64c388e892f7264c4c84929932624a2489c993122523de4c988f69177264c45d4947933a251a420c99d1081249e4ce8926922f267448b48fb933a23ea45cc99d1171259e4b3897a9267259c499492392ce248a461c967118522d64b388b49263260449848ef930223ba460c981118121564c088549243263449048b3931a22ca4a2c98b128920c64c58830920f262c48347e793461f9a4cdc9a70fcd25d64cf87e6929b26943f3494b93421f9a4a3c99b0fcd1b664ba86d88b33251c2cc4945928a166243fc94d0b3121f64a58598836321f40d8487b90f606c243cc87f0361210643c81b080272104009483d907a004a41cc839002520d641a8012906320c4009420983e6170c104430786620c1a184c331061113e62b484f889eb15a427a44b98ad612e225dc56b097512f62b584bc889715b422544458ada1112224c56d08910f9e1ab83e687d70d5c1f543e586ae0f92237c35908dd15ee2b3857a8af3159c2bc5179893e45e28cec35b23394bd62b892f4a5d3076c974500f8672403a1bec35b06f946e62b891b88b1715bc2c54351866e0d4294fc1fb253d47361ad91cca50315cc94052ab83fa4aaa94bc339252d469617891a4a48b17ec922527983b24982902c819240949a631f927881ef03dc934523f86be48fa90ac35f242947461a991d0a61f171c8f3522586be48928fbc35523ed473e02591cea3770d6c8dd51b1867246c28c1c551230509a619e826888b715d422d517586be45d21bdc35b06f514362b8850c86ef0d6c1bb440586be10121ffc35f07fd0ff61af83fc88ab15d422a44538aea114a22cc57508b10b4619d82d085ab0cec16a42d786760b5a23cc36108f10c6e19c831a862b0ce418a431386720c4a111c1fb0445087e0fd821e844b07ec112471b83fa1c6a14ac1ff05290a660ff829889030d84240447b86c211ea10ec1fb04390e8e1ae83a2899715cc26544c98ae61322263c573098d0b3e19d82ce85a70cec169429d83fe0a7214bc1ff052d0a6e0ff829a848307f412043a586ba0e921d0c35d07410e761ae839c873f0d741cf440186be1002201c35f080511fe1b0847e898715cc26144c58ae6131228ac5710a2914462b885108a1f15c428745138ae2144a2c2c56f0b09160e2b785828b1315bc2c452f186ba4bc2975c2ef25d54a761b0929ca38f15cc8e351fb83fe47ea8ebc33b23ad19a60fd8668a61b1744389530b80ce489a110c5fb04414c26935836aa60f169c38948b1930e22c2982c23306254c0e0ba819ca6031bf41b592ff91ba25f297ec11d257121b649a886d02754bee0ce81770ab54be6937897ca33b175c8ce52f78cd619cc2db52f582fe46e2979c06300de0f4a978c06f0bf60e92977c1ff0f2e1e4414e489383ca03040878892a5db03dc079802e86d70d4c1b552eb86761cbc0a382d2a5d3159c40c857aa2fb05f48be52e5a5ca121c250849d1f094b9e18e92e0a5cb4b9424a84911f0d4b967d384a921f14b8e3ca85510fa511f61b0847ca5c314c495752df82924aca96ec1d3063a4b6e0b38194a5b3125487d52d782fe03ac0e652d58b9e18aa969c1d51286065443bc8d310ed4abe0ed92aea5a305bc3c7845f09e9403e3cb83149fd7403c7f38f59091e3faa69ec4db09a234f22bfc5670afd4b3e26d84d118c90df6024837ca59b17c431552cb83b24b0a964c6970d2a16da963c33b028e0b3a962c1d50a624b0e2b3881124ce1d5c762c93b130b261c4c24ebb8196069275aceb51d76063c0c88eb09d773b140c58ebaa58317c43134eb59d7e3ad40c68ed6a57f3e3c883848921fd4af67dc910d0926458295dc7eb0fe61f3a95cc353008604dc935836a88fb1bac23e52b782e6030c0ce52b5903a19e43e852b38ae61cd41cb84c8a56307a40ae447d825a11f2957c567103215ec9048348a55b) (ReplayFast.packedGroup 6 0x172ca5ac07d296747cc10254b183021e84288531b90164c6aa57c8250ee903ae07580ed005d4cee412933aa95b05cc0b894ab810a020401754a9a6ae0d2aa53c1670f0a0c1a44cc553294d07be0f78898a94f207ca52c6810fa9528e39b82d6a943202c28e857ca93f146c1ed9128a93b07b48db549b9032525aa4cc1d9281d525e0ec857ea92b14dc0cb53958a7e4e52a49c88b10fd524629b8c62a91f17341b5539586424e52a46d187005e0a1c169548b85160c5aa44c721057d521e3058c729df7063c0c88efaa90b054c26551398e3e1d6a873cf211342439c20c9138a90704ac09381cca90344d47a7840d220951fe29985350a362ee28b2d165220151f629985350a5a2ebaa3dc2f102b151e63c18523250551de40687830a4e4f12a3ac33902ea0732a10c0f90d325082a39c175063151c6352946f81f611629b3c0f526cd0af60a082bca8db0c24a35c8bb119148ee91d8256a6a7076c9a954698f1e4e4aa04c175252d4fde0e88809016e5022317c94727ed18b6316859b0c5d48760e8886310ea48729e7c0b7279d519e07193cf83a24f3ca32d18d0211518e0ba93fca8c308cc18c487b90f60422a2fc5d50e25517602a8214a8b707549e754598f061eeaa2bc44728ab240449e545381ae0672a28c1530991513e0a484c8a63715ec98d87b8a89b0d841af850ea88705d40d042bd8e4e0af29dfc3ed288523fe9df88fea897050439392caa8930a6c169544782f60732a22c07302154cb6996810aa8871fa43f68513037e46a2a20c877032d228645d88a0a72b059c3c29395032d4b5e02a85e525ad50fe0a49292a87b05a427a543b837e144a41fc449088e178c41f83eaa87305ac1835437906e235aa1ac7f90fa94f2e0f193caa7cb0ce49f25433a1a63dec25490a8a86301241bc542f8cf21b1a9b7c79526dd50b64148582a857051c0ae542983020c5aa13c81f262950962ce85ad0e2d0a3e11c828ea847246c49d5421872a1162a0fc5d10e2d5076113824aa83705dca0a5419925224e2a0bc1e30aaa4f2aa0ac1dd0345504e1a48197282321d4467536d903e4db2a07c0e302115036119824aa8171aa413b53b3a7660daaa04c65d27a94d5640f9354a80f0f6422b5405816e3c62a01c07307a150060ef8085005e4ffe0b8819c851f0a3c01753fd84664a229e6c16727994fee0b88173005d4f3619093cca7f305dc0d1487ba31621ea47ec92911f94fde4b486b4a7eb05d4944484582de1e3c42253f38fd61fcc3ea528781ae1a0494381a30faa05cc9f8c79327df090412553ed901a0c7c9cd53eb8e62200a9f4c3db27cf1a4c22353e58f360c5c372c6e510054f8e3498256a7c318449efc837110521f646792070afd20fe41f887ca7bb193c12053db8f3e0c629ecc7950a921f529ebc831110208129eac0e10d1a4b129c1c32327054f4e49d88e907810a061908280a7a3038408453cf8a6e202c2be53a786464e9a9e6c78506114f2e4148588a79317648cc50458ae641129e3c80d278b0d249e1c7bb278325ec46448eb91d624f29dfc91b09794ef60ed9310a67b4cf435a531d902a4c7493c53bb87b2111a9dcc04b06f14e5e40b9396a76f06b49cd53b5840a4ece44588dea76346342bf53afa472216a9d6c78f07b613da9d5c2370ca54ea60748448a74f074c29b9310a74b1e8428a53a38cea16da060c0c9018200ba392c4d307061a46393814109790a063c28167066214dc40581d50ace24dc49c88b910e625ec1848307032a065c3dd87b924ce023c31c86cf023a02dc331895b112a22ac4a2822f05021c943488946a743051c169534b8d164d2a9cfc0e308920ecc35b539d81c24e6e1a4935702114e663469397a6be25cc35a53958f7621de43b8998a72705bc27b5391851e0b3a9c7c1b7038a056a9c6c5f12717018c913521da43a065a9c4c69b0d8d4e1e2f89226a70b175c1bb5383901a0d229c0c82926294dfe0bb8512a6fb06b49bdc68b088d4de62fd83a2a6ef06fc08b537583d216129b9c1690a564dc63c184f6a6df0fb4289536d8aa6160a9b5c5c7261e4da68f68666a6a307549a8536787e202aa9b2c3ed08ad4d8e1c884548d731fec26446b38d721f7c359536183aa15f29afc1d326bb205c1a4535b8db61c5a9acc0e30692042c9abc863119d4d562ab933aa6a720641a45351a4f248cc0cb534fa40e229a988c81926214d360a382f8a697038c22353498ba218aa9a3c96d0d6d4d1634080cf08814d0e0cb92330af94d063ca8512a67f1a2c1c1844892e723444b9533da65e15fa99dc1e30b114ce6980808aa66f05a499ac7832667117c27a53318afa4cbe9038970a65b23ec42d532b8d260962994c5f1253d4c9e0859325a5861ada991c83b11b54c863c184f4a63f07140b0531d8f764c6e4bd8938a63349e498bd18d02154c560f491b6a627078c8db531186924c1646792070af94c0602f806103994b5e41e887ca5a3173c313518fa31e49e2965c1b112994b1608486b5258721944b952bf8d321162956c5c926014aa62e792c0a5471a64363529387221322946c0e3021549fe40585370af549de45f8942a4e704b4375829aa4cf1ee42e187ba90c30ce4430525f8b76497a449c0c9112508fe0ff823ea4c70d84954429186760a428eec35323b91bde2de86f6908b146c422525589b64b2a927c4db2585))) (q (ReplayFast.packedGroup 6 0x13e62ea95510e2237e43d2818f065109fe45588951b7e09fcab6840b09f20db213dc11d04f604e427cc49f1bed09ee17e956d1bc604741a9833b067a0cdc0c78321063a37e436a8dfd0f9a33f4644827b09f11b5620586370ccd13e671681f506720cf427c46d1823a0d4c5af832d0daa0bf43688de28dab0ce45ee46d19c5a07d419c833d066e09ec18e8c7f09f3083c106887f106218c40468240865b047409843259c4a37441928e0b008238ec6e182491cd2171c10288811112221c4428895115649bc4af8e3304ff230c08e82fd1c0e0474716832d05fa18e4116823105060c9c194827f0cc2094412780950da21b5440b818905724b2a192c86d054238fc02285cd040a22144af88871186220445588951116371419282431c090c9617e8325045a08ac2cb800d05050c9617e83530492386c31c83250462003413f43259c5a083c15d82b9049e094417e8dc103ea0cb431c823110fe025436a83250cc20c9c194881703a64b2a192c2fd1c3a0c944068e2d041e0aec15c824f04a20bf49348e0f1b8207d419c832d0c721ecc3d4823110fe38644a680950dae23140d88e1709f2075c27d8b7b01962c4270ec339066e39b26e2c0450b9a081444388c3111249bc44088ab112a38b419c811d2a520bf413f82830b2e08b4118824f012a0bd46e28c151c0f0ce419b8e6d0261371616c87a5065206246e2958290db0ce471c886d1c0e328417e8e1c90db17340228339066e3284659831d040a21b44444e399c7e562470e849f1c7153c6444926f026153ae2ea94ea9c73090c71c4e1d8b9a0114702953f2afa551c7078e1b0c6216742d6840b040a22144af92590cce53c470e558986725622ac5c8d11311562617e8bdcaa3b10b4a8e558790261d6c4c488d10695560e716832d057206c44678339066e301c60993ed90260d2a756c4fb1cca11fa731c4151319325e2ce85ad0e212d7e19c833b066e325c64c831d16bd397e0708e5583ae4fb2680c3211a0137466e88e249ca322341094dd1aa0e37442e685cb1cbe382c0208e55297e222493781370912398a6e8d5071ba201147288df51bc2047c24994d49ca33844a838e5109263a12755c5a70b3e18aa732c019004e0362728c0451ca23954a6a4e5186720cec72886c9053a04647324e51808a541c4c88e5104923aac8c094d9041139b61918c069ccb0114a6a4e5582323ab2725c33906761b8414f82969ba3379c7058e4b01fe010471682051112213c72a81131ba1395602a80789c9709247348e4b0082541c72f8339067608144408889110e221444a926f12ce257c8ec8e6d0dc20a7400c80272b0606140c780d91cca101c2168e552b0a38ce1218e32ab0b18e4333832124d1560e08f8130a3b3125436691d8ab0309d4314554786720cf4aa3557f8cba4b12a94c2431c6910be2179528aafb0ce419e86472a8d55ee19e833704ed55e627683eaaaef54d4a795575840655ce8f68662aae30ecc8f8556f819e09daab6cde32a7e37aaab5c5e30c1d55a642991a307d1559e91b86c704ed227644e885729e5559619e9563866e48dc13b5561a3e652fa701c0411c063722aafc6df2529557608f8136aab71ecc8da55598dbe16daaa6c5ad04813ab608f83390676541c14e86e11d59399e25992949c57214403e4e239c5617042df8e229c57399c2e68e2a9c5b553471655578b4a1a0a4acc9592aab222c10155538baa1c442d68682913f532c44f8842aaa317543e68710aa9f13ec23c554d838e06e4a67815aa5fb12a497e554b808252d2aa4c5ad0e25551e04e82408173023c05c53b5a76a0da2aa2c037040a0ecc02b95439112213c03e554180ae212403e553f86720cf4a9ec65101520902a9dc639128954e631f83e89c0700dc01a8e02aa6f006447055359d260634708553388da54c641d88e4a7c317049f08206aa5f15b407481b09d5f172c757490f921e222241ec83d111154b62fd806f044954ae19d833d2515539e02094e6aa53191490a51b58b8e08148f691b4aa4f007c06c5525a76a0db2a08d4110329548e04895219112215c05e551f8bc60e22a8ec4fb2429546e03283a2aa33025c31f83eaaa2f024405e4d11863a0c8c68855158e9a128437e55138bb24732a88c88712ce1be2a87c43511c1543636f8710aa17010409b55098ba60ddaa83c3390676541609686eb0539540e3228682aa030f2ca7fc04906f553f602588e0a9f7257c33054f9840253b405c54f7886a0deaa7ac6e1052d32ae18e8caaa9e7023c05e54f18f4a1c62a77c6391e5553b642a8884a9d71b7c3e68718a9d32d8c5b0831f16e9539e09b91c1040d53962eb843106ed538e1d985e300ae0e3aa70c5d906f9537e02094d4a2430eac2f19120a9bb17bc1d154db8dae048c23654d992ce221aa6bd26f026d53461e594d0a9ab04dc43588870409534e37e897f11160812a68c5d306f9533e19d833d299b018c10e54cb8d1a1ad2a64c3310f0a251aa29c1b7037e514a64eccad063e3272a63c8172737075c9cd54c596ca332c1908c9ca98711d426546e58dd21b92a60c7850f7552fe0208200a97b02dc0e88196a97717648dd545783d205242c487eb099151160f6858aa7cf17fca2283d2923b03a49f349178292056a480c1d901c6515c2bf47df81c6247448b8901126e11243ef9496a9730ed489054b7806e) (q (ReplayFast.packedGroup 6 0x58f618f8323139d58ee5288a6f0642274ab1cc5cd094a5492754c4951d5158de0478639045d58d62e483b706d558ce27d8402ac6316d42d99189005e0e6426454518e725142b17c5eb0bda200ab16c6e1053e1c5a6fcc5f11bf154062e99500a377174c8dd562b8a6e4c727fcc4db1ff158a611991c2ac4f152c9e556258afa5154224562382ee1442b10c1e30b09587e036839eac3b1924202561b8c82173c2db56198a9e11fab0bc5f30741585603481cc9f6f128c2548fb69db73b6cb0a960f076643cab0ad60d1db93b6eb0a960d1db55856b0790daac270eac7fa56118bca084ab07c3b9075a446ab06cee907563b7ab05cbed17c213645f3560983860704372829aac0f15d407881ccac0b07ec1ae85fb2455579626a95e4ac0724c44855601863a2dc2affc31d16d957f632880a90ab21544201539f8d16038c46788cd10c6240c4b6939f021557ee34e85b6abf3151c1f693bf0b1206cc0db85130fea46a2afbc0e128ca49e28b9c81922e557d6071868b089157ce3708710abe3029c2818402abdf206c3b849a583ca2694a5594478ae2511aaf6c1e1244157ae34594d49cdf0bd40ae4e618912128424f8e611cdd579e0b495e6abd313344d194190af1579e0ea8196abcb204489c55e388f6472e2cf95369d5301048e54e2f9d2252147448e2f096a15cc70a8ea918b15786a428e88abbf1764a7e55dd853e0a62aedc2eb02b94dde62c84d518b93986a428e608e271b843894e078082381a71dd377175138e62768e391c75576600c9198ab4f00041b55257aa26569a4b7c1f312de495c4c54ea99d2212842448e89290a3aa2aebc7d10abd575601b8206aba74704a854e2f9c5e39d2ae8d4f1040938be2ba857325e238baae7c11f091204daae6c4950df9572e0238113011507260e481bb02b557261608299004237f2aa1c0372a85571e44688489c2f122c2048e16ab8b0154a5a55c385820a5aa7bc5d7009653daae0c04b2331463e0ec918eaa7707dc2dd953aab7f0a6418d55bd832202f2addc52b0a6e368a03dc05500f556e6056824aab2f0614acb55b78bca015410955b583b620641a5920925d1119e418846712892e4e5c9851f1ad54ec607181d92762042aad9c56f0ae214942988d84ab6317048f355af85fa49a2ad6c985129556ae419890708da11ac2ca83db07110e3602e85e90719472e36692f92395543e02585d72a1d569e025919d2b4d56a6762875e80b3016441855a78fee1fbc2b7857108661f442ad4e2b9c5621faad2c5730aea01941e3839eab4710341b64dc39b86237aad0c56f0ae22ebc6d2851f1b55567e1759220ab3b02a43288404ab371b8414d55998076047c1ac84932ae2267aacbc7a50abd56562b8857507fe0ff400b859d11c1564e00f8404aa4b0114a925591882e0db2ac7c13725f34be437f558d8dc21c62ac4c0e927c5560e33d86c6aafb0754abcd4b90af955c69358132aadb138caaec92111ad551e42a884caa53205c34581d72a2b4d1c1a554d5902a49e4a5cd32f0d6d4d1e9a388cca9674f043dc407fa96601faa42c6df253951762b88575282719141fe53c580ca0e7a9dbc80b0f7d4de629f80b703a2202419193b728254dde5d792718a3a2e9a8e1c7a103020c628cbc80d0f064f128b8c06f26f13fe62b3852f0de6467c762875a9fe7208c3bc477b903a1dea7aad4370c1d3b261da85bf1d8f1d543084ebfa9064a5275bc1b326ed3ac62de95149cdb01741094e698be237f271dc091082255e271cc59708dd38ce2f783a086eb01241ba8ec29c3b208c3b8897f8ff61b1a1bac04912fe0dd270dc7950a19385e2768d769c17062c703d1c3040938163228400930307cc4b746038ca2100a1bac0491dd90dce02580490bb2175c1ba83730ba626043014df984b6489a4c0c981092a12248a5498193023e926f3c55b02ee15926e2c1770a2926062438f9c90d3002c03e46038062005c00a8dc510d2379c77c8fa30b3a16e42cd8f5b1f4a0814442895f110207cc1ac86cd13023e5431b8413128a198c3018d5093031b341028881120e20cc201840109d6110c2378469001612cc1d189811f210fa6048863707d1379e7638ebd1d923ac4366930f110e259c8c08ebe90d300c400b80151bce21a44bfc9911d9921a608f85b912fe53542ce859b2aba219c48386cd023e11b423784b309d60e8c201813710d2212c6fc95711ff137e66fc83b31fe937e66a891f108263fca4bfc11f29aa3c246fc897e9bfb0b04111497f92fe476477f4df9823e370a6fbc5e528b9379e2dc900b023e00c4a6a43e988260fa26e8c2c1053126061d989809b8b3e846e29171203a3d5408f80311b81243e0f9890e9b8b264480349119222370e43781369b8349c4987490f921e25ba6dfc149098933f620c836899131fcc3f58c7f8e1e1f425bdc73929092d7e1ce83a500ca0f5a588c0910c6e104c8cb83e89183081419488c1110922be01e80371d6d226e11c817d062521b602082fd023a08c444d8895115e2204141859104091b5619086fe8da31734022820489f3102c6fe432583a6504a13dc27b1c9909fe2ea871884f738946e881b903820c946f38de51bc2067402285cd023a08144408889110e2214441888b115649bc46e88c312be20dc36882a1055209ec14185950d9209fc6fe84f90e7a1db46fb94b91bf5) (ReplayFast.packedGroup 6 0x1ac4b9fc97326b95cf60da81c5022d12e638f84b8ae770d741ad83ce9a2b345418f832316f9345668a831d17795ce6067843aae3f1e0c0b4852b09e949de35192770e0e5c7a9e6c8f7127149de3fa87ed0fa231fc3838f3a9a2f516c93b93cc96ff345c18f832316fd345e5df831d1a2d5cde0f487ed236d59ce2f99672ad3f0594b4f55e58a6615f29a1c81109aa3f8caf25137837a07140559184a1d320043ff864b048223ac05081cca1cf07649a14f518de6136c297931a9e433d44209913693433c8487389a10836105c8745343816e14d49a148bbab161d7210ac8bb294d017602e8214ae6b1fd43f6855929495cce32e94c0ae634acc2db572f8e0e0aa26a4c8131a91324607180e119215cb602380d8a273562c89c572ba12a1d3484c5729a1225c9e8a5874f228d5c963208682ae47076c2bf57218d022242b8fc6412e3b19f42db571b92f61ed2b8cd671005d0416082857cae2f1fd4b57867918fe4b2205fc8110e3e135405f5715825a11fab89c5490f9d5b5614296d5062d46be32591aea2470eb4891570fae1e43bab88d0ef22925c3e2059126ae1b006c01480d8ae170e540385527802a549a6a4c8071a915c263838289054559c640087ff024a59c2b83c239015523ae05296f4878323ac1e057058b5616c4353570390260d1ab7cc35d2df15c065c38d03064235225bbc31f16ed5bfe2f983a4adfb10347c656fb8dc20a62b7cc35f2d8a5bde078845496e72dcc65d4d459022204c6a24ee59dca445c1d99146adeb192c12056f39dca43bc1d69116ade3147c2988d5caddf3b9487783b9228d5bb62f9839cadd73e547d1840b1f055abe38392b48fbb5abc3ee56e98b8e01fab73c813102e35bab72d12721de44ec70b9144adc7173cb5a4ca98a7e14ac6c24b7396e60c7465456c58b525b12b70c64908015b7e04d809903995b7603483a0adb714d461f56d998ea134c634564bac7e592ab6bc285252e5b560de82d2ada7054cb5682d6ada314cc28e8cd2ad9f07fc16b56cd96be0f32b65c903119d4ea61c193a90afd5b262f58628a75351549d456c780460e82b55c2e72d555ace8e1855c9327074c19189932b165acab5cc5a70b5a1a9a9d6c56d275a1e3cb5c5429851a50a20a7c2d305a2053c91348bd917a0c1ab62c5af0d4d5b0e1428316ad8307ec0ff82d0ad7f53243c283212d7b263c3dc56bb8ad64cdc3c196b9925225d2b5bc5eb0c4d5ad62f58624abf71a84afd56b3900e1bcc3ad4fad9f5a12147c656b1898e130c0a883a0ad5f0d841ae84c2ad5b07fc1b086eb0b6d5aae14493a0ad531e3c0b784f48893038c22447dda31213223b0c6df0e2d1d763b087dd0eb95a9e0bb847ead4b0c7c3c296a38de61ee2b50c0fd0399591e4089646ad3f117428a569d88363c9ab3ec4c92cfa130ab4dd2950a295a668a390ef0756445a9f4d3ad11fa4fa2b4bc0e90893050422448778f0605a43dc887703295a563798be688930e0c3938448ad27425484583ab21015a4629c968f86ca108a9bfc55126fd5a36408857ead17009c01080fcad130a148eb5687a0aa0ee4823568582a60b5a25dc14109754b4e969857cad07204463c568192f64edab3fceb91e860ee479148ff901614bc2bd444991fe1122b22c53706465912b3ec14d08fd212e1429296906b212c41a53058a2614340bd929491a7206498288d2acf720542bf56799d9a3f941dc9006acef178c9f05675808a0db203fc03700fd59ce1c886a6ace304a40e6566f912a3caa3d3c7a7128d59b60c0817908fd59ae0a982d49ca3394444053b5808a4ed2a7dd4fb1109001e4ad8965112a222c0038204820b46340824e6d8bd239b2b34c9030891599e1d8911aaccb074cb31c323132553b649488c8a8b300f405c94ed040951060b4944128b1474e8e983ea98ff1fd43f68c7eacc312a4a92565f984a0b6c601565d80d6088ab2dc2f70c593ffe93982d69e133fbc784840d1ffd596603084caab532044ad456578a9a1f3ab2ad0031fca0edc766565380de489ab28c7211ff13eee7c58fb71f75593e8ed898c912f225c109564d87523fd2b25c155099123ae475857eac9300d4765564783aa56a2b22d2e92412234aad4c4df017f56a42bf40bb8e421d7a001c0bf000602eab21c3c900ca38ca7f1cec50afd25ae4c2896a8d5f24f44b686ae9e073c0c7f184131e013c0e20c840b1e0559060ef819cac7f01941d04f559eaa0da2b1ec1392c6b003405e56318b3e166c1608dfd00420a72abac171025d4a762e395749b8300f46e04ebfa90a3afa931d29d24c50a462d98290a3bb17148ee55e98e6258c2adec5192bd1533e04795bc9c1700f47054ff9900e3fe244fc68d113d52560ea9494a733205c9cc539d83ae4e7290cd4cf2431482e19e920aac371274b1a560f8bd6586ab06d60f2c1958260949608abef0764afb55258b9a5492af3c51f2bcd58ee0208204ab4700fcad1477b86721dea764c5e51d91564601f9590aa5f0cd4a97547b83ce51ea9f4c0e927d14eb60b793aca7a3075c9e8531183b24c4299bc525266d472629291c8a33f159c8cf55b38a7656ca457c045115d530e39894c2a94f0c84a5348998f2e22629c1c1d327054dbe2a6936e933f0d4c4cf498b83ee262a469c81911a5469641091a4a30715c48c14a658bc6179481749ebac7658f4532831d13d5)))) (q (q (ReplayFast.packedGroup 6 0x19341fe57e985e257b2bf3c7f50fd21b1abf2c6190c3e48aabaac80f2ea93ffe0a99451238e530c7ff57e383ce0d42bf0c70b0fad5f7e19f8276afbb187430b922aafb7051c16b491dab12247448188a6827707a409ac825236d001609d800502695f666748cb3160654a466d57c78bde0f2431457998b9e169432192510c4d20f641e8200aafb2054abe5785835a111abc1c11f023a41a2bb2c31f168147d61ae91f4ae8b30245a2831d182d522e054953d291600bab80cb4318520c846034d159a2a5c02b7cc815101635325c2c5310a322e1284ecc6d18ee14ac5a847ff8a625e620f5c4a9276503b63f687fb0ffe5f1c07681eb03ca020484e97052e8a0df4a15826d04ea5274b7c97652c2e5e12bb2d7652f8e427407680850d020dec3ff97052e8a02040f281eb0fda1feca4e826d2f7a4934bc19785a89e5e14bd496c52d315e163fd944f2e0a5d1484896932eed5e0e2f983a32ec705240ae56e3a1020ed484a4ea98b963aa28ecc5c323b14a8611c92a0a037173480d4d49902235226a2c80f1a895abe3c896aead571aecb7154298f4250a2b0dc0392c3559ae39996aaa6ff1e549bf56538e7259aaa61c5fb2ca5497e0a694c288cf0d64233435386a6497aa6bc11f29ad50060409400a50f156494357058fea1fb42f5933d2e0a1f42b2cc0652cb15c163879784adb35d8cb3d56c5adb25dda99ec6bb2f0547d62f985b6a35f425c7898419210131fe408857a8fff09d407687f50fda4cf463f87d102aa5f643f68081010a079440087ff0ff6044c088826d04960734b62970523ea46babecc6a52df25d96076976502265f5e0fe824aaef32d1c605831d18315c6632483fca67b5de406581a50f9a4cf407886a501da021404081df256e5be4b8c82a8aef303b499e97c702aa1a943f6949d0cfa1a0413887fb2f065dc4b7c82452fae07fc8079778afaf1fb4a4e80f101da20043fa95fb134a1c1c2ae87d2ada75b4c8e357d5a95a590299ec7ed293a4cf407697c72fa219f434094ff2f065f54be6d7cd21b60ebc87957d5a67a1fecbe397832ee203b4be8944f2eed4cf607697c72fa219f434094ff2f065a643f6949d2f8e5e0c32a82710ff65dc4342933cafa743bc20b8f3eafa30194b0b57cf82aa0732be6c3a9076a446abe5cf3f224e103487757c98bd61a9abe3c08901d947e68fc92e5093e12147d757c58932125c87b57c380924672be0c20329b21c02bdfc5d706f95ef6031978caf7724c446c57b988123ccabdbc5290a6a368abdac0a70a1314240c157b3a07e428c4b78f749fb33f6477f5011af6640447b157b3892212a47ae5775808601147ad40ed84ea03b25ffc2db17fd03b6bba80ecaf6307b4923575d83ca5cf40ad45f58bea087a998c81526621ad2449cbf5063a2cfa076c89301da5d72bd4cc1718720b6c5fc579baf365d3a076c89301da092c13687ed0fea1f4414f88932e7a3adc94b81e521d14926142900e81db0bd444992492f061a0433e865504e21a140f2837701da5ea2924c7f50fda49242f5921f0fa20bd496857af902a1abc2be524991261fd43f6924918fe1f44125870703fa192c13696f92f5e16da924c26d0c82224c92486a72f5f17cc1ea57ad85ce0a72bbfd77f18495eae5a5831d18195ea661c8c35267a136c61740ed822e491c0768edaaf4f305c8b98c3481db03b4b0b57a59892306416d8bfaaf4730648b98c44af433adcb20535daf364d72bcfcc2318020b6c63a579d83b607545a1579b92e65d32a9cc0972a714586244849b22c13f667eb840d1fb14bd697a8e04af3314645a741eb83d60d42bcbd1f304014ece36885cd008a4ecabcac5c920393dce7b58f7309223dbabc9c2ab05820aa2bc8c7d12a261f5280dc5c50b7e406abc7c5c10b8e1734887578d8bea489abc5d00908163fea84ec67d18fd422684484a909264272844d089092a420abc4c54d030540462499010af0f1b3437f4ff19fce3d6424a8ff0af0b1c2c31557838bd65e062e78628aeff304418e8b529127033c13a8892aeb31c3cbac577d8fea1fb43e88c7f2eb31c1c964489384921fd43f6977504e2090c065826d0fa25d64b7c870b2ef2224abadc31d2eb5224e40087ff24fa224ab2fd65f18f15dee6118b51063a303abbcca11142e288c26d8a11142e27fc4e492e713f555e640a9578adb35b6426b84df18c95dde61c92cf185d1a7634e92152ded5dd63f6949caee7420476983b921294cf661c8c17186e30d440981db26795dc638595eeaedf30e461784db18695a1eb438ed0aedb3b5486083b9214948a62269228a2c746140b05113a2c64414889848721f9458ebb68485093a458abb6d16d0922456ab8cc1ff2e315dae3669769808612a495657158dd65c52a7cc08f29f13b060208ec0a36b01048da502f80ae0154817447186c211c479d57678e1e176abb2c7f50fda1f4463f87072bf55d8e40a94b8a68f205c9a3935eaec324dc91c9588aebf147c6bb575d83ca5cf40ac575b82ce0c92bacc7f50fda470c2ae87d49177204c45d834aaeaf520c23d5755acf6182ca5c57538c161adaba8c7fb0be65ac4b764fa99f5212447c454598b825162ba7c81706954ed62e693b4ae9b205c35a532fa65e1aca43ec87d24095d2e40a933cae93076c40c857f24124d4aba3c8170d615d163f687fb2e871c2c3b95741902e) (q (ReplayFast.packedGroup 6 0x64de07194c6b26b146c1ed9932a65b038c99695f4b26715f4a0c84f6a8db0c749af816728d91086a038420ae672024b9959318b36169c38c532fa65e49e2c97c1bd033964b60bb8551243609240d1592b8ab21f5a9d7d3af021564a6172965285db0bb43978778a9731a34844c815297260c27b9d0891ee5649eb4a8bf2b24364847a35925a88a485ac91c5c10405648687b841922ad647e879841922a564763228402b03310e4c0c8440b237632415157958b7e5e52c8ccc490c16311ac8bd43111c20f1c2cf967ca137106480450858b9e644c3414f71a10a426c2498f70b22b452489384131e7d644e2d2859d0c4d64462d485a10c4d50060899400ac4316c42d18682a88b16bc2d08682a8035114b10855526aa6444c8986830b5e16c4a0059138b42168ca00591184da078c12581fd2faa067495b85af02ea09021cfc1fd073d643ea2894c32ca5643639782d2b2170a1c16759098e5e4932c83c5d30bde0f143155905a7f60672c81c03b031602f2c80c5c72ae64c3a8adc5e50c1d3ed67d68fb5220a124c8ad4fad9f5a127c24490fcac13051c19d8803249a0b5c173830f2c115a5e3499696b1ff5c743e858fd8c72199ac7dcb971afe14dc6bc58f983ee023c418446f823e1254366846eb1ef175ca8158f58852012c06c4897b1ea163c2c68897045d63d61028e511102164c44a822e9ca33944102531b8a6e075498d5209b0624824ba758f382ee078c2a581a0a87b1494a1e492981c221ea48cc929123163c619e86a3100563be33b86c6b1db17bc1ce58ebb1ba17642c2858303662094a8698eab1bb207cc6e58eb8a221fa42c158b982fe62e2991c047264563a617a8718b1cf1b6c94058e582925eee0ee815aae075eec2a1438990660e229e0c7b927825c0ac71c425318d63862ea8682b1bf629c2db83f70a2563762a48582b1b70b6c4c958d583024e9423e98d4b1b3238490b58d7830263563d08316933326644688348b1a717bca8d52938e5a4a4ac4cc3cd31320f52c68c5d50ba21b1ac67d58b0eb163362ec9174b197256c8f158c98b4616d438858c78bb20ddac62c5d10e21630e2169214b1831b7c940589386be1754c4958bfb09e1b7c36d81c7098d60e63f687eb307162f617b8276b1771fb422958b982f600bac5bc2f502bd62d641188030046629ac59c1df248d4f0e9e18346b047608c2db58b18cba4f1ac57c3930d421162c56c6992fba200ac55c6810fa150ee22984550fea50ea9d2c181274962a632a843ab14f1e643ce85b6b14b1a648d458a381e21162c50c5ed0e6216dac4fc25b298562763d68664b13724cc2a1589980922382c4bc6430c8a1432c4ac74d1b25624e32285b6b12300fc1f388ed06d1250601e8940b11f15b42b4856b0ace36c41c88d94b11b207ca4e587787ca61dcb01588b90461b1ac44c823310f1cb43b8588580920f1cbf958838ad2159c2a785551acd0f9e2b6856907cd580e2b48567310511a62b4856b0d9a11a22a0c5690ad61b3424685412c0611a22a0c5690ace1eb42468540a647027c017498d8ad215ac24886cd26462632c41c7ad0a814c8e9918468b10315ac2b3848909c661ecc3fc907123d239649188e487cb15b42b4863707c9547e2b6856b2a3d0f9e04883e6b0fb06342a1587b8ad215ac08f846ab0f30f9cc3bd1a312595cc61ad836f2e6161d641492a2b0e7015c1c5416b912a0254118816b106161c62ac97ee88f713fc23f847b0e62513ac37c63707d5508e34585312af912f6b3d9423097961b63d785c30cc1234e0ed88d2b0d754f48d458698e061c24afd586786761cbc40153a38cda4e8a301c0a90c0561860379860b0cb187430b85b6b0c71cb43b958618bf60e82c2fc735099161762d2859d0c55616e3728296b0b3332cc2b8cc0a9a7172ca6958578de62fc2c2ac6e70dc6200a265c73110061b9c2654f61894612a47b058539aa235c41c18d74b0a317c4111584f8dba1b6c401513983ae204c89c834ab09b48543cf86510631612e3c185230f69612631186c6a65703a499554018196079495b964128023adac23c5cf0c49611640b887d83b621f2c21c72b0e5216dab8ec66f2e3961060f382f7244157b641382f32bd960fe34586b4b06b075cc1a532783ae038c40b868b264d60f617a862cb0770bbc926583987224a4c0e28458b06f188c7f95835a952042ac17c61b305d60ce3ca87910fe657bc384967d072e48aac18c815292d60be310922ab05b206c3e7582b872251c2c14c0ad0339609e4079497127624f44c2896d0eae60963f286b6b04700a420158218e0657ba260c4c100da0e8a97cc72d099111de23b8514926b172449a86cf25f1607e4128582b03b012cc0dc5d323315ac62cd859f2d6259f423f8021074160663228404afe35fc461758178bee200ac0ad62f0c49604e93e819eb02310f421c91238bae4662778d10722463bc2c07c8250b1160363058bee873f07ec13440238036008c045406980d20e7ac05c68d2ea560260eb8348b00f075c40b939f0691601606b855503495d4e4079752b00752a40845801828e0562ae8c0412ba122ee0eb88baafff1b7c23c56c78b565b1abfec4cf15415fee370829caff3022c02f806508b111263458448afef0e74bfac3a300d246a2bf9c06501155fc6630860b18bd5fbe34087d6afdb06fc0659640afd7) (ReplayFast.packedGroup 6 0xd7c1b084cd15766104501831d0646298455f98ab149168660c2851706be0d8454a8aad1552610450199bd063a0c8c52d8aaf148a62ae9d2879710361c2cc55855cb37b61045018819342e68645528169337968660ea835f06c24e9452d816725a5685e1ad836121b3122424f90a6a143438c25a90d89e370d6c1ae8361214e12d48504f1786ba0d8478b84b51e355046a089808b42b02dcafb5a1181120f3a279c35d06be0d8485884b5216d111627b84f30fc612d4222419583a605a40ca58cb918e0d0aac0c783101a1ee2834c0910c7e08c2832c35b06ba0d8483484b520c951aea3594a6a9d3070c4015493879a29ca168c72f05a122b609182fd050622b49344a0b82ea0c4a049c89531950076d08835b06ba0074b4c4025823e574200eda11074e282c01285a10b520074a49405981260162197c333065e0b729ebc1f3007a02449eb5493ab02022aa40c1f30b8e18dca498204a89b156453f4f3786be0d8454c99ed289a4f2c2868aa303661fa42c499e8995753a46554f27a9023cdc87284131e4d6846d08900327660d84d09d13b09263e7279bc40b1e6d68461ad90eeb41f188c1e65a0d806e55ce2e3957304093cde20c8f3694170d6c1ae96f32e76282a53dc68d0d1628b6516872514f517a63f987e90ee901762f4805cb4171fcc3e853e98a364fa2d04c35d06be5bdad03c0e1340b07640845a0383b25196a32857cb403076499853378a6e075440584cd266e50642bd59ff86ba0d7ccf059fd8a9267b2cfdc2c9044567e60d99220958767e455d8815158567e64078811156d67de0ec974ab3eb07841a859f3a2fe09a2cf8c40b225167be1358a02b3db0d7c1b08e1ab3d71a2cba559e9b3d214f429b8a9cb3d3277429789e4930f4dec47e8986b3cf152c9e559e581c6103420c937b245a60fabaac4df2ea9678e1ae83611b7d677e05b918eb2230d6c1ae87dfb2220f32392c6a533bd0e0e1c1872509a61f7acefc35d06be03ec22d549f86c2136426e84cf157665ec55453cb82ee5132534c1a533ba05dc54c817514b206fc0b293cb153a527c53499df019626f2cefc81903b61e3ccf18a8d326a677acf1c35d06be116c3528699145e2a7c42299dea93f09cca4f59e18d32114aa4fd9dd037e032c4de99e127962a740ec80ad02ee2a641ad835d06be2a7c40a8455151a527c3458a7f086e195496253cb81966774056817514b206fc4de81ef14d267849aa93cb15462a7c18f94c6b3c30d741af80e101c667823ecc0fb0fb1678654687d9145d677e06b8a7eb3bb07740d056bd8f064cdc40386f3124e5af2cedc6e708f16766177942ab3af19749984f0983ba51d2781cf031e1153a619194e8995732aca7459d58a7a2e6a1e0c1d907815dbebb799d518ea137462e59d589be136463059d3863e3d42ce8c4df09b234e2ce7c1491cdd42763ca847e8fff1ffc84e59cd9006141ccb159cb8f961f1440159c9885646a2ce3c70d0eed671626f8ce6b38717dc39c951ab3830bac963570782fa5c1acdfd0ef229612a47ce59bd83aa147c96959bba1ee3e942499142b3730c7ca604ba78a3614d42968ba69d0710642068e82b36f17dc396951ab36b14cc2968c62b3670d941df57d18d325f42b40c1ed0269598e29b966306465a04464555986ba0e5caac9978b36319043218802ad435b7cb5056d3872e1ce4b6959af8baa66b636f8718b35719fc33885b6b353309c609831f18f9669e5f684db17cd66968a58f9d224e400c4b79050b34742fc85284171e31668640d8778aa931674aa4599fad0a04b48e3599d881642327f4c82526253d7e7f4900d09263d7accdc49f27655e3e36f847e9fdf1fec3f687789fdb5e3c80d8fef0b763fb2cccc7030e1216da80bc51508fa643280ad0150e9e405a176c82705d950cea198f7fb3323dd424e8f7eb333127c25090aeb32f0cf407980a7039931a626d84cd18d166560a684c6b3273e3c24c8f88b32320dc8ad598f8bee1cb41d24d25b23e3d0a691cd2509aa348acc6d5f3054111d61ae8397029a131c23a85b6b31716fc2f28f549fab3f4c3a68fd4b313102c8a4598795c20b6c56e598598460b6c60054d78912535acc1c42b2a0566063e698e0b2ff211c134597d90361f443f995ee86e70de41b98376b2f70524cbcc72d098d65de1198268b29b05a4ca6597581c6134c99f9455306165ce0ea851f0af94f4e9e9967ab15b206cc56568d83b25a32cb8c45d250165be8b89470acbb051cb2e5309a6120012b42c7392d0965b627d9714913b2274a77580183ce6002763c5e51d8d65ae02a807cb2d30d3413b59678c9a14042015965862e54f2cb1d85508fd65862d3859f0c49657e28097eab2bb176438c595b8dbe656627d847eb0771cbcc1d59578a6245cacaad357020d654e14292eab2a30c749af594f82ce0c840cb54418a565102c20c827308165360ea851f24c2506427a594b8b3a16b438c59498bb20e9c1bb59478342544c0ce5945831653a2ca1c0d7034565060488191082202f26e1c0431b854eee46789030d16038c9dd80e3119e2334431896d021260fc056865508794fae2b993eab27f1b9414e557f901255fac9ec59f0d0564ee1309226821b0f1ca704107820e06ac0865825901e232c466898512da60943af49138372071c0ad44b18af612c44898938b27320340b4852b0649))) (q (ReplayFast.packedGroup 6 0x11142798a9d09a22aec35887cd23f11ac61af8361288a15942ad86231b8a4a1417a8a488b5f2034c1a44f3888a00b4392444583c613342698a7303c6135426681a914c2101c01685170b4216bc1b086b10d0613cc22289e889e706a40f184f309aa00b4c5546b186b60d7435883cc888b460c22246b183c606a43608a6083530d6c1ae835f137206a44df81e3138600b439281a9005a078c1ad835d079a188c2d4cf17157506a6016835b06ba16a40d486b1079a1c963928a7693a30c8cd0b49c389a6133453946b183c6134c266835b06ba524a2d4c02d03c62adc2668a9e835300b44e885a9146217fc4dc81e306b60d741af843b03525bdc54880e9138625c435849c386ba0d7cb7b8a9106b6240c99f9a1114ed1ac632a89d70d6106a632a85ff06b60d744e180e10e4a29dc1e7807303511ac63589747342e2b0a0d4c5170d6625c443188c5021606a40e889e51546153c5468a9d266a2aca392d49f153916a601689d113ae17fc0f1872533de2a4440b85a91386038c35b932712e201cc481973b267e29da2d4c0ef0b4216a40f28117011218a24ebc68b0d1a2a443928a3093a317fc4dc81e30a2e0d6c1af89d113ae62a499749d7899a26f24e8c1e309a613344e88a728fbf07543ef49b9805a078c54284cd14fd00b6a1381e31556296c9c0944514c229fca1381e31556296c9c0944514c22a2c016827913a226e45438a7b1012275c2688563147a29124ebca2d0ad60d7c1b093a533ce295453f89d70662059c3c284d103a22a24975944b149d28b607180e1145929861ad835d06c229d45308a8108262a3c7924a7586ba0d8453a9115081a3d2425a8f309557078c55584cf09ae6872555ca7309a204ec53c4a8f896a3c7a540c35b06ba0d7c1b090a094c310642058a6094eb0d6c1ae836121fa12d486f4a6186ba0d7c1b08f2d096a3cd2522ca8906b60d7cc9241e3b3c6078a4dfc3cd0d8210ea3efc68b2f5d078e54a87df155226fc4ef81e30b164d54557855515020d6c1b08aab288a19747da49bf8fbe2aa454a89bf14ea1374d1149bf86ba0d7c9c08aab13a226fc52d8a81148a2a3cc5d931494b74e041ad85a906ba0d7c21d813b25a20f32522c1d1016e1a2c071957f02122abc42d99fd11f62a941ed937a93a30d6c1ae9a108fbf2a5401682790a2e136c55687df13be274426d99bd15592746c208a0306462abc522870b05ea0a8a3efca9509b62ab42d085b3005a09e44e890650e320bd4150402db3c61f7c01689df158e2abc2d985a1152a29847cb90650e3257b4501831f145e296a832c35b06c247e27cbca95155e16cc2d0835b06c22ab438884db15524e042aa8f7995565114540865d2225298654a8ac7155e16cc2d0835b06c2298455687110de6432c24290ae94c361045018a95158e2abc28b835b06ba0d7c5308a810aaa153c554949f154a29d43c183cd079e10ec31180890caa2aac98e89be94c32a545308ac7155e145c7bc99e7104a2a943c183db151e5274cff89bf1556075cc584a6186b60d7c1b08a609ef3101c0ee92fb158f274454a4a61a16e121485149d1a6aa2aa426d8aad06b60d848fc870b148900b63ef89d1005a145c5638a8d14c23de444fc89f34352b1e55184cd289a2772551c9e50ab22a12530ca61154613342688aba9547298444f8aa0951b2afc2668aa294c36104501831f14c2133454689dc94c327945308a2f83ba4c0a016c7df13a20d7c1b0840709e600b456384cd09a2156c55d8abf274a61045178a60958f00b43ef89d109e627a444f8aa315422a360ee9130945f0c7c501402d8fbe2744d12802c913f135454e402d86be1f7c4e889e926fe145c1ad8361088a527c2668a7715762acc22f9841140628bc55b8a8d07b62a44d0489c3005a104c2058f24805b075c1af937f15660f6c54887251462038434688170b6600b41ad8361258a227cbcd840d04160b6483290fd32121f3454cc2ab05312a361ad835f06c2438c24f8f96945f0d6c1ae9a0e888b0d6c1ae8aa1153a2a642698a733082683c501881903b6134c5398a9f24c224dc49e88fb124e462c4b68ac7145e2a349be8444945f280c0ed8a9f24c224f48c5835b06ba1c94d048a2f137a1a3407093e729a92b1e1ed8a8d0e4a682451789bd2996104c9e849e993ca13344ee49d1a84e274455184d102762b1a4e8c35b06be274426889dd03c615542c5992514fd27464e8813b13d128f60f48555147a0bd4c9792b093d327a42aa8a8893a316cc2d0835b06c22744550871123f12746279840706be0d847f4856330824e94501831f13a144c6c208a03063e4c0c52c511586ba0d7c1b09131096a44523efda19343e134426b87df14e5689e17889488fbf689cd0c873d06b60d749c087deb44f6864d0f9a2589aa3c5e2688a9c89e713cc78b840d1e35687ed0c99e3343e2aa426d8a94b43f687ca138aaeb43f2a547bc83232496280ad0cd9e33432687cd11c13b1559685ec208a029ef30d6cd0b8f791ee9687ed0c9a1f344607a409d8a0306462b1c40f91b6b4472524d10d84105e22fc2d0fda191e363de4d0ec13b15413de61b08f78b433678c28b8361343262ac78d9a1b1ef3685c2428f78b4370d6c1ae8aa1153a134c539984114060f3c0449311137962ae0c2835f06c2686c550984114060c741918a59154662ac5215a1b830a) (q (ReplayFast.packedGroup 6 0x6fc1bd86c7049206721bdc01d0d3203c407c81cb0aea1d9c92886230c2e18741d184530c9a608cc3298b500360dec50389a1ade62a1454083a91dbd162e00e8023089e1a6441195830c2e29e41f798650d82035cbeb402381e207140db92930b16008c48b479d8d82485a2c5c01d038a4be41cd997b104615d40e586990e5a200c94980f1036e268430e8917314e5fe400c847e889f1a6441180f1039607140db85750b161cb4cbd929325f261541cd879d089e2a2c51c80d52ff2245a545c02b08fd113e0e2858b25f20e6c2ba86991046072ccbd98550e5a03c407a81b71512113c5068a38950f2064c1a4a39803a208c2ba81cb0d32200c4d098650c86193c12549a1803a4e8c363479d803a07142c592f9073615d434c8823039665ecc2a872d100606fc51c84fd0f3a637cc3298d13111113e00e81b701ea03c42c58a890d32071494985751046072ccbd985525f20e6c543844f05de0bd48fd872d100604ec0df92171516268451c93a29517485c360942e934315844d04a8981b2011c48b4a8790462a2454386c69513540448b4a87803a4e8c33a801b06f526864d082450cda0c4c3d14a778a6e45ca4d8c01d0f361e7cc32458b803a1a6441180f1039607140db85750b1650bc3b38623150e62b22c5c699104626c4ac1801d136204ec2c5869901e2072c0e281b70aea4944311861714f20fbc53b879b30ca2a1e011815a950b3b74540c3b1076e436a53bc3ef0f4616d437386e90d82007407d953d01f203d40e281bf04960354097802e8907126424b848321fd29be292853d0a6236d24d8c13b0b161a6407c80f5039615d44d892510c46185c1d184530c9a100a4d8c01d0276162c34c882301ea1b1c33a866d080629bc4d8984294df007434c80f510461b1c078866d0806114c122867505de0bd40e581c5036e06fc2ba880314de1e6c18981ff053216dc00c83932ff2056a537c8030f46613c3b8458b803a28e42c5879d0f32619434c88232b0600745378a3914ee162c3f9879d0f32619417a87a101f603d412088230ee2159407880f5038a06dc0ad8a812e5a092a540c1bf335e143a53fcf19217e06347bb458b94de28e453b86991046072c0db81bf0aea144c401872b14f2162c2b24a7b83aa074c0e88b1894ef007434c8823039606fc2ba87950a2a494440198550e564bdc3634a3994de06fc01585b5147226c43ca969a939b07fc0fe87a1063526c617a89b1139928e600d80f1038a06dc94992f92fe6245a4d8c0f10b56036c53c82f5136228e453b813b142d29e634c882301f2114c1d1867b309129de9e78a4c94df007434c882305ea03c40e580db0aea0fb41fb813b14de494440186c70e561ca433a86790b6e27345238a0d135e4f3c5144a758a6e1eea537c01d089e04ec1fb83ed0d32208c07d82ef01f2087417b82f505b203c406d87f30efa1e643ca87a114ea1b1c2fe86550cea629c4f589cd14de1bbc3b84a6f94de2a0c5358abd03a614fc9e34a6f94ee29bc53393cf136929de0ea9663149929d600e86c130ca5c34beb4a738a2a143c3ca856494d333ac1918b6a94c331745a58c1d2c8a318a52dc8172a2929662e7868294ab4e7cba74a4f8b920daa524c2f733e929160ec93d4948714b48b9487d903221f244fc727113d28f60ee819c9463206cba14a2da34654e2459c8b3110528663fa87d2942746344954a0386464aba4f4c72f05a92796345974c8b331e043bf859893bf1c8416d875a93bb1e5c95a49d78de645424e8c24328e5270e3f987d2937f1e140ed99d293730cc440789b8937b1fa42c44835906a01f243bcf2310ee3cf24dcc68b2759227e22f84ba805b181c8f4401d805a007243bc4911e8d16ce0ec93168b530a1415045a18d264ea2279c7eb2499111648188c507b65e149b8436186424b6a1afc0d703490d6eb8d8938805b678c01685a1303e13cc1ad835f157d0d6e279802d0b42607c54e844513ca67b4559852506b50d7e01685a1303e13cc54e844513ca0d7c1b099e913a23c6c24290c88b4300b49ba85a889e70d7c26684d515420d7c266844513ba0d7c2668577005a13cc4e8984114060c742d0881b1486296438587970fa51686546835e89e713cc28f835f099a15dc44f44f386be13342bb802d1e6e227a1afca95088a277c01685b30b420d7c1b084f3155207bc0f485891406603c40287e9103e074c556850d155e1c4455283230a7a1bcc8b0887689e711144ef853106b700b41ad83610e491116016835b06c24f2c222933b09e62a9454a8aa90a321c968bc8f89091243ea279c02d26764f2c1ad836109e613348bc8ab308be3e1424d90fa89e700b45344445805a1114279872526ea2a72456c68b26b91c96279802d0b6616841ad836109a247e455d85870e21111601685b30b420d6c1b08445152a2aa42c3980527022abc3888f7886bb120c7c2402db3c600b450989c3115a1c94016c8ad143226e4cf18a13099a2a7ccf18a13099a00b4056851706b60d741e780730112463c4de49b986b60d74d0788ad33c616a650985a933c613cc50948ada70204ecc8899e3142622b453c84d114e522b626b97fc8daf1b5c45646b183ba0674236c1bd02b9048e79c84b502461b5cc3f846c89e7133426a8aa0888b2a5426d8aac83c713a40d4d55d06cd00b61ad836103c600b40d4840714c2) (ReplayFast.packedGroup 6 0x55544b247bb83fe07f4225900f13f51ede3408f248bcf233c1a145b1919a25b44678863005207f4ba6890527a10c2618388650611112e4e684470052112c2d889ff145227ec4ed82751e4a1e1450e8655273228a422389ff141e285c4f781db278d16c622589cd088e00a412682771632111c4f589ff145227ec4e48abf158a179a225c44713fe27342238029049a168c2d881fd089609dc341824b019627ac54690c28897112c4e6827503fa28a44fd89db141a26bc4068f1f119225ec3db824b0caa66e42088f188f6f26bc01480ad2739112e4e6844708961edc4ff89db145227ec3dd8a0f8b4616c40fe82751392032c12598050d051eee2238029049a09dc4e48785101a2c64b138a15135e2834c048527119e23149c947b7939a1eec3db49e782ee67723ddc7bb13b728a418f89fa8f6f1edc3ddc44713fd1ede514844b139a1eec464897b0f6e279c05689db01ae032c50785330a5e29f2507c029141e297a4f3c44b0f7623244bd87b713ce276e4f1852f13b5279e3dd88c912f6279c3db49ef805209344e48a170a6627bc50681df163209da3ddd353142d1ede406844b139a00a40fe87b70f76195412580ad277a297c4f180cb141f397c4e047b78f0a4ef452f444b939a112c0b389fa8897111c4e6818513d628a422587b7119e265c9c18a6b141e21cc49c945a941f07f45288a6b0f0a202ca4a890514e91ede9038447139a06144f58a2908961edca2d8a6a8f6f21d40ff81fd270623244bd87b714be14dca4a80ad049619549db86ef055228ca3dbcabf0bcf14dc29e8a9a889728a422389cd030a27ac78b8029135627fc4fd8a1d101a074c9c1878502ce1a34a368abf119e231c46482290a7e14ac4819239117225ec5068a15294e57e47928a0f0caa15b4074952f08964cacba087b72992016c2de85e69e4b00a412681fd2ade092a78bc447030a27ac78b89fa9e371b041254f17888e27fc562c829157e145c2c14abfa70623244bd880d02ce07f4cdc8905064926d64da8400939b28a40ff81fd062605d422389cd13fe0c8c4e449cd888e07fc0fe831302ea0c543be89cd13fe28544e481d30a5664e448293c6956f1bbc1544a97836a4882549c0d714e307849fc49ef8a2e14742998a15141a05dcca149058caa56e2223d841088e27d2456c1ff03f66702432c2290bcd111e0ff82f1234a646a1cfc14925f10c0e40a868b264a5262014c9ef005209b44d742bb866607fc0fd81fd20c2410415d9028805300a44f7826b13fd00a601481d913de3c5c40c8a7106064ef49a9839f141d0c0e4f788ad01c60c0c4f7802914e20c7418f868b145227245498447120a23ec432893712d22a5ca4c927913ca106c5064a9783f607f42ac973501ae67ca549c3d926fe28541ed8a0d0ab2035c340843c94e309bc50e4303860627ba456cf17141d0e7e466896d119e240c43185170d1664dcc0388ad27764a34afa86b7083601cc1c085ff07aa29c2181c39f13f500a60148a1685770c0415cc30305720aec9654a639046612252ac4db11fd293640e98ee946b038cc1a4a118d165e6a4f3c517034927160ed93309377271455889bb13c527164e289e10a32276a4e2c51f0a622a5a4ddc525153520b60eb881714a9024e0eb974e805300a44dd80d703fe4c543f481fd03f627bc3f68269037e0c6c416881f012526ee0ff93150fd207f40fd89ef0fda09a40df831b105a207c01489bb012727ac04949bb8aaa45fa049c1ff262a1fa40fe81fb13de1fb413481bf06362094416881f100a27245088a290a7a024c4ff853d26be23244bd8a232d4a27ea1cfc1ff03fa0c4c18a81bf0fea0e7a4d1c5251345024e4f589ef005209bc2038a6d13ce2b140498a62936b151c202402993de2834137826b04da3c5c0ff85a30b6207f401486550d06403c9aa8a351376272405b89c5136a26cc345831d272d26ee4dd80b713b128d632a81ff03fa168c2d88683201e28744d789ff139227ec18e8f24805309ac1368f17005202b4b868abf26aa28d44e28a9314da298c56280e31ca928d60ff8a35054207fc55b82a8946b3c6c51a8a4d063e28ca78dcf171e3500a678b80289e37283c4d789ff151a3cb2014c5b1005210042d18f1a9e5b075c4564f2583ae531c06d935d0d0a0e7a78fc31f30113c6e00d98d89e2f03ec352839e9b8b24644d1498787b6261a6b6d36d2e19024e3c28167101a074c9c1975b278e231c46488b912f60c2493380932c6d2c6606b867b2fad2b1e0ff82d905412b0e2959580957f07fc0fe8a0a957b14d49de49cd8302273255dc1ff03fa403a55bc5a30b6a63a4c644ab38d3e09a2557c2f705e21c52556c81330691efe02499168f7b1efc3ed87bc95570074bee926c95531fcc3f599f9062d284e509949a954b1a94b704aa395e62bac26a8aee9543076c54fc68b14b52a769679376952b35b45c8852b1acd2a468b88a8fb3864932227c043089d2a365068a1d0cba28a2545c981008253c2542c7fb0fda1dc2540c72b0bf9162e021811f089f55c41b5437ba5ca66ea011c01d089e008c2d385b50aea072c4118699309e615437287290dda167c91580f901ea07140df812f005e0decc53813b036e156c069819c86f706dc0df80d1033d008e22780230b160dea53cccc722e632b251cc04901150d1640694b306890dee34c8823036e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5e1728aa92daa0b4c3f48a96a26f02940ab97ce8e1b1c3438285b6a263530ca28414da3860a7209bc137029a131288ad6d119aa149c67951138a664ef287dc7952cad438e404865d2995437e3968774a193550caea50a39f6245e47c450a1902a1ada832c0e11955418e29a9a14a08727640ad4fc78ba21c627e0c06d2c293e5e310861b0b6d3de640a93609ea302dc90e4f4983021e84b614f3b83021e84a58847d062d10be21784030c9a1f5279cd40728d13cde0ee927503393cd60bb855103413cc607c802e9e4b0b9ca154f1f82ee1544cee4f1783b23d42644cab5047632242db4f0b86360734133930a9d7f034406189969cbf1b7cb3692969b8b530c22b98609adb05a40ea99329957076498c4137898651443988298800300040058136963309bca9e4ac78b5617c42f78071005d2b163ca87d0907b07cc41e4ac38216042402b8033012201f4aa380bc8c2b14ccceb46138c2a16343094ac1806a01f255fc5f3302d24666e2889e897312e448c84f0803b0074a454abd803a666255cc01d33552ad600e971c954f007493b4a9b803a4c8a546c01d31fd2a0e00e98a694fb0074c504a75803a62e2536c01d320929ae00e93fa94cf0074c174a5f803a60ca52ec01d2fb9295e00e984294a70074c344a51803a5f92525c01d30c9291e00e9162948b0074bea4a33803a5d62514c01d2ef9287600e9136942f0074b8b428f803a0a3a50ac01d2bf5269600e89a4941f0074b074a0d803a52aa4ffc01d295903ae00e80ea93f70074a4649f9803a3cea060c01d018127d600e92c8847f007411f49ef803a494a4f5c01d2479069e00e81a693c3007491549db803a461a4ecc01d2309265e00e9188805f007401745b7803a16da222c52708891ed6c1c9314888b1a2c32e88090f0611144cb87b493ab1b9c27e848093a701044e7c6cf29a5273640e942e93931a6453149c18d7a1b0c4ddc1c129d126de0eb834a93670c8c56149af867e32aa4d6c0f1339126ae20698908ae715ccc5f49a983b64822456c4d32d2d0a462da82908f772064b9147b78b9a5e52394c2eb30011c8e2e0963a8d3b027cc7a45b18296642a2d0c42731ed11de0bd847688971ca4c10444790325be2183c01d049a00a4976430583aa4b4a082c1d902090c0601e94f885a31a74c5142bb89a61682003c5c7000d0ae636f8ebe85231ccc14842518a765eda127c0f92e15065e07891a8827b04f40cb80cb089607f4125865504ea09c40148a1d13fe1a344fa8ac72f36076c50b85570349065e225802903fe07f40cb89af049e075c33c824b13ea02b49e8918b119a0a8416c82f50696204c511424f93fe09cc0cbc44b027a065c41097e913e908a640a8a4482cb469413b413d82ca26bc09e988d089507c640f93d882cb03fc2238164832f00a4126827682cb04f42258029049a07f413b86791ada092a09ec44b049e276c09e824f02ca08a4225413d849e09c40fe8029027a092c05681972bee26ba0cbc24f04e207f4125970d0896145c4dd9720827b2054014868d032e093c19f813d08961954340933104a207c44ea819127a909460cb80290d1a195499885351391093e4ff813d13920c743dd4165827a07fc0fe844b201e0b444e4831d13f504f609e89f903fe07f4225900f02ca27ea114d1a5149507c65338271136d05960fd9029139a00a41148a17032e159c22587a5066a07fc0f88251049e083c0b28fc7057227fc40c9353118e0aec5068167060a101c34089a9128e418c39185c723d10aee9a988c7117200a4107844b060e1e2415d868113d50aee40c81ff1f8e112c3d281f103fa092c83180ad0b8e27244d5975b0a6a47a215cc1970ace09cc50e881505750596014824f04a2159c19a8301057220640b282d184e627fa0cbc1db03b207544e982711359059640c8811102a29b4c208ac0827b07f401488ad02ca29ac4f18197138209d455a868d102e04f4056824b0caa4e5a09ec13d150607fc0fe844b201e297cbad853b1535065e0b288ad14d6278c09e8a8303fe07f4225900f14be273401481fb01fe02dcb868f0b0496094433c8ab50b62654209ec1ff03f65a14553856b03a607f4225900f14be059c0148681049602b406789c101c204f446798090686204c16c82d1157104f62258029066a07fc0fd88750362065c09e89ee82cb22b40ff81fd0896403c3db8165141e2834340824b015a033c9a988cf10c626cc4e789ad02de52644f0936f13b126ce0b281ff03fa112c807816702d226cc52e949926de295a506c1ff03fa112c8078a0d14a6059c4ea4a0f94a2059c4e94a0d941a059c4e44a0d83fe07f4225900f139e2af452847b783f600a44e687b7049e40a23dbc8ad03fe07f4225900f0f6e273c5288819157a294c340824b015a3c94192881d14191ede45687b6941b112c28b87d513771e544dd47b7889627fc50682750f6e27aa506c9ff10325e744e48567089600a419a824d03fe07ec0fe827726a619e4467824b036202b409e975b13df0b5c28b93f2939b273413989cd089600a44e48a17143a09c43468815135e49944539239240e25a493c99730d6a145c50a86550f2a22424edd1a5148d27364ff87bb139a0c744e449cd942e27344ed89eb93922af450649db8f6e112a4e6c1fd1f82112c3d286a904ea19e412590432e1a171c203866510cb) (q (ReplayFast.packedGroup 6 0x41f676a907d2181589e6af96f1171938e685f90b51eee38e485d507f94ae1dca83ec3b3216541ee83f907d0e9a41eab0ad1b3242d575eaeb87f31461583e09e881d14a21f42b04c5f933f557ee38b955d0e2957b61058e2d0dca0b3498c85b6abc329cc2ae55d78e16574e40d87d0ab8b088c53589db039955c60df95708437086c01755bb984e135460f55b3833606640e655a5823204caad0c28b005d565608f8e06ab070774822557f852616daab8c1b7034155be52b89eeaabb1f1c9364f558b7e3d52aaac15702aa4b92aa3c1572a8705540e65539858254b2a99d6b9141d54c67f987770baa295aa97ca6b0399548608a810f039954562ec99aca9f306fc0e2812ea9e3206c3e7c9e10f9d53a65419444a9b70ce414592e5005d531e4ec91dea98b574ca5f54a5a94a2222a59c0ab005d52c611d8652a95b2a0c28654ab831e1ecc5ba54a5807649bc42b963ca93f16941205495aa420802a46c7b30f62455a276c4b509da5232a49d1ed313952368d1890730de00342354997932e1312472c8e509c1522e31b99009987330c5f851d38c6e474aa42caef15c6134c57554838616092a6e0cf9d22763cfc8a48dc1200551fe3728298a8eb4934c1d85ed0c5551760f981f51f7d274e7528e3f1c4a274c708544d8d7e5b22a22c64d080950be0eb8ad28a17142c4dd542b8f661992a0ad009200a1ecc7ed438397d22f945ed8be117da0e0c56d53fb9506144a188c31104814fe63ca8182a7cf18acc2e9201067209024d8c3391362200a71cc11f031a00ec71c8867027133be25a811f0d9a54cc91e4cc399de330a6e0c11f1b8133be26f84d719dd0fce53a83f301554f9617b88270ee94ede9db94c4a7c704440e653d987e6143a9eac5370a3a2e3a9e5c17d02f200ba9dbcd15135e134c65a53ad814e100a9d4c5cf33054e8ebe69698a73f052c097531f836e4c7a9cec33b028e07329ccd1c32e2903be0f280ef03994e5ec5197f8a7270b9c94c4a97850a2a5a9bed2ab0c8e10ea9bdd43102b537a629e8de88f7b1bcc29e87bca6ef07a4bb153718b9a59d29b0c30704d14d6e035806703993ee66fc824a9ba304b43758dd09f5f4b1c7d4d65308f93e3e26492f926b53e167d48f8f1f5e128c7c24f8f891612347c74fa99f523ee298dc0a5039914463c2832126350ffe20083ff0c9a144299fc72d0ef14ce639c81531ffe667c01780eb02fa073299ac7fb0bee065c1d0532b8b8e080a785cbdb17e20b6c5ef41bb83763c2a7e0c1bb1f812afe0dd8abea26f06ec89b4aab83762aaa992c1bb30b54c8e0dd9996a63b06ecb505319837666c298bc1bb33994c2e0dd99629e1306ec78453098376672a980c1bb327d4bf60dd98f0a5f706ecb0452f783765d5a265c1bb09954bb60dd9814a5cb06ecb6f529b83766152936c1bb309d495e0dd9338a4a306ecbcc52198376619a900c1bb2c5d46f60dd926c8ef706ec3bd46e583761b9274ec1bb28e93a5e0dd94829d2306ec9f24e8983764c024cec1bb133939d60dd929a9cbb06ec90c4e2f837649424f7c1bb13dd38a60dd91bc9c2b06ec90048038376200a0e6c1bb039931a66348c609c1b05dc2a894149bd3201cb514b9994ae1dd2473cc2d18562f2461a8c0927d230ca371d47f173115d641298868393169c371938b05ad06ee7488de903923a740dd83b511cd07260e485752c8639d26f4c1bb0752239e0dd88e7276638a2473c1bb06c6383424295e0837707246f48e971cba01248ce8e5d11ce37a474b9257037528b651688809be7169c2cf86289987331c26a8cc29b3f134c6cf48e79cba52147448e910392569473a81c91bd23a5ca8980490bb246646f98e15007638bc1d3923d11ce21bcae752db91064b4e41b956aa3770f3c2f786269cc3096c1254e1f8b3e189a706ce611c3e398424e8e0c8fef10cc8dd47ef806e57122b8c5c925f915be340855e838717bc1e741bb8376070c0ce8de91d2e1fdc3f7856f0ae2575a967d38704de4b02964c5a70e2d4b160c59598a4ef10649da4e6980c639a2938c03732d5499e1d7926698d331a463a4e39a346241c71c5267896a48f4a9894daa4b317c43144d698d824b425c9cb931ad12d3e28e8b4ea4a7010c984523d896a47da915c03d29a5482637f859724b147e63058b548e4f1c9c5ca4dc39b8647428c4cba91bff2e9426a8bac9bd337a46ff85170fee1fbca524dff9bfe47e48c495a0a3f315bc2b88a6f23f214642918bbca3f315c42b78a6f177214bc5db51899bfe15bc2b8918924e22ea28c4c56f0ae256ea8c3c0531069461602093e09cf7135c6cd4e1789aa36ba6ffcde90a2e06ec0e199429bd3145c3fb87ef0ae215d46f487d50fa6504c6ff94851c2e06ec0e1950f033d37a66f4856f0ae2361c6c28d8b0a4635e270bce7b1d12385c72e4d87a30a14bc28c8d8697333a8c5ce851d173146166bf851d1aed3a8e28f85371b0d39ae88a8cd89bff37a42b89185172f2e5c298975e972f2e6428c8b969bd337a473d84091cba37fc6f48e7b0822543c6f94de9a8ba37a26ffcde91d46103c73d4de98ae215d491f95951bfe39ac20d8de89bff105420b8dfea30b15bc2b8918517522e6c2908bb6a30b15bc2b895b304a235e28b1c2d505ae0b9c14d516186f20ddc00a859b07412dde07193e29553146c930472796ee2e0225dc7270975) (ReplayFast.packedGroup 6 0x3ffeb69945088f704ac23d47398e723ffa928c1dd302519063209250851f07fc14749fbad8227ea514c13d145167ce22b94c2a30b17948c259ef8a722ef2cf6cb9d337a2ea2cced1d704325ab2cc9c0fd039958562039614a48349048a4557fb33a425a886c1792afd3dbe7b7910d3325420e0ee92b7298d3dbe8809107094e3e1a7b5cf6f1ed6122484155e9aa0a08ecb564d29827a57a2691cd231a5144de0509136b3d30b9c9264f6f890a127c7b749b5815226d2cf3d0811eda12a484c564dac9a400acf1ccf919720c8c5b853cd883a4f342be570da2523d0420690f0a947528c31550ff891e5c3487f516d8dd659b49394f219e4245b29e0c8072781675e94d84c697ff31845ff8c1caaff04f4abf8318b3a762b40e659d182520732ce6d491186a234c60b428d851a0c52ce5cc0d18b631345e793e918b9672626a8d789cf739ec6d459c5a10267061d4908aa47748ec1a35765968a30ec1918c16ab7f009c0be95beae030524a2787fd0995305660a976497eb301c5fa82db1825580665c9601194d3056b808323063a3052bb2cb572eca2d0acdec53b0a7e36aacddc28b06254f0e0e9880d27855f4ebe99144b28b674468f84db1a3155fe11d957f062d394e13d8e531c320ce4ca24d078b5a193cc1188028e4f1c9c191831d1a0d57a64fa95e8ae1704f452e876d256951f652e9820a5b3029412052bda57a5c2c96c8f84973b15dca3e8b9c9b3f136426f8d9eb3732d946568323199566c64d79700b35b3a5c9854b9db1f614bc2988b9cb3575414154435b90160d6c2be4161873e0524b218160b33f1cb4cd053eba7d6200acccca5d1c5d59c6b388294b32f3f248008ffb1f861b5c7ed53dfa7be1b42077d65d03ca4d6c0779226b2d720743ea596394ae57baca8ca572efa1f044014e159c2a0a72ca1d35b244d64fe36f82a8b273187c2db592f8f5e3bb2c92d26d283d646e9ce96c325f5645e3cb9820b2231e5440141c98fea1f5208bd715039211fa066c1df019a045ac85d0c31e32106485257998fe65e6299cc33b2671642674b847eb20b05e450658ff9daa42f41d890b2b1ef42f485983a9214963d60538a0cb1e3166c47058efa24661a2a7dd4fb040939d67168e74b1d33964c48827aaa87617c72c51b59f3a400c8a49145236a449a4e9cea51c2212844e943458f060d124ffc1e5022227fcaa1548186ae5202c6fc8230d7e1d9c4d85131a2625a12c6dc3d531b301b40ad58d198122fe46198c31123230bac5cc3b31d99524661d8c350a6e2d121ccc1ed022d0e5e1cb83992d45480ea488b4a8a0b169cc5c8505005e05e490158c9855262fe23e837aa48f1d94923430f861e04a414e547f863205e4a3f8314b1771754388569b8f425a6ac5cc17f02fa1e8ac5ac33b13b600bc0e6812905ad62c62ea98a0b15b29d49d658ab853a0a82c54c2a926060a72923d3190e193f0675b9237248e3f02b8dc2852e353616298852f16ad2e9e5cb8d851af214945cd4b97974e2e5ac53d6db314e3112b6dd6db168e14b45a556db8a625b6abadc8132eb5629e636852916a162869368710b123105c749587f9aa661fc6ac585f876a3a62265c4cb30be16da779c0431de5622639a85fcadab1cd4b6a54ff8bae53fac3fc4d51aa960662af9818af230ce40e6539f850e4e7ab78c13d157a1f429eac81d0d8e1fd4bc84b9596aa2cfc16d8b42952b2a549ea96f1172961a63f888010d8d2ee628c8bb880db01b40a483a492ff1fac4bf58678b36169c3885865814e29d4202585b9fea400c1d88ecca06340b42059030b0ab27640ae564dac9a3f92812c05700aa4092c27c6cf2015612660b97491869610e60b887d186922b65f48bdb17822fb44568be4b07330c461784cd18695d86bb087ba97f72fec6228c3d179622b46205833988a5d2460c582f980a30a416d8c7cb04717b439d5821903a1f42c0bd26d0dca0aa2c0ac4dd301f2fc4ce28cc09a5735e48b98d20990b3214ac48d2ab0035b0c9d057fd838a06dc0ae57e98cd2056abf2c4410a8e56726e1c4a91b8557a632985b688eb57a423a925eafbb1e7c3cd8f96afaf480490f54a3a59a528abeacc0f0f0a31daae2c5f126b657123afc80f0ebd36e640888071b715f3e91f8652af9b1fec3f68774adef17bcc2f4e158672200c70a96f6af6f1ff40e384c8af33194c53e5795a2923bac1db90f486371e6c18d5785a1021d3c87b577d94ae1dc2bafc5fd0b6d4cfe413933eaeb349b4a2f4fc19f820e921f8c3f123515d5e7e083a298d32a746345747a6b60872ba1c72131b55d069828478ae771704ae85723ad86200a0ddc28503755c7640d9218ae370b9c9d057179cea088a09bd1fb026d406625284a920315c362528f84ae173e1425492bcadfb04bc01756f98c865bde3cd85b6a7d74fac39a85b6ade714dc5b356df8b3e11e2b6ac3970bf9571eae3807c9f33455c3a791529dfb3a5c94a4ef7adfa3e626d7cef51dfa102c77b4bad9b5236bc29b8bac977f2efc2978bbaada312a42539100a21b127c250849b22195b0e39b87330b6d5a964ec81ccad472a0cb50ca750a255a6640d824d00521d94b4bd2fd157959d63268802acaf1d943b58802ac8b04bc18350d7814203f283dd07b2c8a435c3a890ceac8b1d3c3aa90d29c7338e478c563da2f243342528f7aac5f429486083ab2165))) (q (ReplayFast.packedGroup 6 0x67e420054938b8e524c10257f5afea63b2d53d1491e7e106c8a25aa58b8e478aabfd57f210134162af98d716f12dfe5bf8d04b5070084d4148b385c622cc1025aa395c6305c6168f2d186d587ec30961eb54343fc14c58c182924fac26587fb318247d2d4fc53127796a760f3882b2441291e0f38a46b537136c60e5a998bb25432d4bcc451882133461f5a7d83fa69f43869a78899f6a5c63284cf18b96a5e26984d918b1661ecc38af2b52b2fa45f884d517d96a4e2f7975685030a0493f5a918bde2682d47d2010b6d6a362e992c0ac3f594c1ce961f0bee0b52d45c6a5351303ec13453dba7b616dad43c09f28896a164018abf0e756a0e00f818326b506a60d484e6829f053c94541c383864b42d40c18b000969fe2e88626b4fb192c3278e28b3e706fc1344701a1fe0a7237dd4c3079d164638085910df54bc6cf992f0a45b60fc91695f4a6431474a508cab126e06b44939320b4f74d6c9c35a798ed21d8c4f7926d1f8d69de346974ab4eb17bc3145a73a1fe0a6ad38ca1508a51c9e3938c169a1b2ea469a831d1a192ee6ba7834b1a8a36da537ca6f0a5e2ee2653cca7063e33e2682da631a0a0c846a75a5394d232cad11da531abd41d608e811f20e945e6048904c9f4f396413d84191d3d1c9672c93b51c490d768bc872509360d727c3c76b24da688a245cf871f4e122c7d8563dac7a42a2a43c863251934ee24790f88a03110421d85012889344613182d69a03521c63a4b799a222de46808d3ab4df30ec1918b44b4db357c8b98d18b4a756d468c5a3989b23452b31d66317195f961da900699976474d299502993b3274665562f9a32358c1918b8c9e2b58bc78a57b98baa19e435e86c331413faebf2843a9eeb3fac9da90ab1eea123c85356e18872296453387d29a2334445bc50118d8e4a8cb704ff1a0223fc2b86d70d2f7268e2605c31f18155d7e4fc8269046e5b0cbaf522b9e4643dc9158fe4b4d719e450b86c6a30b3f6c8c2902884a309445d45a69893612647d2529b8ee24a6c7cb5a679ff6104c804584fb09e3f22559c5a5253e2aca78acf151fb5699689e905322521b5c83857af96e65ebcb005a238f46595ad0fc7831ad94f0e9e19835197232ac65d53c395fa45cc5834bafb44617cc5d750e586f626be6598ca119d6339c5b589af0f0a14dc9e1506b913647f4c0c50498cde687a78ad3b51e2908fe87f823ea07f41ac87c90e50dae41227ebcf57093e3f5a78ad03f06023c52d31cb7f17113e260c8818b1f115ece9d997b3215d69863f68268b4bf3bd4102428985125cbad2ed3b31e0a105c8025a5b84d25bfe35296feb4b3180c22b57b9882e5ee24b7d0051f3e44a4829896f22a1458e0de9162b4af2c641255a5588ae5b32d29c59f029969462b298fb33f967463fe87f10ee14c1e2cd9306a1ff0494ce84f858ffa1fc43bc4f81a57a3e1425390fe9def209440f87149b5f36bc77b841308323e02d27c219150169365ef887d17d9692eb1985ad32b1142e28599acb4935bec370979182520494bc88296b48f2fc4c068be0b23364646155a45acea100aaa4d9810f9a5522d21cb251af634846b89a41902e28d2c9ec6490c9a38bcc894fbb9fca426c782477390361dca7dbcfbb1f6e64f2c51c5cf267a5f1cc51591190426442b3ac6492ce968fe3cb8718ac3b5114b0e9218b47b10948ca5a3baa926382d1ccf2308224382d1bcfcf21024264b308f6cb46b4f14a8d86a1032d652eca598e0ae2f4864b8b5a33889627e45d747df967a2f945f787df17d968c68cb8d5cb45f1c244f75339a67207fcb4257699eb6402cbb48fe4aaaf11542299471036e071487446b98b36555a265c6b909953aa67548f9cb45b19f483f4ef5808a3bd2cded10314b145becde8c249f6f3eec7db84a522dd4f1e3f193c6b457206c83f5a2990361f4ab91c33b2e45689685f8f4103163e7ad11c44b1569687e33e8baeb43b3d2c0c58fb0b437530c1e6430b86165536aa6829cb1a708dcc695a198e5e27ea9bec5a50b3a16b49be516b9816306418f8c4aa20716942ce86289f67440c7d984a922d53bce01f8ef29deb00f40208ef4b42f1fcc3f48770b41f683ca9e5a158c06635ca9e5a119f3a3cfc0c590bcb41f635cace4e1f8b4e387ad04c48b22b9654618f8c0ea033303460e831f18c53dbe60e8c6306462d2a7b1d0a9276a3f727b0cf6f276a3d8480c8f62975f206cca84b7996f22ebc18f8b82b3ff06e40ce52478ed6491acfed101276a404a8fcd1f916a567ee87793b5200567e650a84588a0f141c27e8438b37b182c613593da222129c88458d3843216dac09c5ad32795b4e8698f7b094e43328b1c1b5033926c641189b09adb147c6b6458b828e458a1aac4930b1501661aa8058a13b1e4484e4a6d827a29b2522c13d14895b4629a99bcad831284b6855338d7654caaeec5c731f93a8e29a8ea293bf204c4ef4aa78dc2053252fc13d154d26d65338a5e926b12a449a479b8ca226d2146c79b051936e64078db8a4ff075493f53d98dc257720bfc17f27b14e460a59390a727051c9c9548f808a523a187c6e9061d1e661e498d288ef1e6423b555989f610942ce8403004e167c23f544b827a16da73ac20b1ce950462b5944aa7af0744a0852f9aab24be20fbc35727ad05ae0fb816a938b1a2c4e256bd8a4a5af2b31c1d52cc5) (q (ReplayFast.packedGroup 6 0x639ca8d4a61905e04f41548a8706f629842858effa502367e3f987fb115b1ff49f54509905a2a540ab8155061e04f417c8509115a17543b68d9f274619bc5d78e7b9cb2617c74648ad822209b41d3813d1cf6206c33e866f32c65134be398a32e0222b273dc3a7337a1ae49d199d1150a58fc4d281cd235233de32293ac8a132a5417c8157105a0214124808114da04440aa830f074e04f4122865505b21a0433f86711b3e295c67b85090ede5134be398a320d65c044d798f7276e66fa284c085010229b409e99d1342e26940e683150abe26bc21c837b014e3a5c2844cf7874e47eccbd8cf71be63976bc8829899ef0e9c9d199d1346a073487f98f4905b2a5418783a7048a09dc41682f5307a4e8c39ac33d027a211cbf99a8b00324f14b1f87350b36169494096e1150e0aa4c3387c70f2a6302416ca9504ee0cf418783a7027a091416c82f919ee19f43379a330eda51349949a89105933de17c82d91b3e20b466fd471108e6a2a416cbe7337e136466f8cb9160e20b467b4d9f874e1db4cd79931274665eca8d4a95861e0e9c178965b05ee27fed238bf1302a451a285cd9f1cf50c3e187850b05d60bbc0aa82e7067604f416c8e05022227fc4d28e5d30b21c54cdc8a950abe4352702c2d91c0a39763408f069c0b61646648cc1198e2bfcd238bf109b6609a285c30f05ce0c3c19d813d049238140aa808705de055c044808304ee29b42858e5d04c609849ce8a750aba3d5c77f85d52bf53d5eb8693232c893bfe7b08cce9cbb055c0438249010629b4044827705de0554039824505b26a2cbb482491cba5c34be58565352a19f43378ffe9cbb2d9cd218caf32ae3352285c2ef067604f432a82d9080e1a0433f86710e2a20bcb618e5d04c6098410c9723273a5be428590e49cbb3ffcd4a99fa9c0b0bac1874725b516211c3ec430f9c0a0c3c17a815702aa04f412282491cba021408880810e4a3d5c77f95528e4b092408884070d0219fc39287112a1a1b6c94093988e4b101c5228085027a0aa439290ff134a0734506855f014e604272ece05061e0bc417a815702aa04f4122824904ee0cf47ab964b0baa554c3e68a5f0f8219bc3e393eb1cba5ddcbb4970d33f5592e13b833d080e1a0433f882f3142619c3fd86a52c964e66bbb99fa9eaf0aa4543837b185d3c1e6608cbd198e290c6564eff8f9a19bc615970d315a63a40e64e05861e2f826dbc48d21f1348e9d98f07082e404a543d3992a090c3e039824505b2381477f82f902aa021c0ab808901066bc413b9a8b2f8a67ec7ab85cf1ad25adcb7b82691546036c1878d23306a2ab454388171b6d0c3e12282490d02619c1874f5784ee5f147ab83ccaf8b0924536813d048a101cbb4970d0aba1594b148a7514e61f34cd557698c8a482c9918aa49eaf091413b9a8b049229b4cfd9ab30d0220bc19e824504921a0433f830f2a1a62843fd92812dfd0c3e536813d05524f0cd5796292b420a2cc0c830f060e4c8c0554eff9c0a3bfc6b48e1f05e2507c96f9a95200643bccdf93b29dff381417883cd00ca0d34124808714da2fc4cd39a111679385e7ef8f57031a3bfa6d0cda11c2e36aab70d715327e11fab22c407323a1574b864e0585ee381294dc5d50eca652c98c8baea45767ecbb493b521ee3e0c250922a9c0b04f4122824902aa021c0ab8089010629b413b833d35e26a2c702876f0ece1db43208f97253609940e6986514ea5b842af86810ab94a6e19e826925361b940df9644a78750cc97cd0a527663f6a702c245011209dcd789a8b067a021c041824902ae29b417a8155027a0f34cc792f90fda206c9e18269080e03cc2b28e052e194be61e693190ee2175497c8baf35e54f0e04482f5010e020c124815714da6bc4122827700e6195416c88050fd21fb440d876b04d2036c0df8319278667ecbe289aeb5e764c4b665af1a652211c1e64ad596260c7456a5aef850a5c6c3f98314b5db066c0cc931cb58b6b1433153f9843e39d43cb820b1c5a087c10e97471cea007c01093f8b5d72f7459e831d17bd54fea9f824ab5d32a0c28a5927b24e2fc2d73dadb2f514a4602a85e525216b965a180b715c16b8e29e8b50b39b5d94ce652e1983231146258b47187e0c8c9705ae1a706306ad56c323277967565ce99d51b154cae6c484d71b013f8e4088fe310221d5a748ce91355a4caad6fc0e1279d6b5ed6b8f368f4354143d09714b5bb27843e85adbad864932d6cc691183d593eb278664b5af034406189d925314f6e29895b4a637028498d531fa63e09a2995ce9127b5034e33291ed2655031606980c513b16b56d2b843ab5a73cf42498ef8b5a3208c09e87030e1227d43635acf985221f463b5acd95ea2b8418f8adeb597429485a840b21856b2631c9572b58f2b84564832315e96b168ed8368b4d704f440e9a6a98173064625947318156b0e2b2970cb583028c0e657ebb0422b14bf55abf983a56d462e5abda1024ed47e74b4f8a6e2d3ad5dc6c10cda54c2ad0d2a12b420c52d5cc1bd037e01c2d5bc26f29856ad616d8bc2a5234a443075995853a5414cca4bcd8af24634d02949901c22f32d59cc3f188a3064cab8b46b3af4b9406c5839adee16dc53e99d6aeb702dcbad44cf899e60e2d58daab01b16abe5bc8d1509b62dfa563c9d9158d6ab611d85b6b557027c11e8652b553) (ReplayFast.packedGroup 6 0x19f43e287cb01da416c71792ec87331ae42b283992f625b744d08c2ea0b7145c33e866f0f8a1f2c076988d27d65df428596ef3445374e72c8e8d076e0ea46e9500d822e0f5c1e785ef05ea35a25c1cbab1706075cbcd4b17962e2b3c18e8b0e971b0b645c68f6f2ed92e3628b8b8d1a32688c6b1962f03a6151cd184b33962e2ccc1918ace9ffb0cf433e866f0f8a206cd198a5725fa18a27efd7ed01993f662e5951104093f2e6898d47063a2eea7e2c24505ce3ede1548a8706f53ece89583b91dc13ec608b81c383860f5a110c84704425c8a7c0c5e51ca13c1e90092d09daf12748a84dff96d6333c2948ce49b6f1e54ced47b78f6e172c2e09110888b2fc45f98bef17ca2f8c5f596950889068e9ba81a29b575db4617421bae0e086a65ccc4d300e2ba254aca950a7a14ec6254a9596ae14e45a3493f8e4a09da0d1c249034a068c49f8b97034624fc34096db18b929a6675851d19c9282e672851b199d120e6738b6b0a6a14dc667868119d5068e54a893f14d209140d185890906282c2518db69417120cd049106834732e4122824916ce282c0ee81a302ee29143408ca71b4314642978cf4948b2914669851919a92e9e1348276952b24fc08b824504920b9c0d28a9505522a1c93e8b970d0246e4128497392e65d3a54ac24515292e5e9018c5c84a32e5c1288ba69a1335fc690831f1a1136663738313037a65e265cccb9092e12648574cb9a1a6128c854493f94d20b6465c893f1a153516cbd91c705f1342e659917319cd24fe65c8a69022e091412482d905ce0bd40d28ed705522a1c489927d127e2de46d583191e0e1fcc9408da11bfe0c8c7c0493f8492069409e82450cfa19bc94491b91a1e34346a28f0709aa332c6cc8ba51a66342c49f99729997052426387eb19953e0669c84d51a6536ae69a8ba9064636aa783cf4b2b6a3ec40c58b829daf433476b8fdf21560edc9d94cb9849206947834ca7994e32e27abcc7732a2308a783c245257a1b9c7ab8a6904923c1ccd886e71a2a0b6417382f5150e6abc5bf91670de63eca783d2bd1eae29a409e824504920b643d286811f022a542c48fb309b2136c7838bf134521e544da99da9f673d2c82d901322ce56d483b894105fa221c46183269f03091495e86e71eae29a454a96008dcf470cb8a86e69eaf433486a849d21552d9e7ab852d0a6214bc5b3868116e93d5e5b8853d0a7633e43408cd48dcf0c5418986e72cd92a561738a9505513c5688a8cf89def2ef42918bb69a2367b4c7d4a6985e229a2665c7f30ff64faa54aca871f0129a613582710caa610439a4a458a5a148467949298532050c0ad45898b125c5239acbf1334e1612285c50b2eed16268e192728b0b2fbc5f68adb17821a34cfb455782565ed2187c3351251045e08b830f02ae155c3e687c70b11155e08b830f02ae155c14f82f5344e0b9c2ea82452aa6619c388950d080e601490f86db24f64a0452287352a361614cc193a333f629a47c184890e4e429a534d3b5332d291604493752d9a09dccc184568aaf3bdc98a4505816e041a08bc15702aa0c3c09e82450492141408b82e705ea60f41548a8706f61cd42ab8111236e4dd4c4687f1134a29142b14557b07a0bd4d1382e70aad1cd6d13813d048a092420398050d021cd407f8085010246dc9ba87eb0fd210ac94095a1346a2de478a4735b44e155e13b87351379045e0ab830f0492195454a811704da29a451e81a527fe4c0c0bb8557300a604c23f837b19662c0c6758ccf194233940eb831f28ed29a61878505152a045c1368073027a0b646658f57027618b417c9a4717e23edc53487cb0cfa19bc3e297372e45332e32a8681027618b4d238bf114d232cc5818ce9012625ce4b986b294d350cc7d984dd3371045e0ab8155027a195413b8111280204ec8db9375311a0be43f88517134a29a41bd8e97022d29a66598b6b19d633940e98a69232d26f69d18c2e8a0b0c3ca13830f1996689c28282d90112091417382a9150e0dec03982771a22690c1268157010e09240418a6d074e055435c929f2ed226f45bc97b31fb126f609e96292b42158c4de4d11b5e26a2a665c50502ae021c124808314da02240aa830f00e604f416c8a9504ee3d5ca19837b19963d847e2867d0cde207c2c387c52d863444b914fc59ec2604cd75966d134d3d86b8a962924e53d5e6598ccf160633a45b58093016e6552665c13b05f12a56925830e8a0b055c0438249010629b41d3830f027a0914340931524961fa428282e705525684543837b16f24f0a282c30f24964dd42a386710cfe1a040ab80870492020c53683a7048a2a54a19837b2e2a1414d754a95996629a49e14a61a01a3f147fe86d71f9527febf28fe4915b411c83390e10dae43b2416cbef17da2b6c5e09063167914263208a588a0b04f418a83130a0a5be2187c30f0a120bbc17383a70c5a27fa284c30f074e04f412482d9152a055c4168085010229b428482f5307a4e8c53088ad053e554cb9787c10f8e2ad473d8abe915b0b641878a9502ae20b40428249010229b428482f5074e60f49d18a610222055409e824505522a1c1bd8ccb01da19f43378f5725021fac3f988ac9eaf0e9c2859a351d1a674a665c08102ae055435c951b25021ff499a81cd21fe029c6654a61874e0914340867f0ce22984c3387112a1a)))) (q (q (ReplayFast.packedGroup 6 0x67209ac5651a2204d4d284b1b98c6317460e93a71695298694087fd199525ae8e1889b08051d7e30586b312d61d7a516cb3d016e2b6a50cd6ef14220ed41dd8edc942343cc1db8ee893731c844dc49c3a2e62f7a4d6cf8327663d6a376c68d12991616d4a85848c834ffcc5445819b72202c40a8dbc81eb03d47984507a9b21642267c06708b10c4e9d990ee83871fb450c41359a46440208bc7ed0bf903be3f589c280db03bcc208249022e01b407781c30b0219c43b683d70ed6175412282d90dda5db432089a12dde04d4cd7827f24f649b4ba8844d0872145c09d8ca709b2342a09ac9a10eda19043b5813d053e1c1438691f5157e133cc0f81350a8e06cc1898f86899f141cb77976d07ae26b46cc84ce935b1e8c4d6854f347234124d6c35d034a2de2283c6e70a0e1e8a376c249022e01b407781c30baa09143769983135a64c4cd7813b009a04f451681dd142128b609e855f24fa6ba24d6c2f501dd1bb6124811700da03bc0e1876d07ae1bbc122865505b2607c17a99af04fe49ec64e81a50dda22b61ae963c8ddb357c68c96631ac516063b2876b31c2559498c41c380da03bc08b876d07ae1a042c081c318551606340806d01de1c2c3b5876d022e04f4320929b1341070e03680ef0ed604f43e686810e161db408b82490b024a6c76d81c28b033964c488dee83871db41eb870b17c103be0368117048a092407795530ce22abc2ea871124f6619c9689553080e54340e1962d0b021bb4bb6864113425954b4398a12ea2113422189ad11591bb60e1813d0dda660c5309315145929867b18a61276a40fa2c0c407105e60142c0976d2dde2de426e8b7e8b0320bc02681c3027a1bb4cc18581142328740ad40ef822e070c03685d5027a0924340866f0f9a1f043e3858301de0cdc13897d7142263042674a118b061bbc50897d33232355c6ac8d55304e2c6a508d8c12eed03be03685d52c5a045c0778a10945b3bfcbbb40ef8db61c1c2d382492aca557407786a6942301b43e387cd048a1754b16900f0f82045c0e1813d04922ad40d285830c5a142c76d976f2e8a42f24d6cfb3145a1b42376c1a5182a3dd46d546e5a76a22b2353c27704c617da077c2711d6e03bc2fbd7db05f1142e2fb8abf25fa558a1cdcca7099a32d4651831f19e108ae97a941283470e6cc4440cd9cea2ad2036c245022e08ac285806d019a1b944d081a304921a9c4238739150a5db4b77975d0dda09ac134813b037e28f44d646ed84ee0d3c9259887099d1b9617c862d24962842353c13d0cfa19bc3e5977d14ae513431493090bde374a320ce591d1a0edc1da8ddc8a13367c2634477a0d61592066c06d04562f82036c50b0456068c08b80cd04d60be403683cf027609144239a8b049211dc0ee83d70c36636223bc73d074e04f42b284070ce20f5c7cb86c9245501b6066850b045609ac17c833d0346045c09e82450caa0b6433e86810cde1f143e59a3314ae4bf471786a500da07740efd8d9079d01b6342813b0bfe145c2ae83cf238601b40ad81cf1a165ebca1940cd822e033409d81c2819b142c11581a3022e04f412282491f620f5c1e785cf0ede1d9c30d95630c8216dc23b86a70a12077c37286e928a651cc06699692ce1077e0d18fb1022e0f5c1e782492ac6173c30d813d0c8216dc23b822b0a161dbc3b386a70a12153c0ef87f52ce654cc22886ed316665a497b41df827a0f5cab1861b0ede0f3c0ef8b1db08209da0efc1df2e7a60e47e046a78492558c09e956f0d4e59ccc599969171911de30d87670b9e142c11581a3022e04f41228249163a15942af93a923862a0c23b8e2f052a54cc376839509fe4d9c026802e963b068c3b3876f022e09240268b1c971b4c6409e82450cfa1f142a893090d4e4fd48fa84512ce24bdc3764b1da63204f412282490cfa1a0498486a70aba11442268a15072a11dc53a94b28a17045c28581470f6d142e177850a8e73173cd3a450b822e142c39c862d14235dbcb7749adb4a61364cf1450b85de045c0a3850b0f6f07a40ad450b8a1609ac115826d0e723812285c2eb0a16045c13b81ed028e056a285c739022e1edc28585cf352218a2285c7b7022e1ce411582450a16133e26796ee8f6f0914115850b0e720b64177977730851a9e3e29309157e1a9a39cc11707ae0f3c2f782ef25a11b562c491c68a171ce437391c688e30154864422b85e208aa1ccc5ed261108ae0d18117048a092432a82d91f8a0e6433f842b201a11c411585ff0c5209dc2f784571342356c68c8d612a522c72115c40705b209dc1268457045634646b08d5b163a075c508422baeda59fcb3c9687115e1edca928205011e22044448887112a215c4b3898b045e08aca7990eb0b2e1b52238d00d307a09240d18399022e3adc7ef900d0d023f1428b82450caa2e342388a85342e5a044d6831916f25db468c8d611abe27146ad44718492045c75b82452ede52743f483190a150e6680681a3027a0e6413b84710c5a3ff4cde4471834640347e28117048a0924238905b20d64c4c3f48c2f28e64064bb6506b9bce28f282dc5632386142e5bc8daa88e3068c806839904ee3f1428b8117027a0b6433e866f0f8a1f2c7fe9315357e11c4c72850a88e309dc19e85170aba6afc2858ccb08e24faa1ccd00d1f8a068c08b813d04920b64bd092370732) (q (ReplayFast.packedGroup 6 0x21a2534c6810e2925662e089590c21148e5348da119f2148c679504f811e02448274da58a3614cc6d24fff8cde1f2cd164eb79ffe5c9a751d5271d6d329e7518ca6819b07ec066430b814a0c2a8cec6a3349d1a861749a1884cf019c13341a38d42068a2c0c5770b01465e19b991086131f841844e53866e394a0ddc33b037545e60fd95c488eb167c23a401d83fa0072898c7fb2f31341e3258d06a22307fca6d4c8983fe57b2217c09f085d2aee55d8c88a1d70ccca084a8d827a2a32872d99d2ca5432640d96f09def0604b4d4e3bb4ca42fa537ce3b14de3bda534ca6919cd4176638851f18e940f61559084872b0fc41ca8fb08c8f2a1c32396ac8daf40f48469079211e1b5c82e50b9811e45e285bc03d292929fe53f9a2499ef6964d454a4599ee6b04c8e4a0b948a282c67350b1810629b26cfcd9f256e0344a634c9f99b232bc18f8c9e8387070c858806d0dce078412481a522c65f0c0ad50b1838604f41248d9f83ba6b5c95b93ff1a8b021c44dc083005d20b63f58d9e838735140e1826b113620b2842d05f17e1351644d8d450555417eb948fff2e55070e44d81c302be01cc1558be317da2b6c5f78b3d204f14d4cef4fff8ea21d548aa4fc5a3760f5a7bed6f906313aa6bc290f29137492ca13908503d2604c373815f010e226c37382aa913704f40ae81c5038e051c4ec9aa1113666c471cd07b17e1382e0a396c32e46098c16a46d58daa475a6c5d0ff0529357e7ff94512a7244c26a2c6e71a8a09ac416c82d17c5351617886e6995359cc2614ca79952362a373c6e700da10c49ba81c28dcf1b9c5d5d38500d91b9e0e1806d0dce10c49ba46e7838604ec0e1806d0bae1b9c470804917074d343db4b33a16242e485b905f24ce409a4d7c9af1f391b9e03686e70b42070c12282f505ce07a49ba893f08621ae484297c331b526be89d811f20063cfc70591468dcf509c0e14483839620048d4421b876644620e1c06d0386091412485d70caa0ddc21384310d020d7c24182f505b218b413b824d08ae2ccc3738ea8838726bc036843106be086c0e185a1048a120e2418277049a25ba4d7c21b00da070c12282490bae0b64341981311c200645c181a5135e1624c4b90ca935f09240d282450caa46c4cd88ca7135d2e0e0e18d4484370bd410d4b33b34a25bc53f9a691c722ccc5d58b9f0d162e0a10dc21b1abe3bfe12481a517e2120c77f9a9525be4b4482d4eff8492069477f4ca7849206942418fc51efa128486a421b8492357c0d2806d038620bc2d08245027a175c10d87f510023c1c13b824d13f20a34754421b855209246af81a500da329c1b88671038620bc2d08245027a175c1738277067a605c2db90c905164d84183821aa19309dc19e824d150e20bc14e81290a1e1e8c7838ea9b34a6abc7544fc589064332754d0bf20ee2eb2653c2491abe069465381c3048a20bc03685d72e4a1a0c7e286b925a23aa2653c1c3105e01b42eb86830552329c1248d5f034a604c12290c923860a2c865c47f314e3e7c8a8913d13224012864d53705393f1632183392362329ca3f4ea9b36236026afc1c31abe01b26c0d07717e1357e2188d45849211da653c33b058a4c620e1c1c304ed2a1626d84d11b011f7ea3996b284a33f6c76a90c51f8a40a2110d00322963aa489d41c38cde04f403685d7067a070c1109a2914ce68ca110c22100da1a042eb866f027a070c52b833d26121a9428b82490caa2a142ff950124fa28f43ef422185ea070e1288249044209140d281c3049a19bc340806d194e482c6514ca785f26a341608bf1194e41da128c249044209140d2866f0d0201b42eb81c3049a0b9c6a2920b04d266944b781bf34d24d041284d45b51a211cc4c42218cde04f403685d70f961f1411082f92d865c8c97e86a72d5a0b646a2850bb52a6932110c06d055219bc3408245049204f411043a59abe3122110c7cb067a1f1478385d72f864674c4c80150442142cd4596ad19960e927efd1a908aa1a841d1448d9fbe129c2468f9aa15f120c85f50abaae20362853c063147141de85e90c10e9a431282dd1510e9a453207cc457298603e281fc4890942432a80ccf77091242ea6d5cdab201b00ec0208f049b573d6c01e8ef894ff36ac53f4ffd9eb6400424a900a996f3f7c89e84951f3d328e241896e9937328caff8cb49233326c65b8c99123232d27efcfa52286123c8a8426784ce08727e2c5cb0fdd327664e82f89f8343a422d4fb3837e1164c324fb181ea1162180cf41200a0c0482943f1805e03d41f843138626400a7bac6cf1d793cc67ed81911e093bfe24191449db717cca8d4ebdaa22080a705c5c11c153ade09e8e6515352ebe337867d027a2eba3ffc7ff172d3816d4192269ba7646c17c4db587723b0a53eca7d289d362e6c585291b6936ee2039503358536e6a9e95569b57063c0c88ef89b331f04beb4d858f821f1cbeb4d7d8f821f1c9764d758fc64cc25b3cd85172d120e5b38482977f07845364bad975a2efc298853d1b75358e23c837a9ac320443ad4d5f96aa02dc5794d5b904a5df26abc03900863af26aacd7d339235d2691c6b9248e554a68cc0c31a0b03440174cf18186034467840cd8f821f1c38380cc99e307748214ca7a01e6baa64ed6c30bed03e622a845301f25e325c6d35b058e664a5bfc1bf036e) (ReplayFast.packedGroup 6 0x5160f2815b02860514691973ca3eb05244d29978a3b71e5c40f87d08e331ddccd08718a3a33f1c3e18e28a38b515c23d8dbea3772afc1d151b98fae3052892ccc11966339c67184d310f9447ebc58fe4a22b30645e58c3d2ec2311282ed05d16a9413e3fa87d098b31ffc85f42bb98ba313460e8bcf18b230bcbce881905753ffe3798bf293771f347ff4311a5b2092a052c0a51376193c18840ed81da413a865c09130dd329e653916e94e711cc53950afa3f22d1283fc5ab0b4618a24d2c1e5134a6422827c7070f861f24d42501f8f821f1cd42491192224712807c1fb00de00ba7fbc5d92be53e4e5ef92af17d93df63eb900f2f113d7609e8f7c9e2b166c9644eff8f2a4c121fdc3fb0ab933feb139a22857b367415e8cfe9cd75b3cc5a4e53a49a1fac9104e3b8fe250d2705c5c30cce476c8e84cf5943253744d04cd98c16591a241ccd9090633d266cccd92de633526ccc24b054208e414e4d698c5a691c84a4d5fa2e209a4d4596ec9a4704f40604d019e1206840e081712f5a69ca67cc5c10b7a16ec80f4cf596ea14d467c4cf39c5e18b2667c60b304932a68aa913f200e26447d04ca790fa3402651c7f10ff21f42620c1cd21fe0c2a5e6d125223e3e4c4c88ff6977b312426b8c40975f45348028f4128b2414a0bec17d32091e9e35587a6971b2f7c9de8bec8df74e3437d4b6794a25f9a4edd1fd058a635a16bc13d13b62e3416b4b5f8d8a59d2559c1d9179929a687a844f1f45297e2038564826f514409b4a0b96fe4afa4e0ca0b1a15143e1c89a7087ff0ffc28746a38d463c524d7cb6735c631da489c02f0dc7020c82146dd957a295c97e46d7890a3d7208bc7eb022d1b567ce914719e6400a353ca6b2df90c4e7ce831321de124c89d46a39cd6445428d8cf48bd7329c3718b9b177a149c5db458583ae52a40814573a4fa28f2241c5330a7e2dc2179c1d92799070e65788d319a905366449800826b04d46738cf90a72335209ac135199e14bc66c41358a5a14cc67540ab848a092405581350d0219ec33f806d0862109c0a681c326ea0694a86813d30ce52b4b1686d4838702ac17a8135015619ec03684310d020534c0f8aaf048a09fc93d8249034a2aca0a6c135015619ec03684310dce07bc0a682f11dfd053605581350cf661043734135815604d4139834f00da05340e185d704d60cdc09e95530f9a19bc3e08d9903de0bcc38385eb15690bceaa98655027a1c5c0d386df2aba32a42c241c38bae0cdc179876d32962ebcc4c414d826a09ccc2081c2826b02ac09a85d5029a120c36186792f7254343fe81b9038e3a3426391b718d1120e2ea824500da09dcaa988e10cde1f043e38049271e120c066850994be09a2241c277067a58b409e81a70d4e200a0a6c1350baa02ac124813d0ed61db43b2814d0cf21af4c4c82f5270209fccd799310dba1b8493685731382120cc4289128907071c1eb8b5f025e28f40438083090600bc2b28e5307f21ffa0a6c7650eda1dac09e827719460cf4bb88d22826b02ac1248245027a1b9c361867504de19e433686bd0d826264bbe93810d460be409a88e1310a49f448982a9003228f4c0b8477029a432a09ad77d074e0f5c7db82a902ae021c0418155150e29b42848c6902691a8e09e977d05b20b9c6af850a8457434c86384951ef502ae055867f0ce219ec340813d0dae08ac4a4931502764dd413b87f130ce54342158431199635a4d2a422b8dae02ac33f86810456663436b80ab0ce219ec340840704560924122813d30821c3438282770c364b7c35192852ffa09a42fd83cd0862109c0d2930514fe29bc7a09005209e42da36bc2ab0455191e4d790bc815708ac32380ab0dae1b0c33a86790d7a4e041558711314215cc6348e8c8daf191c055822b027a070caa987c12fc61f1c3838277156a0cf49008abf0799191e2eb88e1010e057a055c13d3576610413b833d0456091405582ab0baa1c2cc7086b92e4a540c3218e290dae191c15040ab827a6aecc20827704560924122983b2cd6098410c82170556624c0af99d9010e06cc05586a08e6b663415546d58ffe38ea2f5cabf313108ae2f586d5045619ec4a4826b0caa1cd236ad8410bd708ac33d824504ee1b54534903d1ad24aa42f58a1daffa09a236ac13d04561b5450e82490d6204ec34082451c15405e13494f926c128760af8083010e19fc3408249048a53ac2158a1d02ba06cc0db80ab005e56340974e0b84fe49ec559d9b1215d1b56115873d0ce2101c12483a7027a1ddc7cb86c902be0f2c915422b8daa08ac13998412fc668ea115c6d5027a08ac36186790d7a4e04d5d945f2eb215ccd4a8e8c84571b542ea8245027a09dc5599549347619bc3e087c71c163c2c38b87c704ee0cf436f86e10455379e360953095671b542ea813d156619bc3e38a5719452aceca586d48daf115cb6683d732f2471c0e28ab2845749b4352822b0dad328e09e994b04ee19bc3e096968dab04f436a86c30cea19b4360907f21091cbe05199f88dab070cc2081c3027a1b54337867d10362e6236ac6d504ee070c12481a5303e1ddc3109503049a091465146d584ee070c3bb93a9027a604c7cb8249048a1b540af97fd15651b562f4872f0daa52bc2b2855b1bce458c80b4e0797ba2fcc18f8bde9b43136c2688bb299e717047034869909e))) (q (ReplayFast.packedGroup 6 0x17bcab8845a8e670d7c09e881d0cf21f5452887d7318e04f440e86790faa29449aa921b27e61f5c2e889e10bde07243bd86971342239a34bc679103a486c13a813d26aa590ca6886972d5e1ccc3eb8e3b27e61f54bf085d1133a29444d291d503ba11fc2029287254a132cb6296e48e6709d440e867924361a5c09e8a170e6653446838e490d611ccea68964305ea0b9c0ee8155256e0b243998d07838209ec0568a3c8e673c240ee95b3335a092c6df8d0704811a5ea68938d04e619e440e82751c425c2c17c82d7067607740a392b70592073497d87f30e66507c95a42d79c4209cc13a813d0ff6200434d81c901821a6434a8697157a0be40a381dd1ee6066406880c335da0b5c010959b04864a227b9c1dd028e1a6c125930321d1388640e921b027a388440097350d36072434c97191c92485c5f14e4984ea066c0cc80d10186057c16496a49c433ed440e921b04e609d49aa81dd1c42167c30e861f0ba2645cc1087f31c924e840a3829b134a0562724c2751e16057c2cf89a508fe424494096c49c433ed440e921b04e604f47b989e11c925c8c7104e49903a04f4139921b1f6a3f1c7b99add03ba16b4a1291d1038e0572710c81d027a6b7455e85b7324a18ac78586df1cb20e9c7108e49276612148484f7384ea04f42d285a70c2e3c542f8861902be6b6c4d28f0b08fe3dcc5f34fc79f6a207409e87d71c761f542e8926d14ba1c5a7dac81d0d8d3ea62e394fa9ef7174c92c4d239a460db27b8c03d2a46479a003c0072bb93dae7ea87550ea240727a7c59f0b36572236bcf4f093e1b5a7a7cfe709123d6235dc81d0ba21f0433586bb2aba6a3a7a5d89906ed3bee0b493329db7082c71681fb345d3af61ed885b11f64d2a746c36509ba0f0a741cccf012539ae1ed934a9b77202432e983e9b33366440a96829b3331cc4078c749b2f299cae94d698c7208c2691cef51de5332e63b8c0f16a232dea35938289f33a0c27c8dea994f172c75e45078a0e260253aca7522c9325620a99f083931fb40e44a7594ea5a748824b97a48645224d7c9af172d2ebe22f997b17d12e368c6810694eb105c20a8f4e94df200c162932494db4a54093815c941b00dca5a49d39f522a1a267c55903490896a9684cf0449269600c802101151d7e33c806c8593017c07e421f8592087a0c9c1d1016e064a2f9dad917ed17ae61295b518e516ae2d58efb343916ae7bd8f1d031a43322abc7e52b51123621a84330fad0fe682d914487e7175c03643f18be648a2188c48d196d0c0632e875e8577365cac48c9483cb128c7cf41978c5a440c83f85cf267a66f452b930882ff387ca0f40859c0e02120a2d3bd195d021609a8b8c810305140898145010a020400e81e514d9044626e8bf081db2fc466384db198103ae653984281831fb4827408984da0c4200ec1e5003a071c0ae827501820514044862d0e7a00746f98e8d03960cec0f2983d0eda39744e940c183ca00743f891b71d1a051404480c11f0a5dba060c14501120074746827501826744a70954304f602b40368fa7185654fcb9c40c1803a3a340f287f1236e0514044976e803b09b400e80c129a20512060c14501da09d400e80890c5a09c408881e51be6021483f817d01d647d477e8a0d010203049c6983b2d02440c07f82ab0ba21c2c6cc824514b236ec1f9817f14fe29bc180417d82860572088c01d028a03b413a80890c5a5a0483f8df3010a0794088811323ea1e6477e817d0ba23f1c3b187692d92200c8e887c10f2a4d1488598a71a4630fa0bed7cd06f64e5c15d40ed803a051413a808920fe440c0f2815500da0444089817c803b09b42ab814501122694665814514ea04449d180ed23fa155c7f78197134a1ddc38592852d02044c04480850102079413a80ff02ba673c0de81432eae00742d285ab30aa0fc41fc83f331c217ac8858bae9a473ed41ae90a32c7a45647a592c5220103b653a93a3134a0514089855704e20224042808103ca09d40ae8f25037a050c0a48edb278a5d5cd1a85a70b5661541f883f90556619cc4680ed203e629c88597a53232427a53ac557134a051404281e514ea04f4c2a8777004e4a14950870503ca6764c5543f38abe0fcc2b24a75828a02242ab89a514ea332ea7082aa94eb051404280890aae269413881e514ea04f4c2a802702ba3c940a497a92abe30bc7b58f7094eb05140448557134a09c40f2827502ba3c940a497a9054e62fcbf89094934b155c0a28089010207949018271134a1ddca7093a3336e66840ae993102920e8a4d2c1450aae07940ae81471e16022413a8d6882fb05f40e64557828a02242ab9431019e09b4042912306fa16742d18d2302fb05f41884557828a044c13a806d028a05540f2826d0aae4e8c08881cd027a05f47f580892c7e166c04493c52c7e5b1c2d285a7134a332a2abce6b04da09d40368145011202140408d23027a29d40be85571fd7092c0df922a8aaf09b4178827500da155cc4693750ac63fac125455784ea01b46178557053e092cd0796152e7230aa2abd43306f646e42ab97390ab939ae138813d03ca09b413a806d028a055404480850102480c9d18111298607340be8e6b05f247f4125922b91d661aa735d9c3267239ac9e280a71fbd480e0a2808917c147f604493c52c7e5b1c2d391f49a4705140f2815527c5) (q (ReplayFast.packedGroup 6 0x358e21393849a574e04b624d078016574267cc5c70fdd328e2ec95c09887126c0c780049797172c92d4bbf81020f24bf94ba780c6572a559c5c12baa0ecc96d4a698b824b6cb1d4a678b825512506c0571419284e35f8fb09417109c1bb408b8102022a4e0c67b00d9265eab5928f23e1258e24f86d12382001242ac08f232221544af94ef017a0c84c7e48e7967a0c8c5ef471b91860ca236ad95501251a863c993aa8ae74d3c9324221827a3afc8b141df809a3ed2081c0f526c5032e0ef81030156032c75d97c32f41077e0ef82210bb20d2a16bc9f92de908860ef84cf0bb22384024857283bf077c90982bd05ae092c8b180c116fe1f5cafe91a90d421cf48b19871009a4d543d281851e96132482f86d50b3e0884d4a81dd05ce190236acf4b09925b7a350d8710d410b5e06081df16fe1f5cc38824b2bfa46a48b182d70d4345841e397ba85af077c39d916316fe0af416b445b99f2171c8a942d7b0e20134af78bf105520b5c2cf8f4a85af0aac17381dd1e121c020efc7d730e201349dc9213027a034406191cf03360af40c290430f7e020c23c802f0232077c0269355057a57bc63441dfa2763e748a584950da9040e3409384809b0134124804d01a2077c061813d02061db4a63410382060b5c02680cb03be55ec2e8813d322618b4b5b92c10d2a3f14068813d08b606840418a6a88b7032c0db81e1049f090c5d341df99460af4081804d019603443eb8199033604f406189d903be18b41d380d72426644c90a8e1f0a2e030405682d726aa0614ad997fd05b25eec03983c91d12114cd76802f0232358c135824e857b1facd05424f82c604f44e08a691a560aa479282792e2a265cb878aa3020e217c8c588b1119a0af4049918f1a69077eae981970ff2495c0ad4197827a365a038c26122f1013608180710c5a0134044c1dd010e42c2026c1970b3a173c8b1810300e218b4125859b05ae013451e8175027a06cc53592d904b6093c0ef4071832e173c2ce859b21921e5c03880892c8101c68b181970b9e092c2ce859b21921e5c38d86210ba21f5c28b921330e2180c06082d702064d548d480712c7e0774737845a80e3458c0cb85cf0ba2484cc38824b05ae040c9aa804d00e2007c11a8bbf04ed01c631085d10b9e092c2ce859b21921e5c38d8603018246a490b87f30b3e0904135825b00e25ac4c764071809a1f5c28b807108b61a8415582a905b26654c648d2a8f2318b4399c0810155065e16b810326aa133c0d28e0d16fe1cec28b896311ce065c04097c70e66092c301845b0eda1ac222dc5ff0182116cb0a83ad99ae335466695eb1601065e473873b034a133c08187910cde66041d681968f23239c4b182d71e6e1d9c026881b034a145c8b18b7f1c1a04f49aa82d90eda574cd6e87910be217bc6b18071177e342a473c963034a145c39d916316fe383426782d7020604f49aa862725825adc0bf85ed0bde4c244738a0a92c7069428b873b22c62dfc70684cf05ae040c09e93550d2e0aac3af89630c4e4b0447385ef141701340388a6b1479258e08181a50e761a5c17a82aa91cf5f1c04085ff3226189c70f85ed1ac667e41fe9217164a35c46bd95eb1af11cee0e099fe875b206c09e83ac8e6702ac0cb46978f921f0c38592010c4d0b5e2e9834b29a20b5c79b46958f921f0c9369a8e85af174c09e82d710361db4c3895012a120d2c1d6ca672f4202ac3e842d7820618b4a6885d306960b5cbd080aa85af174c1a582d704950d2e06b80d111c10b5ea6882430ae5040e09e881d0cf20eb40748a510faa4ad4081951329a215ca081c10302be040c1d680e90c4604f452886190c3e0b5c34a85ad103a341c399834b1005040e081826f0d2d1cce09e83ad01d2294431186190c3e0b5c95a82e728490b5e1398679103a04f42db96af1c420b5cb9182f88207207433c813d075a03a452887d5256a040c3119513320e282a081d355103a09cc33c921b075a03a409e8a51256a1f5428b81030d32188c6839925237a49b49c9834bb1ca608a081d4210d321bbc30c862304ea17fc09e807307924afccf080db037e072c5bf83d9153664948de926d015a1c7439d97fd1b7e0b6422e873311ce075c081885b2316249c466920506961f6c40984f11b65239e5778af31032633c90247339846309c60e925515c110be40987588207075c08143ad8cf2207409e80d70ab261c4b9a917f27e61f542e8877b13c2092c2f7826f2a7a116c39940e9aa1210bc33c881d0d521e940748f8321ea0eb472497eb21c218dc7f280411f510eb60c2935504ea09cc33c881d243610bc13787a501d243d4354866512c6215c61f8c2b1796310c60c8c4515ca146426c911514262acc01994f281d309d49aa842f04de19e440e921b04e6239c61f8c2b1796310c60c8c4515ca30f434980e90a3213640ec881914260eb4b1248e7a6aa10bc1378679103a486c724991711ce0d94ce54e49885e09bc33c881d0ba21ccc34b8fa70f86057c900970b0c55358eb3e8d62885f1a6433c881d243610bc5bf824b0c0646a2217d5090d322074056827b085e4ad49008e29269138ee2e395d08e771cec23c939e885f10bca8480ad04f6066c0cc80c301a21a6409e99671c76073422d8ebf352538ee13a9257271d10be34c8679103a486c09e87d70faa06942e889e1085e) (ReplayFast.packedGroup 6 0x3a20fec1fd05ad14962928efa9b4b14b46d2501d903e40727afc6811ebd45660a195748ceb019cc9d417982f266ea185c12906150fce33a83f2847f0cf411f4bb9a40a2ee288ac5d134f1442609e975ea2031714d6250b188326b4a748c13d1d212a2619c947e89975edc26544758b6a11d200ec01d15113dd62e58f7492d746c44b550a38bde5fd2245c35d0915427e2e89a7ca0ff07f4c69505b83b25284a0c87830a3a13c2549c54f1525413e2a997eea03f587ca28501d8f2a5c4a7ffc07335ad041605681049fd70fbca584fe7890a107a3f3c333100e1c843f34fd5ab5a1d62397c4030e5e0ff27e3d00731723fd27b9c8e717e53d7e3998c2a8dbb206c36e9a2a9e53671c8cc4f21a9ee01b24e4c0ab13913c2608592c321413bc608c811f252a44fa74ec03700823b0a746c3bb1dc1367e6cf88111026346a6cfcd6b1032347a6becd7d200e16fc7f24d7d8b8217348794d5fb3aa3442682d24b04ed33c69428fef0ca52ebe01d9903031600340994b5f89d661ba4e8c41301224c3c8e9863708263dc4295936a9363027c09e80471d462764ad9489b96be64f2433c6c100d920c61dc87ee8c4b104c89543998b9e5aac31283990d711f861058e2d2a4e019c03595b2844b39d411246a1af0604c232fce112cc23a92304ce1103163932034d171351601a46af46058d3e1a82293c33d066e12de040827684fb1e2413e94388963063c2528043027249ac1b644638baa1aec6be4461827a33c2228c08131790fee2dd923487eb077409e8a3d27fe351493e409b83ba04f40d081a524fa026c0b8804711350f7636b8f5e828b051466a43c3827a07746cf4385b516090c8b1429381f609da123c1dd010204f419c817533b2091c1c2829302b63c240ae8e890ece0f0c1ee86212fba186c0438e2f221a0c1c01780f5226e5ae4adf43dd810207740ba833924ae011c98143c3827a188c4d886990d36475407e43bd810e18a21c2c1dd05ea0e12123c1dd048e0e160ae829383ba04f498192b701a22762123c293010207741c281551e12091c0ba9453034245ecc6b93150ab50a4e0ee838502ea0ce4744813d077a0a4c98192b71a090ef60ee8175033a0ef4d0b89d0877b07740ba9947070a0204cec82f5053226940d0802702aa3c241239453077a470c7f4855a877b0ce418682332cae0b2422883cc848f05d419c813d10361e5c9fa819d0142091c3e894632cae294c1644387870e31dc2938c44870f146c6c3438583ba04f467893028027004c5f042f383ba04f4a298e9d018a4c0a0b6d13f1f4256648a940e984be5f2205ad3cb2511021611185a70e0101de1fa83fa80273dcc5f183a700262fb45f3836517c64d545f98be70a72077403b854b17d60214c63871501d243e436f80b481d311745d7408597c603a487b8373010903a65f3813b30ad02d6040847f08f2269448b4085a1ee45741bb93b9270a55647904077a6aa4cec38a985722cd004e5f1808115b63dcc0ec8fc70af224e447b81dd17ce03a45f8807708ba65ec5f4845f08c22fac0bb918317e6004c32f98292d2101de0748bf117c62f9c1b2808115b63dcc0ec8fc70af224ec48a891b0aee077425586ef00ee02145f4872d029205749f280b185b26932042c4b3097611f49758bda80ef2f8c0408adb1ee607647e38579127603a45f8891b03ba65ec5f484bb33b22f6a009c0e917e22f8c5f3836501022b6c7b981d91f8e15e449d891b074e11741b9997b17d2004c3488bdb307645c486d401397ce03a45f8845d32f62fa422f8beb08c60e9c1b98bf310162f8c1b2808115b63dcc0ec8fc70af224e447b893b11d2481c2bb856713ee27cc1c38385096e05b40588077016a20c400983c3129e21fc30687810d0e395c4a6407781022b6c5f180b117ce1174cbd8be908be2fac2318bf310160d942bb89f713e601dc009887f0cb20bcc1ec9841274a02120b6cbf317c62f9c1b2968f083e19741ec8bef274a09cc04240e997c62f9c1b2808115b63dcc0ec8fc70af224ec4748577074e1cf40b68e8d077a3ca403983812a123aaca0f80e91ffe3bc2074c3a70e7a03a4316416d97ce2f8c0408adb1ee607647e38579126e249cc06816d0dde3ffc40e83dd13ba2f74b5492e317d50f767ea816d8e7a2f8c5f3836501022b6c7b981d91f8e15e449d8915074e12ac22e837302da2fac8c1871521ed05b65f1808115b63dcc0ec8fc70af224ec48a8be706ca12ac22e88110962047cc06898511d206144fb89f308be11945f4816d33660e041398b7b17be277c5ed416d8c1218140ec8579126e249c49d898500e601d403b815f02620b644338d61128a20c43f083dd02da13da7eacbe317ce0d941d38373092a3e0a794cbe317ce0d940408adb17da3dcc0ec8fc70af224dc493893b122a23a41d38fd51d1a0ef41c08fe7227e0dcc7944fe797ce11742558fff0aa22facb8a96a928122f727eacbe31f8e0e9c5f3836522120de41b98377277200648af859f283611fa7e3c52d17cd3dce7e38f7317e13f1e1d38fe92c153dce26e8be6843f1fcc3f58e75043d3cde56d8bed17de57dc5e04ebf8d9a573275dc06d1c93020405593849c431c2c0cb95d69b2f04f4385947c9af702b4a0e4d79a50a3fbcb8b43eba61e222442b8881234600f431b809107d64dac05e84eb2b2d35c69d1963f1431)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ec6158533186932565fd82490cf219ec8354bfb84920692509d16f182d261e04b95552e59230605594e500d9155ebaa860b0aad21fe2e08f8090d31c1c38785b690cf025c0ee952e9003051c8ef47fd83d246aa3fcc04923a1113e08c844e8fe354f47e04779827a420a37fccaf19ae3334d208b008ddb127424f8fa48d9f29acca3444f830a113a32fc4190f5e1bfa31fc0411181149e64a912d0812453a289c0971f0e1c5227cc6c50d7e1b0409e8a1333c2116402381bf04963a4458c4375812e6492067c5d30bde0f1431440c98ba6032406788e0867b098c9c3433b8a8e4dd219ccb311b5a47f469c4337a152434493b8fdc85af14a44c341f7866a1bb20e3cf6b202a3f420e0c04b0373020406c4097812e071c0dc815c82731d3c7d240ff910e259c75f40979c4a04e404b80ff09f2176416b8339067a5384ae098c71bba380c6e384070b820814444885703823734a9e865e8383372404799031b9d04e604b8e4b01fe176427c95c1318e01cc16b88010fe20cf419b81390862559a09cc0ff0bb213e4ae098c7067657544448857006e04e46f08e1906ea383cca08e08827303fc2ec84f92b82631c19d95d51112215c2e08407006e0ce419e81391c8637940c694f31ee238c4a9e8e3c827313e407f85d92b8237bc08e95d5111249bc2e080ff09f217648cc8019318e00dc71680550ff207040fb83751cfe144c0c6978f0272123c73e4375abaa222442b803717f50cee16b8e98812f025c29382d709f263bc07f41cba816456a04bce250ef203fc16b84f910021fc43638d630d5238443f882d710021b1c12281cb314a0dd407f8049006238b40fa833b1c7e0474102888b0ffa179404b8ddf1baa373436783570c7e21fa04bce2d03ea3a9471a8e770d9e025a3fec0ff0092012c16b8e2d1bf63774740805503ed0dd616b85c11d5d0cee07f80490032005416b84f91c5a0ce419d9507053a1ff42d38375074201544338e81156639c2433c1f7023e3a1204bc63f012d1ff607f8049009600c416b8e2d03ea371c7008dfb1bc237ac6f18df50b7a219c31f86cd012d1de607f80490096559216bc7790ffa48dc16b48318b9621a21bac0ff06ea376a16bce25067a0cdc41882770d521ff46eb87791bde4c3c442895f006e171c27c80ff05ae542407f8407084a479473b42d79bde4c3c444885703720704749819f2a6a106c16b8b471cee2fee2038339067a54f4abb8e3490cf047408f8de52a0e37d2418ce9f0d8255ea3fed4d101fd1de607f85d32b8213e607f81c7037213e439dc3cb02b513e627c873b30d238b4105880103960cdc3afc081049d1cee27c950f01fd13e627c8073246e02ac74f83a71c5a33e471244f981fe375c04083cb0a4e02acc3442a3884a459213dc7211ac103fe1518e99054603fc72c8e231c4a20c471640ff9bae396415184f901fe391c036827501561d7c4e0824906721fc40e0833723a639ec51e827b1856305c61a8727082e4ef207fc2d909f21cec07f815f0ef20b6419d83370ffa0a8478547fd85b20cec19b8f0b01560ce419d886705551de616c82a31f091cee151808105b21fc419d87fd066e1de4cc3465f9b96373c6e4865f1ba913e67268e5904f60cf419c80ad049654f427c843b0e75219e37089a50539197e0c58f708c130aaccd842a39c4a09ec93d8e590ff20ce43f8833d066e182415185d10cbe1db404082770d82092c7d3953d276a10ec1d3873b27ce47546e7465fa4f6396419c8801039606e419d833d066e149c360824b2a7a485c21d91a91c8e5e949da816102762fea151d27b1cb20ce419d833d0cbe219c04085270d82092ca9e921708764ed41d391d5134a55341518be290cf18246eb465f9cb2219c7d3865e8c1339642e6804524f601cc9478205111249bc30487f9067206e40e083372aca39340ce92b51829182672586091c220cb471f528f80e6057a93dc0ad04f549aea959a7a8e770cdc39d97789ceb1f0c3e48e74829f17c40a75267a4021de292ac8232711491e1dd8ac089631054258409786ae025c96b4c7f89aa31fa921c41323c948ae27d8602a45303047da515f894200d48af52138772662a488c11f1221482688287af220d11ee04097f308f6495a901cf23031642928feda411b2547d60e993eca1ab1ebc2e192089c175b4c250849b21a91bfe37f85971c15474e0ab91b68dff170c37f92ff133d07960f28f82a3a301941e3808a9d3b1094d0a42c7858e5d1a6d2ce9d1eb600d47664d879b4a361a4f4c68d04b10ba617489e896cf04f45b392b4a3835de4c1951b98b4e59ac1115191a57657ba8c1c5e3075e18428bfc5b713c24c643ea517b92ce46028bcc2c127b14596aac88e1002e0064d2540a3814603d420046258c4a3bc6895840b21e6451c8b2951322aa401c2e3840727720e9c7d084a11de23ba4434c0411302537c43488889de34594a899155080e401c9dc91cf1f4201048e6859b074e02041e3911b22f244fc77884b328a245541048881106647dc94f90369de33bc494a8e65030a2a2a274c57709d145e64e88980a2cb44ac207914ca2c30e9c9dc515f823a1b3cac7515d8aa25c5200ec14925ca00721aac3b706a93bee3d78590921f225417d823088df243c23749d191120104a6b46258c4a3d0a23ac5ad08e902d609e80b485af171c4e840e98c96) (q (ReplayFast.packedGroup 6 0x1efc3f5931282e728f40b983f48617324c643847b1752077404093751976092c1858237270234121a2cdcb30b90c2e04081dd17524dd465d824b19264c0c0aa854b26aa3724137825f061633cc6f987a2861702040ee8ba926ea32ec185824b192605549818dc904b6097c135826f0a9660143018b7f006200544d282d90a2e321c9aa81851fda144c17a96e10bb61bbc14f834507ba697c444926f10ae1904c8c86a1090a3d34a8b9132890b127c2428faa8d431a847c546419b5e3c9c24f86a0868b5fc41a28daf1e063c9c3128963221d0d166bb8d7f1a4234241a245db9752324c1859375010226942a581dd300a4d546438cbb260600545bf824b0c0605546e4826f04d6097c12d85132dc20bd4173813d0c82176c1bd85a714c2546c7ef8bcc8a2704f428985db1ab6374c64e87eb2e2a4a047ef837b278a2f32185cc93190e0c2c23dcc9500d90c2e9ba8ba9010207746f097f3238a022c02f847b192632ec98181550a96321c9aa98050496180c3f88d0305ea0c2c64b98670e7e372413792171ae264646ac8d511aa613448a3430b85ea0b9c12582a906f60c2c1378bcc9a073fa40ee8ba919260554040937519764c0cbf9808b00be3784125854b300a180c3f891c508f6321c9aa871506f64e045e6c62d2fe22f3490b98528fe31f643f84cbb808e06646f04c939752324cae586b0992704f400a8c91803e531a643cba9300a50c25d5c9d903992ea693e81dd08c206725c4c7eb26292df6055868117552d7603983d4959f1cacbc04ac7808e057a53bc14923bd260e3d383d2913759acd778abb2e351a4e404939489eb2d2c62e8c1d14ee318a15dc76d0ba632ec1e286ef0bfe4db46c2889b0a2e15642a684250f861f2409e8dd71d0267845638707146616dc69488030e3a089c13a82d904e609bc11d82bb09ea2b3c5d481d9130513d627a8bbb22e62e2227ac4f5176e2e8c5ae8b8716fa15a419a869310261e3c7ea44f5af3a493a15dca7b13060aec8ff8c85190e34fc6818d2d2b1205bc3c788a3114e2614462875d09ea34f422e8dbe990b204cc6791f4857729ec64282bb1a26351c91c831d319532168b98c269307260c6d48d391a1e234a4c1c983165a36446498d351922343434988132475260e40887591306262491c88d1240a32126c2c6771b09226e2e98cbb078a0dc4a68936d11352b1e35f8eae91374fcc09e843d0eda0724757824b01521f74383889b0b6e31a409e85ab271e2b1c08c90031f3a38ec8a44eaf82fe332640e837488c704f42314cbb8d021db42e98cb5027a1afc65cd85d0c561a5421e85ed0ef6695a65ac76d0c5932c62e39369040917f69f985fd1d5d32b657f8cbf195a54a46644c9998be307465c8c2e889332c46568cbb1932112465a4ce9960633a4659993719b53bf678684192071025e37787d6803b025c00e447b812e11ea163c097058d3afe04b92669d5f025c8bf4ea5812e551a380c0970e01021604b80849137025c44d49b1812e26c2231c09708c50e6604b83989d3f025caaa4695812e1a5235dc0970d751a5e04b86969af3025c6bc4071812e01c2537c09714dd3a6604b91ba9b17025c6c54e97812e650a679c09719e53a4e04b98b09883025c6204a45812e2912744c09733ad3a1604b8f069b0b025c6c24e05812e3812740c0972fad39fe04b90489cfb025cc1c4e7b812e56ca73bc097318139c604b9a849cb3025c88a4e55812e6a4a726c097213d392e04b9a449c8f025c87f4e43812e64f271fc0971df938f604b96749c6b025cccc4e31812e4faa717c097314138b604b98169c53025cb2b4e25812e5d1a711c0972add386604b935a9c23025ca904abf812e2afa707c097226d2aae04b8aaa9c13025c9924e03812e4c72700c097262d37ee04b930a9beb025c9844def812e4c026f5c09725ed379604b92e49bc7025c9364de1812e495a6efc0972c0d377604b94469bb7025c8224dd7812e48026eac09723790ae604b82b89b9f025c74b4dcd812e3a224cec0971339372e04b8e2e93df025c4f749eb812e27aa61cc0971c51200e04b8802839b025c0e64c3184c65ef25fcc3bb2ccd29c604b881d0f2a480252ac0652b95281e51a8c3c8f4f0f54ae0473f9d566312114c13b0abd07de61a8c3b186e281c6e68ae303b207dc6048dcb1b9e49820fbc7a7186a373457181d9140e30e461d8581045202b40fb8a55185d07de61c8c35126e48e4903878515c6076461b856703ee1cfc1ad86ab17c2532438f872118622fe4c94820b04d6210c5e4473f8a2e14745388c3283ef1e1461b873f03ee09ac5e447a79b9a2b8c5038c39186e30ec61a85810ace42bca48945b126e24e44bd8dcf18120cc43c2832129821ee439f87a69b9f2824502826b10c22f226e6c271140f020460b8c39187630d49d390af140e02b45178c09137e30ba503cc371876305c61a8ae3274e42bc5038dcd2f4e463c16c8ffe9b9b30ec6e5c52f185d08a604b8c3b186a372c8578229182e0c7c0408ae326223954c24851d01b65b1461981772b0508a661a8c3b1b9642bc61b826b179208a45498c330a3a57dc6e64229986e30d4c8c865d045237361388ae29b9714dc0ea945b2466653a6e4c097263609026e3c3b53335361e9fb9379178d358ecf497a4870f361c1c38c6c9ac341ac0d24c958d864c4c64a4cafaf4e) (ReplayFast.packedGroup 6 0x242c49883631be215a42b38b0d30fa3a5200dc0f100360e9c72d83e929c23a3c6ec83bb1d350fa60788e5b0bb2006c1d38df108220ddc0788469080e10947098e951d420634237862d0d520fa2237c5690ad6159c39e8e8f0936150c2728921125d0fa607885d90ad2159c1f485430a8a123c23743e981e217644968933120e25841f4866508df3a1c3d2950c88d31764505441180360e9c72d8df10822384c73c8ea129ca3a54747849b151510466f88b2b1cf10fa6247987a872f375c3154103a37e545a00dcdf101e2396c709810300363a540c68397318e37c474a818d072e03c42b6856907d21044c758ba0882337c474a818d01e215a42b587b531d62ec21f4c18d01e217642b6856b0ace2e6c5d189e31766104420d8e791d421914416943e872f03c42ec856d0ad215ac2b383e906e211a45d189e3176e2ecc1f68397287511a674a80f10bb215b42b5981f26da5434743848f173e1ed45d243e98ada15a42b38b8b172257e45c7401b8036101c21284311cf23a841f388f511164c3c713401b81e217647099195318e006400d80491d1e620474386df05465e3caaf8e790a1e0fa4c6e9515316e54321f4c0f10ada159c2b28d730f9a104c750410381e2384c0d28103232a00640248e8f31023a1cc72955e820703c42ec856d0ad215ac2b39883084a153c2aa8371156236546d8988f0206497c28743898b1a0e2448f436b876a16fc1b5438b91de0f92184c64318710b462b6856b30e507b62b6856b0ace0ea4271891f124620cc46d838a81e33a9c0788e1309423a3a078ca311d423a9c0788e8708d2241c4bb86cd1c4e460472740f1890e0fa46f880f11cb610cc025856d0ad215ac2b382a311c20de42d181ed1b22368c6cd8473020507b60788e5b090e0fa46f88433009623842e98e9b1d4e15b42b581ed1b1a15d4c4a8e8e83db473c219804b06f21ed43509295061213fc09381ed1bbd03c62438ea714623a842e183e91be215a4713804508de3a1c078836d11aa468c4298e79085a2cba078c46f1d0e384c0f58981074e222446e80f10dee102c73c951d0b5a101c75640f1881639e4a8e85a5080e13ec91f82d101e213047478e7b2c3615046ec446f8ad211bc70946f7830a384c72787af126a3904375812d22ba5864cb68d7f081639e22a0c407081639e4253c1131d45121e7538a311d423a5424384a71cb61054b01893311b613869b88e26894f3a542438a311d423a9c3d683e91be2012c27088e106f2174c74d8e8f11ca129c73983c71bb11386203842930ee39e2253c74d0ad6159c1dd84e1124624844aa89790ded121e75384a71c250fa65188ea71d420fa474a8e270836384c253818d294a26021f4cea714623a847478e2707d2396c24e803f0b8610641b68b2511bd0fa62438e87054639e4713856d07d223d444589811c25121e4c68e5b165639e42a08e951d1e121c2348909124210942b5856706e60e9c271454188361502595c56d1656389a4c6c03f13192cbe27d8d7696570fa447a8b2591164c3a4c6c41913192a2e048856d0ad21044c3c8b2491cb15ac2b383af0e9a2394a8f489d951622721c5d5a707152c962b48567082261f2587c92309c9293e46d818d313523b620683e711da568a4a8c5c9149e4ab446b859512a12c366f88e95082e396a545d1eb2a3d28c61248df11c9e3a9c0408249146202ac9c28e271d1e2504444926f1cb6384c24e9a809463101c1228df11c6e389c727803d1282220444491a310ae0f9ca678e7908563a524ddc03f113b171467e485388160f922a5d85d1d5604f4c6285d1283e5c1434a430988f24a542a58e6482d71a3407086570cb6159cafb8cab24f200cc49b9239117249944f4889d29e60154a64885302d60c224dccefd2059217e358877981a21de23f8c087298d1efe9259313105209da3d1c9bb0e1603bc518422b9eee40fc115475b9c163dda371c29523960a5a350d5e308f1190631291528b5f5f9c8f744f19966328418f8cea88f71fd4cb391a8888b442c522970c8617005400f86e28527024cb6595f482f30c2c0ee844517524adcd13809b31e6021c1fa877905b205e40ee92b706162ea4043813d010600bc08c89d91cf6036c056807327021214792935505261b542d78aad1b790a4e040980506164e049aa80ad0a2e01cc0c2847b1a4e0a4c6a58d4d1a8233ec69b86f3100e1e0c1ed8721020e217c42d885d130a249c47b875b1fce13c223dc0810156041c98a885d12f6201460c847b1842307461486f30cba612a23dcd391a9e350c32e8fa320122a2cc2543399f42454c71d900685270a4c697417983ba4adc18583f5048611141858ba9010e1de416c81dd256e020409e8083005e0fd44ec809b1cf6145c03998f3344e4e042428f25300a05e413b80fb08f60ce45928b2b165e2c3458789b9165111ee222830b03ba4adc1fa9805010204f45d4808713b2026c73d9a2727024d54055827701f6020c017817902321de42428f25030a1904959847b1f6e487c7f69acd1eee57447eb8fdc8c83689c9c080870102190415498c92a0a23847fe85b92ba26b347bb4641b0ce465490f96cc8bb7075cc01444581024e0468298f30bb6601409e80d101862764185809b1cf603ec9c093551fd211122edc1730615144e09e8307046a2eaa242c2f5078511ee2a5980531ca))) (q (ReplayFast.packedGroup 6 0x6584381981292eb1c3417a87770792057a47ed71f11fa57d24a6c0451aad252e02180412c91251ed23862d228d21ae2e38b10907b0104ab0807c807700ec4358131015e20f2435c86b110e52fa49ac4a119dd14a665e8cc5197e2d941ed85292251143628696230d39086e773821b229904ae09596a6821f58c41544099821e02648554933869e20ba161c2ab0552391c161829c92633844732492fb36a31dc29c8c5c87670ecc7d0492d8082556a246c5810afd032640f87cd0b05013e064813d303a0f142e991752a1e013ca2782432261013e025981d079604f42e994fd018e1234c5b804e891b0bc4523404f827a012c2e994fd018e60741e590430ba60d2cc0e94fd239a4dd42469175027a0f2c1e283a7009606cc0db892f0c324fec3ff892d259e013c63490131dde52dc8b3492d98d224b2497c5d3351a5adc127492da28a1ffc9fd9ab92d452486a388db8923f430c485c7ad217d24260ec8f0891eb08dc13b48f197be2fbc56d932717c923be77c8f8308323e8a476c5c71ee12396454840c91c71cccbdf48e18b8e496a460c7631c7a00aa44ec03f0072011475941ef918207ba43dd14f0f5e454243cd13b229612547ce483b827a214c3b9883b0579214e09e86c128f903be9f9854301dd21063e187c9100520ee3358de68fcf295c6fa476584ea272237bc4d5306105860f3814905ee4a4c0b0933e8d77204c07185da88db06cc23646a19aaa2a146c184cd1b11194e0ec99ea8c873794317c0ab049518a60f381472bb517163a6804113024f84443859512ce3ac22e1c38116b9168e71f837a8b1f2e34b46458d87a617644c145759bde0aa22b6c13d13ea38521d0d4e10eed054675c83b11e5d03c61d096dd02a203c22b5d87f2656134c26f8d8282230444c074569882a40122b3c0371d810fae8618fdb1e320fac85a4555883254922a8ccc90e2913860488f712a2e163cab442c9ae2a397a152c26b17810a1e5f78bc1167a418c0fec08115b501de360815f03fa28a414393f30fe6365c2e8813d0d2a152c9c08087010600bc026823d00ee194a143c15f0d8228a440e8275027a67a44018a51134a4bbc15041fd84ea583c4d282a5057a6084cf492ee8343285416441718ba2375c314414b8dc207f43878287052e0a6c0a581710042009c0ee939d03421f243e1959f03ba0574537826504ee1a6407e428782ea4fd41218a3c83fb03dc37081fd0e2e0134d3541ff859a17e411180211bdd07f607b93550dc207fc27085170ab21f242a887c32c5a1c5c065850f33ea077495b81fd033203441218dcd005e0a1c056807304ee378466f83a7247e1554abf965f2f3e463ccc34555af4a6af20fec1dd256e07fc5bf930304961c040fe8277046e5c8a270c4e1034915168c6983089c303dc37087170dc20a7c27040f781ee150e3e68bfa8a8304f44fa4389849a00a44fc40f7848e03dc1c486b08a1f04f4d6b43898ef203de3b687651036486c09e80810a1e034406180d703da090c4ec8e4b317a1814b4c8abd0f8603dc1c4450f83ba02043b291630a1e62f44ce8dc90495143e3b2881b027a1c0c38489f910061f0c0d244e38f821f1c35d8e8489c307749f992a52ae2510c9538de50e02011c4fd806305a9006e00d87e6861f006c18744c180364b2a25dc01b0c5d123e00d91a6890f006cb5f447380365322237c01b10f511a600d894a8363006c0d8446380362102208c01b10f1103600d899a87d3006c4ba43e7803625321f2c01b128d0eae383870f14290e2e0249194871355c44334367a6525fa2184ce190445050600d8141066624ec49b891b10825a7c25d41ed84926b42078ce7b2a4d00ae2e88de30b6d006e7478e270036376470980f1093e0edc0f6401b80363a6c70980f1093e010c2b58567076a55b41b5401b8056006c0238bbe81e303c472d412783ce245a078ce13003603c42b585672a2617640258e950936049c1d384e3123e2384a8791752346101c75083e51cf100ae0158e7283db15ac2b3956d291d00ae7098e8f005615b42b585670752127c271838903d900ae0158e5a831b0634168813d141d0636b1086b903190b4623187c11871063650785d1308e0c242db402b8056049e07885d92b82006a015c01b009603c42ec83a7024e0f2c74d802b2a3d049e00d804b01e217646ec82d10057543c8ca917511c63a84203838b1cf1006e7098df1003600fc2b48567031a3a8420c802b1d2a12945278e628057006c0c68ea10b8a03c41f48e870dbe37c42b6856900563a6c0938e731d1e127c1da88ed1cf2656caa784fb1b1e0e446ae41279be2006c01f83ab113900ae00d802b093e3a3a015c0f10ba20fa47438df10036063475084190b8a1b7c2b6856911da39e4cad954f09f600ac0938d8f1aee0fbc41685b70bde13220c6c0f107d23a1c36f801b1be215ac2b3818d0822554473c873d081a0f9c74788f1093e2c3a0c6c4691d3603c42ea83e91d0e37c400d803f06c615a42b38b0d1d2a12940c6846f0a8624cc46d8367074e118ca86446987d23a1c00d83631be215a42b385bf08d22c3474a84a5031a5c0cac84469803616fc0788df1082239e44d583b51d1d104621586452c66009ccad43e99be2006c01f80f1092661ec41d88db133e3a842ea83e90f9a13842068e7933061b0474d836b1d1d0fa600d849330f6) (q (ReplayFast.packedGroup 6 0x4ed4486820500823e0a486c90d1102221444a895f0cce411c6b483212149102e089972d23aa02ac1d3809d011a261c75189591336102c7ca999b224d2566089972d23aa02ac7518ef12e221d542e383a70406256444385e5116a0b841569af12061266e48685c72e226b2c7c19047008221b410290671102222444a926f1ad208bcae782fb049a43b4a82938d1f5d16fe2df899a80bb40b402e90da949f656421d4a4d90c249e2523c24b0c5e4b52522ca451463180c1254a29a7ba092a325d6d133de3442304d10b2a065c3213fcde304fd13e6325864f1b95120eb848ab483871864c9c4145a81a66c2011c08123aa2694a68861d0c2e04f4360814505b21d9c17b82f5289a637c6ea8aab0276070c3b3861d0c2e208c27c80230f323804cbd41c3950653a4280879d0d46327c0e14023804662920a2c08108da1b048ea94d10c3a185c41189ab30823c6ca26826f02763a4472693dd048254f415587d126fa1e7430484830289283e3e88564941708ec18a48af8d7e00aa328c6510495227677a8ef31fc915be0408b2c887322744578ecb00663c0207ac4390ade10ea053c0f5005e029c8d4459b8b36169c395871893f31b7cba049f581020e24c5e49998bb21b842a048eb8e3a25fc2ff8c84814f029c0e6479b94fe2d1a3b2d461046667ca3adc8cf118a5aa234dc69b0d325a2a1bcc191168d0d2e1f28936862f20344cc9580852365849864123a98617d422c4085810a0a42045d4d1011602141d383c71eee42f44cf90c11fb642cc0209676810b0d2c39e808b074e5344024813d02aa020c7bb8317010a219c04d91cd0b3619d41bc40858116020c024813d01020c5c74f802f2a1e055c0aa834b02760f1ca688e890d3a0dbc219808527aa5f9cb508c58810b61040ab813b05de1cf404083a7027a09dc3ad808504c2373c85990bd2176418480c81228eb704f485f89af0896206c0e485fc862f0d2c045875b02ae0554177808129a2208c3b2879b0106020409e80ab0c5e1b1cbf388eb21ae310418b90e891d71abc475479b815649523adc08b1eee0d2cc20873d01020e9ca6882770c5e096c1bc434b81160f1c04094d1009204f41a5875b2496474c0aa815701064dd40bc93810fd609dca2789f5005e1e6c2198e888f3751c40bc9375284e1ccc317879b04b609746ee8deb1c8e158c154836f0e221b2485e90bb1eee122459990c321823f6c5328dab29011d6e85e875b0696022c1e3808129a2012409e8c691b7e513c17887eb0fe61fec15485d9232a5434526868104ee1f542ec8dbf289e0a8ca86860510591d6e1a582e701165344024829f1eee020c3ad822b13f2431c8678fdd21a6047c2de94de93f30d2c045804905ce020c3ad83c71b7e31a24fac0811c1e3a7c31740a18106055c0aa8081027a4f2c14591111d4a00bc050862e810b020c0ab821d04c23a9435780848eb704f4543812d1c1e00ba1a5c34b0eb6176404583c702aa3e3cd4a90bc93c709cc17c434ba9a2509c38a8d80852353441a58291284e04ec38a89e285230d2c04583c729a20a444bf983714150a4604583c729a2012409e8291141e27d41b79085284a3c5438b81a7253e597437082d293eb465484242918116020c1e38081074e53440248777308217648ca827713f21ddc0408d7904b61fac40d862f0e3264c40638291253d0d2e04583c701020e9ca688049055617648ca89f50e0a575c7f7928514c60e7cc20813b04ee27e412d862f085210cc1a5930518b127d6a68808b078e27d4507c3a713f1282e4bf944f18d242f24fcd0c11fb642f44cf8a6512b127d602494d101160aac8ca85d9010602041d3813d186246e438891a51f6a09dc12d862f085218142db85dd21823f6c85e899f12b1278e83d877717e10fae7f78a8086f34614860408b81020fac4f180492332167c1bc912329c205540ab87f90116378402f89f505520b9c380966d098a27e4219948293f306040ba87d726ea5b143ff90cc93eb0faca70875ba9a236021f5c04906f2101c891875b084a10cc09d83ea8eb7278ca7082f50eb62f9a4f1c9e3074353441d049e3a9c20aaca688e3881ff03fc4c049c98eee15eea68815e83ef079c4a49841139204f42bd81f713c62b1c64849e393c6572c2bd49e38af6278c23081f693c7252491889f48af7079c4a498410d6227240fbc15f0102079cc209a9d0c5a07dc2368de1008e68448fc914683ef6a744a498412fc615ec4f1862d03ee433a4fad8412d89278e0f38949308227222bdc1e72ec66104d4e89492fc65b14135862d010207dc4f1916904923d3461a8c3713ea2c8c5668af70a6e0754346857a93eb4cbca5c819116b5278e04089e3164235ac6b794b91919278e0408c35186e2b8ca5c98270f5e323a4e4d7632d8926ae0af813d0d62011ca63499fa0f21d54860446f8c6a18cc247405180a2014c237470d8ce21c324cdc3b51d8e50dc1b547cb827a514c43346af8106021c9e5457b902a1abc2bd4773810202ac3b987cd29ca3f3c84099e727651f16bce8a7b170d1dce3e587c5074e1dcc4cd85cf072d266e1d394e5131b5b8c848498399ee096c66f4773874e1dcc1d3933d074e53943e587c51bae173c09e8df51c461cb48488645214667123b9c7cd0ee65394b4999b72ee525e6430983092ef0a9c5f841a1827a27e40d0418d831a) (ReplayFast.packedGroup 6 0xb1a398c72b1d7d11d639884748f3f1e7c50540238c46008a511c5430295159e02285668ec317643b040e98d7e03a2302c66f0c091a6e13a869a90f321e46e04a21b2563df250bce7b1a0126ce3bb90848087010c0fc49b186c6348a495c17b14e5226e19f8bb8908b07649904839885a26c234ac5d10d291e3e1d38d708e6f0e9c67a42cf850a0b3a392da4722a9133e01192cc888b426484096611f9d0e960fd85a704460c5e2d686e130010bce38a91b90e21065653f8445168d05be38082a88243048463a816f344e2fc20b7c12118ea05bc0ca8121284e31d20cac179032909c69e3935c82df2a2c090c1210aee05bc5d68c7d16aa0bcc6098317074a31e4267827115e5133e3c2816706424d44b1580ad0caa507468b43a584e60c5e0b78c7d05e6304c0908b5502ce0c844058c27032a09d457990e7189204842bb816f175a31f418b8b5485e704842bb816f175a31f45aa83a505e6309c0ca8317862e2a1463842f385e62f5c090857702de2eb45128a2104e22bcc526827318f10e9662482f302de04841d28af304ea09c40ca43a597ae05bc63e812135be2d52179c16f024209ac137819482df04845aa857702de3664179808115e60e9461384cf27fa58a40d981bd18e24174cb99173127a0b648c58725189214140acc07302b11c962bb816f01020e9461382f30242133cb14905d22e62d546cc8c7132e624f48c582d927fa06f40d98af30d02056411980732b72041a267c3a502de12da1d2c08115e60bcc3cb816f18f204845aa8a25144209ac5eb906310c2312493c85172e410bce0908b5518c214c4609816f18f202045799279128623441798c27063a4d4a179d1a517e105be5f88273184e05bc1798c1313ba04845aa8c610a6220742bb8a232d5e285c3bd95b502d61c3c3cb976f18d24b7c73b910d15760e949ec91b085e704845aa8c610a620c74469416f82422d54630853104e6309c40c867904ea2bcc40e857714460b640b7976f18d24b7c1798a1716ce1c3c1d28c13063a059c87384cf18910e960ba8e9085e70b6478591c7321e3d848eb416f84e6309c0908b5518c214c4974893d231605ba0bac6af24e905be1398c2704ea2bcc090857704de2f5c26783a527a105ae39b889a824306145128a210f1e31f440582f318f205d4138826b15e62f5c0ec833501c21a3430a8c49152631c428e94a12bee32acabc9a01126e218401985bb02d648e44938c1324ca27a40b796a9011e215402a8463024220e20bacbf105e6020413b8c2718f21e3c63e8845189214cc32e9113138a66a462a8175046658a45408725309a28f2422c08115e6309c3c78c7d01ae31842979311145e66a2179c27515e607643c78c7d05e6312433b893d231609cc61389b3144609bc5eb8fff12551e3e42281dd0f1e3cd4638478f8f1e266e2ac835e8f1f518c609816f0f1e15dc137826b184e076c6cc8c49155664d4c99940718a9211604081dd009a2f5c4228277103a3254943992d133631246388c1327d24a8c62a484597ae2bcc0ec8a25144209cc4108c79250e64b46248c71155221144308c12955714b463049b385b20bcc6248273184e290c630467790165792179c57704e6309c33d80d718c20bcc28b852f0882032c63e42f393660bcc33b8c7c9367133c4d94a8ba70231d233bd38118c231d429793bc85e7133c63e833f064666a41798b54899f31d440c827515e60764555857d22e624dc49e82d92472462c33b8c5529324a340568073099e2d5418e8c1324ea4a249fe822716ee2f5a33bc677103a4a8c5458677103a4a8c34c8a23063a304c3cb89dd1bae3fac0154aaba77a31d2545c04d16a90c5e0b4881904ea2bcc0ec8323062e4abc9eb84a118c12a1663a8a85355a31f2542c6770a9a1e54cb549b384e6309a0caca8518f231f46138b550646074c406808115e64e0c9bc88cf1192312443a88c512f64dd4545851718c231c4b8f8195092a26ca545c5472bf24eec62a4a8598fa309c5aa93a718e90a9e13c86ef054d2a060ba8285134d29beb8496d724921cdc55d499ba81209d40a5991690974e04537899b1c9231246228c3f09b62a04363950110952a0662287eb1056207460c983317c645ac43e971b2f49212e139899b1892311461f84db183221f45f197a527264b848e0927510950e1e6228c4b070e14dcb118b4694df29bc4cd86bf1e96176482f8c4894df266cc83827504e66adcc4286a91c9225fc5379091212a425c8108ed30b7617941dd80550c1e255c4278ac11ed929be6b18be294c723d4678499b94de27242ec8a631336057a537d50102bd298ea8498c70eed0ece1d98f908f3706943cd499b8ff262624acc5cb0b8e455a349c65d0d25243e089972d130e475404e83cb008e4654486c7772079102e1558bf0813b044cb9691d501560e9c751840b013a4ed49d9890d093e3e8a486d989226921b6848849f1ed90276089972d011a4754055840b1cca3a8c4c39105013a412c7a9890d1f1a010402390ad10da41b4375890f12b20a744cd822f049a643caaf499b912a2204391910f177e5144aaf4959a3865e3a487c1630556081414d890f110124367c68fad21fa047ca62440b8226261cb96840b1eda01042e391d501560e9c04e808d1d4655fc5a393b5121a0812205c1132e5a475404e808d1d46102c5a385c7074e)))) (q (q (ReplayFast.packedGroup 6 0x6740dd82f50c5a0e9c70f8161177e020409e950102aa0bc413b99fb02de0c1c154812d098a1a820b7c15705ce3a94357816e83770aac0cec161177e020403985ff03763334a388cd519ae2c04641868d033906ee04080730bfe335466b817116010676070890882e3038c345890882c3058402384770f3505860b097fd010e18b46f98081027a17fc40d819d0ba205c438580f72f8e67e43ca98a7075906761558be2831b18b48818a592f02063440d872b0ee9058616c808702c218b4c1d873d1be600c400c9501033a3db47ad8f83307a32d47ce82991f4a1bb44e78f68833b54040ce9081088a174484897c7338230aa0cec1bb0c5a067422841bb8c5a011c00b9501010201cc0dd8451307a596c3b7876704ba097c401879b08f61bfa0ddd0811f9e21b4a92419d8c5a60eca688cdf033a32d42e897fd2d9209a20cec08100e61114c1e965b0dfd058631694d12652496417785d1346d0416214845281fb20840f088708073317c01c8b5302f231cc07e8c6f0a32020457881d9020a30940b08c7b033a04848cf84db137e1bcc49d8c11130a2fbc4ef8ab11805067601c8b53048e304407e8c6f01022bc40bc8c7303b2077462f95bd18ce673c5f74161820a309407e8c6f01022bc401c8b5302f231cc0ec8c5f04ee0134a318c1102c2048440d80f730e2311c52195bd05b2618c633416180722d4c08281dd256e317c0bc8c7301fa31bc28c84db0bd60b644d5410580720fd45a940fd80722d4c07e83f5184903f60408af100722d4c0bc8c7303b2077479a8c7b02ee67742a78c470cee24f48c5819d015a202c62f852f027a4f445ea9629256e034460889d9063e0734469810505b201cc94c403998be02045788a1f143600e46338161024213440dd8c1104a631cc14080fd17dd094e0b0924b04a60b64b2f81472561094e0b0812124963094409818503765dfc608803918ce1c7c62f84d101022bc40e883471326233c63d88c531ba268c63741bb97de00e4633816102421c7c62f84d101022bc40e8818504a631ec29e88070de606ec639919f266e493c49d8c6f0bfe246c5018a9718063cecc6a86910aca10941f683812746314c61b9403276106ee1298c7b0072319c0b081210e3e317c26881e9249630944c9832305b2597cb5e81472e360b3c63787f30bf206040dd425384a631cc40f91a5184a1e5c01c8c6702c2048438f8c5f09a2020457881d102d6597cac386ef23b6282c3494253a34a317c01c8c6702c2048426885770a6205acb2f85ea82c300e46338c5f010204ec6398531099a05845f7984132a6309460192e91276246c44f84f718dd05865f78c1118be00e4633813b18e613340408af1143e286c14080fd98f646949738c24807300e409d812101022bc40e88039249630940b08c7b18be14f4379825318de0c8c0f4814926ee056c5f782d905ce4f04601877d0f0a5d0c60884dd030230dc6ed8dcd0f6a4a84b1480fc84a70c8c3c193c105b24dda0b0d42700732fbc01c8c7b18e6317c0b084db02420bd43254161807231ec8d28c2518be31cc298808115e20744974894311a2058432582532cbe226a129c03918f631cc8d28c2518be05ac9738c1082c346946128c7318be14c4974894311a2020457881d105b20bd444d403998e62fbc0b0927f1286234401c82d905e25994612403998e6020457881611436074450f927f0502304449e918b17de052462f9689180600e422e997b02425944b2f826b17aa0384085807328f500e6b448c0324fe24dc49392391276245462f853101022bc40e8971f18de060450181e73082376c09091c301b62c8c3798721044e09743f193cf095612bc9278bd51e2e094c0c580390b1d280e62f8531140630920b0cc7318be14c426c84db186e04840b09aad18492c8e06d91c3044e097412b8bd4964308ccd77487184d64a1a27bd62904ed0c960b480b7297a0c9443887db124e13da587d2391af6095a586cb89289d2406345881512012bde9578cca9543066c65d4a959b422eec2668bb487d34ca46bc42158f0a4934963871d04f208541f44a7382ce1e142604a2f85560a5a23ac37108ea5cc24f3c51b17c524be2f792d48fa71b1440d882101021dce2f8827704b6291a349c7d10ee61f4a325c81b0e16437a29fca73145e02fc6d68d391542364a29dcb9d0c96357a290c1d1016e1a4a28dc53b0a7e4d5428b852118ba146c4f38c5a8a4314ec29f93550a2e14b429089e718d914fe29d8179125d14ee203853b152a2d2c29f8c628a772bdc587853b161a3172587caf716a22c3628b858695ef101cb6d4af3a70653b49b94abb98ae6b845a44ab5b05e2cfc1918bf68c8708d43214ab185ce16a2555d2811b7e0f144bf455ba386156a4fdc2e713f516be07b91ef14ba16ba554c45d32f5041606d810516fd247e48f90c4951761749669ae6950b103cc374a81810e2ea2185c13d061515e65c685788e4b0e9c853884727450fd613581dd04e61c9442f809b0a2e4adc1fa80ad05e205e40408f368e4b07dc1788a85034a09ccb2d98411502156438a99270e492a1606b8a8185e2004a278c081015607da1cdc39b09e129ce6d38d912a5234d2517cd331b1a54a46ce4a25866e3c7218bc59f062d05ae0b5971a91db104c47641ff8fd607fa505c67916f9261e0898986807300e490942c7837a) (q (ReplayFast.packedGroup 6 0xc420245ada4e617da018c13d1c6a20741d385d3072e1e543f9990729a2101c35487a5303600640188dfb30b6130c69591490b8e163e33291ed0409101636083a7088210ec13a86bf027a38d42a684050a96163c2f789dd1632291a2c7c6c113ba24841254405874e6174202801f23aa38cc4d045358b4e16b42cf8e231d5500760f4801c8a67153c1af44f7afba4a12270c5353405132e2699496890b202c299946488f70e441f6943a884f1e8caeb43f38fb61f8c35b437d84ee4e1cbc68fb4851b0bbc66f845083df2dc45b5851916dd06567ed8ed52052430401b805510fd02ae37699be80db2c1c57c8b0915fe2b2c3908cd8802b020450581950e6602ac0bc83f31e4201b40f784270e2a53948cc837d196a62ecc338aaf002a0b3c8dc83a308f60914146447b8996305476c848508f5132e8578c151d6a385c242cf7720fa409441e4427832a01b439980ab29ca607a0f7c195015602040f786e6832b4e04055c427090a02040ca86e7069e04f405583f300da0bc417b87f929fe055433884cb1986251a242c5d5084e065404080ab06fa01b2213c427032a3aea21acac915de14dc57a4427832a00e404082d90caa1ccc2d78427186a2b8c2c78c2d03b21a2c135979b182d109e2428427138210d4218821b0d0206944d7442787021ccc0ca80810caa00e42d784f70caa02040ca803907021a044e084350862109c0d28a7f16ae2b24404922c884f16bc33886810e662704213808115ce31440ec81950072175c09e82d90aae0914135812100d21b9c17a8a572a2a4a02213c9c1086a109c218840709c116be39989c1086a109c2188195080e020422184570b1e13860ca84850072020413b812f09c2182cd1044e19e86401c8a68ee9225623cc0c884e08b1f00e432a8c3515c62f24340868d1876680428e827729222a4c61944f7986a2b8c6168815245913168a6821b2ad64462129c0651d31065664a8249048a09cc33d8679010202ac129815502ae53fc2628a7f0f360654be999a323861c9c68a99b109be0bd4d3144c58cf6325433c8564890b1b0404080ab196a596c373447b8c5a385c8578fe0888b1cb4a1f43fd8d8a22ba1d6c2d10bd2574a1ccdaeb1f250b4640d83992f024cf439582d10ee90e66bf1813d04ee19bc33e9a2b0f821b721a3c85f07320d1c07b8a490dcd0e6607b804d32f90d1e09e804d073203dc1a386bd24510d1e1a3988a873304f464a85ae868f19cc33587e6860f08ccd4542e382520aa2167c1e9122d0a0601587692691094e36086790cf6325413982d9270267349c28a18843b45cc5a8412f9daa43041dd90bc8247050c0974067843a019c09141e1ab0e074ca1741bb8e66031c21e4161a986211c8b890e5238d03ce4138b9881470a7c6e8407f8d0205ba028cac100a201fa038c071014603cc925808102f24c544c387ed2ffa093a079c047010217c40bc81e92cba3a22051c0712496020413b80a3046a03cc09d93150fda1dcc13440a382c2028c038813d010e07a4c2a416181460f24038924b010209dca38818d2a0201cc16c91d302762014c898401242e30f45728a351831028e038813b0c5901c60c680a302c25404040807107ea0272038c1bb0ba21674051804702c254040408277177e51c404e922500e2020405180c3009a09dc1268047048604f431681dd13b2378465d8e6f02ee1a8c4b741bb8146011c040824304ee06ec5d389a52d924d820ddc08104ee01c605180812a02058404e80c3030a011c121813d01061de40ee8a6b1a323a94038811904ca06ec721920a8377447cb8896eb12c638ec87a409d9d46027488f416f81560e62051c161010254040c69217221606ec051802732ce05bcc89840128e2078413b834f07ea3a0450741e1aa0205840c69217221606ec051802702de644c20094710102269409e87f10aca5f8c13b416f81020634a808161242e442c0dd80a3134a009ccb3813d00e617fc0b79471154a372c3f885651c425f8c478416fa21609dc228813d0fe205ba0ddc08107921e64881862d23aa58cccbd418d810202aca80806d0319028e0b080812a02485c88580a3220618b48ea840128e209dc22883f502df5f8c2b240a382de54040b0910b242e16b4af88fbb027a028c1e1950102c223bc0409241074e442cccd81bb145a3c8a0b7d501113a05847dd9217010204f40f093291372094c39e86210c363e5c9558e430c9a19240b78c3902c6081444388b5010e0b8c9b097de84a70584a8092410102644c88592172be23eec1d3813d014605bc4778121333652fc3a890f721b62204cad8833247a43b20f0d501113a05847dd83a72216485c0f085f1271a51c4caf8c3104a6644cd3f83fd324213ac27d88ef06f624440f590ec84a7540488582ef2e3a051c8ef856483c360ec0b095012216485c09e99132be20784051c08701463a920f0d9132a0205849208081027a05bc090875135b61744c9041bb9c3e38842b2419d9c3e644cd54416f815646ba0b0cc3f02de17440b08bbf027a06740f0876d03750786c898a7d0d4106ee0dd819d02de05845df950101021c2c0f0813d090a4754a6341e18aca357c88c90f1200a0ea49da41bb833a05bc0b08bbf02fe0e7cd4b419d97c60584a8090ef02de17445df8f9d094a124c8a2913b0d2e543436f85650eda0e7c0ee8a6c82df) (ReplayFast.packedGroup 6 0x5fc34a91a5049e11020b2c0d902be020c0a78081027a07ecbfe85d103c25adc0bf826902c9078606c815f010e020409e81fb09c6174436286bf0c3229446f1802b1a520134125996b085a6ac20a7c5d1259d03662e8876d01b2053c1668404838b04f40ee8a8122b2244a0cec14f01b204f43b685d130ba60f414896b50d29053e3b680d90c5a0e9c2e8876d01b24b04040801505b217fc70f862732265adc2f792df2c5a507cc3382f10136161c13b81e1033a036c0db81c5271e097407d873b00e601c4043862f080e405c0568db71bae2014cfd8aa3029e161453d853f1a7a351c6a583031a61078609e81b3037a49f4185873b00e2021c7d98436833b0364040876d1c3e507c17885d125825adc127862730ce17bc752819d05760f3a0cec0d901021db470f941f05e209dc2e892c12d6e09a411a824f0c4e619c2c387a501364b7c2f7813d002a067453f91b5029f2a548c440d981b204f428540d9809a0ff4383813d053e053c0e1879f0eda04840408273029e4e042ff86ef05b200543b683fd0e0e04f40e1899d03c21f1438e80d90a2e308c40887591d8a15f20f0c99d0e3a036428b9381010207842a6834311d610bcbce942e868745cc5dd8d8916723f2c53d8f510bcd078638e8517270202040f081d7085e0d0c46792070a6a4ba47e590bc868748147e583428a6b21d446291731b522eec6898db325ba1224b54442f885e562c9f641e18e3a078429a88eb159114d656a8b3116722c4c59b8f7726a612243ad41e1ab6a078459c414f903a0ff401882e704e6020409e876d05b2174437785ff30ba18ac2a583970bde29c42c3879714fa5b1467f814f31a10ff63b685d12c5a1744139876d05f2051ca518619027a50941fe450b8eda07ea202c76d0ba205fc78a8717284a16d41fe42cd9c3e1a5c388426d827a012c36741fb8ba2619c64b83fd0c4d01ae345806a82a7252c7ac414f97261d744c488d1029e22ec8fa8acc829f2e1468d4115a05e01f2087c2cd054103669f9899c80df1a34035c80f0d6d008603582ab004101ae0108153021d0086010806f00d500862cf81530b9e030415e85af0fae145c2ce81fb009a045414d9273004203649c3904f04de10147cb9281352a0e6208ac1530b3e173c06082bd0b5e174c2ce81fb009a053c137826d04b6101412583a71f2e4e84c288f0b2a4e101cd5e406f8b9e096c136826f0b3e054c06082bd0b5e04542e7824b0fae03040a985d30b3a17c402685ff00de142c03887e1044614d440f81f11bf62e0c1bd8621198114d616c851705de2fc429a809f2c660dec68545358a6a342cb889acb09b65802285c2d90fae07ec21680d5018e03e4017900f00c60f3c6564115822a3d3c16c85cf04b6092c136826f0b3e054c06082bd0b5e1f5c2e985b9009a1e942ff80d9085a03e40ab97d9015666fc7c1906721ee457c76e41159e9e19a416c85cf04b6092c136826f0b3e054c06082bd0b5e17c433a87d70ba6167402685ff022a373c06c8407085a01bc07c97d928661b947f841159bca073416c87d7057a060c3ca901d09fe4324940850a80d7167c0a985cf0fae16749c3801f0042090414d824b00d649ac51080810fc101ae2e782bd2516167c0a9938700420a6c03582d305b2167400f8241049603042d787d70a2e01bc08a857504ee413c30f8a788b5f17c4026826b232e4e1c9458e05004201ac1a694488aeb0df400f87e127dd14d6bbc8c3f1efe67ea06cc5cf0032009c01093871bf209b406c824a82a716744ee85cf0be2167c0a9879721921f4c1219289062a04a4316917d0ba6013437d826d0a6a035405a900f00c60f3a29ad52701b237f456341538f2e2a32037c3a700623dec2f88031074e18b440d806f010247540388ba727164ca417790fb0876437ccb7961c80df0e9c01889a122e2211c0378dc502a6440c31687d732f254747dc44058c5a0eb613683ac80630e9c01885f104de4e2ca618405259a174c4d041df8aea0be2018c6bf03be057c29a86c10fae09cc40e85eb10061e543bd853503be0e9c2028eab30ba00c43fb89a10bde16bcc6197f68b5f4a042d699e90b5d17ae29a86c1057916becca82a88a6b077c01883a7080a617409e83fd0bde60744d041df80621b0440e83a7080a617413a813d23aa53440238a552ff2593429a85d107fa1a541cb8a71288a10dc0ef890e8a6b572c02f827523aa04f402389d927021b0440e8a5529a226947558ac50fa21f5c15e99171cf6162c264827303062754752837b17fe01dc8924405874e10141d3861d2899101609e8a5d0c2e207429a8481151900c61d3813d0d7e1b04018848130ba101434a99490b1f442c3cd4481827a297461c44058ba21afc360813d197100c6360881d074e1f44c8b803135aa606c00b826f145100c61d3885330ba1b0440e8ac5006209d4a84815f23aa269420180770f3a2f8a018c3a70062542420286c1322e0af440e87d1158a00c435f8275027a38d41d385350902163c4d282732502162c2d692ef0551163e36083a7027a1afc29a8e350062101440e8ac530ba1aa43d289a12f2a17bc2db85b9113a5954518879d0b1d120613a83a70b5e120401089a50e6d16be1d3837b1a56490461f440580620e9c35f813d1c6a617429a881d0d2a17440158a710bde1cbc1d398c70f3a1e6a018c6bf0d82))) (q (ReplayFast.packedGroup 6 0x1fbc816407b805643dc0089047214a1ebc1218f231fca00dc2e58bd9004201348168b3b00aa394403d8593016e32c2037c68d00de25a491c825524ca01ea04ac24300561aa413a826f01a61e74a9e82fb13ba01fe19480b715e901760088245208d0046852801121ea00541138fe5027a025487b85cb01721e9402e90f31d52648c6538f75110616543669067106e184487693a313a6162454385fb0905017605c8095002243d402e86c10f4a43dc7f28681031a3b745e5888712ce093c2c8405d802243d436080b90e7a0174878808100fd01767f2809521ee172c00890f5002a42042e786c10e7a4b0410188871186220444680b90f4a1ccc124892f1e4601740c882db065502e600890f50172092479140b99fca025487b85cb002243d400a90811cae00f40478941110222244438883112a215c4b388b5106e0424795926921ba164c2cb863b0c7a03948798ea90df2183440487b109761ad44b8896911f248e420e80bd01720c8c42182b505bd03967f2809521ee25044408895021249a48708f2b0c6203944448857007a004487a8a592752044a084c0e500720bf483382ff05f603947f2809521ee250444388b512ce220444a808f0b96004487a80152102395c0849813145e0ab4108864514b23aa416f81310d1a1a1c11742119fca025487b894105f6042417e9067002243d400a80e5302628bc15682ff110e22d44b38881112a172c8408e5721c2262c346834305be04c61a18341063e12ec36586f88213004487a82ff1fca025487b89411112215c4408895011e00f42e580152102395c20380bd299e0c74878842b21c2262c3468343116503967f2809521ee25044418837007a172c00890f5002a1aa436090f31d520b3430685e5356e40b204ac01121ea3f9401590f31afa648c4408883112a20dc04a8f2301ca3cac2c9810902621aa435e86c30c1a378c39e98ba8263004487a8fe5012a3c8c0728109005643ccc918881112a3cac318906921c2227444488570baa1a0ccc18113880e533c87841099fca00ac8799923110e230c3d287cd1f120ca2072c095113a3f9401590f33246221c45a888924de0bf48338f83002243d400a9081005643cc11390ef0eaa573c17090ed055a2a1a04ac011049243d203cc8e504b1004600886391fca171c7c1804102263b741089081040a22044448887110a2254937884f116a257ca778231045a49a4004800d01ca0254aa5807929be04c40e8830f0212216c42e8863247223dc4b882970cc6198429c841e852f602c4f482b305c108467c1821121e6044c76e8fe52baa222442780110c72220444a82310012491c877421185b2004431c8fe50b8e17fc01590f7130222044438885112a230c4af822d214a1ebcc36863f064e1a340c48a5a8397686c5d341139fca3e0c02080110c72171c1028881112a53bc11892691e46003487090a502263e0c0e58185031e0c6c75141cb9fca57447c1401185f60dd400881cb042243b4155927284233f9487b89911f05072e7c1801121ee0dd417d81cb21da49cc173950483973f944c0888712ce4764852401186ea0cf479182fb1fca171c01586e121e63e0c020801121020a7cae1829b052e40b40928129055a17941028e111102220c44688371bee084476e824d134a0e9c17581ca80233f941ba82fb1f0600ac87986e1067a3c8c3918887110a22d44af90a500220614190831d2bba101c16e82ad053a0494094893080233f942e383bd005643cc7f2837505f63e0c31c8041079e3ea435586ad0b8e429417f8723110e22d444086ef04f2395c8769505055a574417080110e8e180423486d92a750f3e7f285c706ea429417d8f83005643cc3918887116a0c7c1de90ed2a0a0ab416e43bd9f0600947f24375a0ce0bf485243438e861d2c3a7848e867b089c482431b885a43c2181d3a307a22b8a166d0db21e64e8cb3b42bb8952197a148d34b28aa49e2127d9bf015643dc2508f82847b159c1024229954a0fc20fdc1b1114e27a20f0d50d0e221b6c263417fa48267ea0b2c23526c1053e07089b70bb62c3c46340778a365e9a015c08101b21744015814f02be5ff42368047174e26946f0944d28ea079c12786c502ca1cfc03b837482cb1b146f1813d01b217443b186170ada0a8472c414f805603642e8814f0bde18ac0af85ef177e008c1de414f805603642e8815f029e133c92c414f81b2057c015808101b21744a68944d23aa05940a78023187201c428082453082287413b414f81b200ac2e8944d02ca02048ea94d1027a61743168a7d2702053a0b2d7fd08b1053e2e8862b0bda375436086a930ba1404200879d0ad63cfc801912729164522074c0372f2e49c2015c13d01b217440af8083079600ac30d86230ed21d8c1e1807101d20fa4b2e833d321a322490c88c113de10dc541822881d303640af802b0c4601c420383c307920f2c23697fd010261043b186230c360e9c09e85d104ee1ccca38814f01d2393413440e98ba203a41c486df0dc21c1418d99b11eee092c7b190d9015a33a20a7c703071227ba015c0d902be021c1e483cb01065ff409e85d103f6138ca13814f02ca05fc36286bf0c324afc5288de3005615449558dd5234a08f43f8802f048616c4b0a937d304630fcbd2892b314e21b42ae908682ff020409e81fb09c6174403899132d6e) (q (ReplayFast.packedGroup 6 0x305a146d5f5268e02cc32d9234848f038420684c111520acc42141bb83a2075c5c041a1a6ae4a320cfcbf91dbe0ebc774416587663b0a0adc51b070d051609e9ada81732b8c5a29765280a30aa04dd3810d8232543368015027a379c33d86790a7615940909093228a1d548a64061834201843fc839f08a251c405c4061975201840d0845105ee49f44d38917049a026c17a80b9051a51c412d8e5502876bac0ca40b98136068417a806125d60dd4c0f80810705026e0d082f705ea01841ba813d061602e4024809b01161144d7593cb134d02e60d082f705ea0b641ba981f010204f412380b900961a7482181bb13ce0dfa05cc15b02860dd41858247122e4e3c93e81a100c24bacc0f813d028a176406c876b2abe0f54423819f08a25bfc7148de302ca09a432785b707260ffcc5380b8833f068400a8375010204f41b8843d033e410a0a2c375048e0e9c0d082f705ea005403092eb010204f4188876f0ba60d9c30d87cf02890c461ba8247074e068417b82f5002a0184975808107aa685c423982d028b005413b814504a1091e2309250847f1dac00a813d08960e242c685fd04b618ba0d0c1a106b6057c0248375079604f43bb9855037646520d0c35b02be0124040813d30aa0f0c34e819e817302e4802419f815218ba07fc5cb01fd018604099d9033e1764370806105ea4f64d2494f51252009c0d09a3f1c5101860cf86e133b2020409e815d02be5ff403080490e024f24c2084f7047e09da0cfc9c933b20dd416c801505ea0bdc8fd8311074206fc9c794d1342e60b41de819f048e035c37143bd85ee0b641ba981f09e90e861ba981f027a39746c585a70b3e091ca7884f486eb0dd417b82f505b2145c09d837f93862fb2033d47100cd0596013801702c90dd61ba835b0796057a1bac7770bb24a14236815f0ff201241c5839f06fe0dd42a6851508fa0a84a8a437586b63fbc3bb85d902be5f0cc4583c300920dfc09d8081027a157cc208e210896166c53185b686b70e840af4343a12a422c1d79090829b08640a643418e420f9a19ec07101020f2452a89a51be6293a196c7af1f510cae001900b09523d6a193c3bb080e6454151837322750c96ba293fd2ec90c7e78290090836401218dc9ff20050c3e88e94c320710bfe379947885fb35d41ad42df84b230d2166c67d2ecd0a6eb9f86b2852f0054155426d988a611460c42598c160482118c13d084d08b632e8270842716ec8d68fa8842304c448590c483f343043d79154831b42f43d7914a8263523443d412987b60c92089c5bb20110426967826f0496007c9ee4105880e685432040e59dd664bc76a40b9a28a45347cf9071023a539c2448deb2279028615682c103f23f2204ad30f2b62454a03fc017303501ee030801501160124a6887f902ae0c2c03d897f04e64e04bf384c9062a092c9ea839b27920aa203dc081002a022ca6887f908a209dc12583f524960bc44c38cc3348e10cc6df84c922a645343b082bd295501be0ab8155002a022ca6887f912fe09cc9c097e709920c5412593d507360aa417a826d355d00eec4589991c3900de01b8015009253443fc803b010205540ab806f04ee0be4125897f1bca1f74695815702aa379414f8081002a0124a6883a70142020ca82802f023204a47238e030d3667840828ea3030a00447fa90011f7e24d4805406f8ff2492c1788137352900ee3fc945105ce0204175827727026a5201bc2c129990046ae885c10671000e02e90f500de43cc00890471fca090c791930f11022234001824d04b640b42f2821300163e0c901973a801f0cfc25b400380060044823824300ba485ca9e82fb21ea3f94852803700de35f47c192030c7e197401c400380ba43d47f28011208e090c791930f1112215c8528f832406640c0018009001a003c01d403780f60bec7f2806f21e6025476e80370d5235f40089047048609cc03f95d515662204444888321b622349378837313e40b40af85e51bee1834156873d05f20a7c7c1906724060cb203dc6a9002201ec82340958d520044823809500f72c64121807a812b0bec03f86a90022411c121807b047209cc02e827500de02e42039615241e0254808860330ea2b6c5778ae110463d24cc39172817300448238243113a3f9403790f3040e220c41b888512be1aa403d8f23214a017413a90f51afa6404a15859321e2183c1d389a532b643b47c1920300490256008904704861aa403d8f2300ba101c88580b7245643b40378d7d077901fe0089047048622747f2806f21e6081c442895f110e230c79190a500ba5f9c13a86a921ea43dc95a87af00fe478203dc05d21ea438431b8fe51e46485cc80406f805643dc7f2806f0e7a004482382450486429487a8f23113a1ebc7ec85970d9a4dac8768407242e48ac885406f80de017487a802b21ee17fc00890471fca395c0908243214a3c8c3d7930f110e230c04a803900e2203c20390ef26d61d04237406f80f617c48168edd0bde40bc2ee8fe5006e017487a802b21ee172c00890470486238472890a51e46221c3d788c3012a17fc316812100720e9c037407b9fca00ac87b8edd00ba43d40089047214a497444388c30f5e090c79180950c4e3f94008904700ba43d485282431e4600ac87b87af24ba221c46180950b9617fc01c862d02420e9c037807b04b6) (ReplayFast.packedGroup 6 0x40041639a6705460c7a163d1e523c62472141c00d004a061c6d5826f01361aa43fc94c300063eeccc58fbe830f400c18d8095875e0a0a012c09b001a044c6d5826f0d5200947d19149040e220c41b8095076a0ebc00187f9223902565348186804b009404d800d022600fc0aa81571b5609bc3548011080e106400187f9040e220c41b8281012a183a140c5dd2716299204ac3a726f5009604d800d022600fc13993811b560b643548011004a3ddc7ce80952ae6221444185930c6e257c41b8f9528563e7c30797a3076a10940014025813600340898dab002202544448857004a68440c5808b000604161da93b4804b58d4ae8400d8136004480391531f42171c01286370c7244ac82a8b1905f643040c583390c7e003432c90b6804b401c04d91530b8e00fc7d08dab04de1aa4008828120aa43040c58fa92ae600943d281f9323e041489f829f2a290a0604d941c841346548aa41138b82044a01fc209007e0a041a1826f041200fc1d3809b12fe000c7f98275214e4e0404d897f00e609d41398121249a661cbcf881103b2137c2bf893d2316042c0709ab5178d0a063fc8002807f08241b1898d013608241d3836327465f44363882b10522014c45838112fe01cc13a803f356e5dbc926998707825e7a01fc209076a400c10483b50502026c1d3836327465f44363882b10522014c458011007e25fc13782750d521b4444388b50242530c3a3924d330e5e7c1639573065e5a3431a863306950b1e04d91488503026c1b180110832647c1da9148841309bc04d86a900220a0416383632036426c20c991f0da2220c41b8208858f0a040018407013625fc7f981210716417a140c26f0022026c3548281007e0b1c9da90092202164c7aa42c7a76a401a140c09b0d52000c4258281200e454cc80930f0c6e2214895895f084a4534a15808a85030a042e0803d040e2214441895f106e456c30785930bba198c9c59038850340242dd828112ba20dcab582838ff23fd2140d0090cca47947fd842528290826ab58187a2b60c3a0a8d0331cda445a09bc26f0046026c0af8137242e10ec17a8be2826f008c0af813d31be54f41ad4011826e3d1c1c385ff00223cfa09bc6ef0052026c7a286a900120d8c44e8f051e3208243d7832d026e221431b8639094621dc4af8f331e1e3d043328407245504de104832d110e165c8bd40299e0a00240148ef92a4a127c79f40519cea4e2a014c0291e0a00241b1840700e23d0c0288f452446442c125922b1e7a3be4858811f29cd00460088ef880a300a420380711e86002c0048f050b9a0d8c44e80151e26081444188371e7e1d54764912100a23cba014c02900123ae479f83b700163c142e687ef00a3530c786402980123ae479f83b71e0a17345068f2e801700247828ef91e7e002c79783a9093e523c46f888b0b9a0d8cd2f401981022692005cf3f00123c1400c8eb9076e002a00ccf3f1e0a002400c8f431b8e3be200ccf3f049a00a478280090bde590c03883c908ae1a9420383ef05023d1c24e95248023002424f8f051e860ed49d9400ba766127c77c40099e0a3cfc77c80091e8e1284791800b0e7a1d347a194d1320e3ae40a888308017002c7a28ef900123d1c7828981111249bc79f84a12a1604747888005030a00344438967124a22048d189d11e7a3c8c2c887a50f5a3d041518f3308fa5c5425984eb09ca61bc2bb8a5e80173be479f80091e8e3c144c089d11e7a222493784a12a16047478886eb0232221c45a80151e261d4417082ad153100260158f051df23d0c008800b00a23d147918ef9201a3cfc10383a111022224244849b2346213ca7093c9318e3cf47a08eb90032101c21283bb15825e3c799800916bd014677c8f3f1e4653947a0849b00160e82008c733074e3d0c7828f230bb21bbc77c900d1e7e3d1402887a5026e3c4408e83a1040e122424d888111063cf445588372a1a1cf49f086130b2a177c2f086ad0506121c00841378f4a3c142e08f230bb23be480686e11e32002ccae95f3053e1cf478988b306465742028cf451e0a3d0c2e08f231df2403479f8ded1e32080c0058889110a0e84427895f0912126c79e8f4105463ccc31b8667080e0e2c75c83b31a0e06240c3805080174034005811d058e3c4409b8f3f07673ae41c3820723e6491a09bcf23021a5384a688f3f026e3cbc1d38f43053e59dc3aa8f128743537c2e0838780563d0a163c119023e557c79e41cd816e503a052c2c7014a07321c1c7851bd10c46bd483110ffa5ea418882d9056630d40a392990c5a048460b8b45274e30ec5379745133e5d22188d7a905b201cc1888801182e020415997a905b22b8cb7381d7168a16a4604831d0692233c431928d18590c46bd482d901f61a941889377070d0c4604097a907060acc16c83a12d1230d41888a131a3e2c5468e9945304e1bbcbc9431185b229dcbb7831087431a9407d97a905b20e1e548845887075ea404082d92ca6493454787fb0706367ca37807315c630b461a96c527610e0e0f48f252f510c466048b45063a6122159d7a9028e2f8404d827505b209bc1c1897f34d60c4492693a12e3609e415991d5293e4e2a1c1c2d917c204f454585d105550d6e04d824a86235ea40a38be101360b644bf9a6b249a4e84b8d827905662e9c12542b3a5322d146048c3b196e))))) (q (q (q (ReplayFast.packedGroup 6 0x58dc1988785026e3b8477382a31dc60d6408f98f901ce0dcc1d3915b0c1e184c2ef85e1100e01e209bc13707760e9c037807b006e028404d8003080e6454d5382a3318e21e209bc03700de17fc09b803a800b00dc03785ff000a003401d8ed120a203161dd8136813b01bc008803b083600dc050809b022600148f38883106e000c00686a90b2618e43078ed120a60e9c193407b806e01bc008809b022600148f38883106e22144af800d00761aa4c8091e30b263b4430783bb20a101be03d840700de001401b803b0d523d9c31c929c80f701bc04d8005006e00ec08986a900f6011c7b386391eee00fc7d2809d232a000a04ec5ff013601bc03d8037121e00ec0028f670c72044c13a86a906c601143688085135a3ea44448883220214e446e88371f3e0d4c8ad81990336177474b8f6480f701bc03d80370136044c3548da51d86081455988831f2220dcd5b915b1ec901ee6da9161000501be2ff80c500de286401d806f00061aa42ff8037000a031403d8415080e026c0898041040a220c41b82752766183c24f85dd013a530c91387e1098901be04d8113006e01041028883106e22144af8273000a1aa4037840722c2456c534815b2052530c859415b813617fc08980370082081444188370d5200ec062800504e622144af806f080e4584309873d0426456c28d93d50f5e056c1ea9ab7206a544c81d415b84e609d415980770f7e5d92037c5ff01364f5401b803b02265f9c13a86a900de6a9434e842918164102062c09b0bfe044c01b8041040a220c41b888512be001401d82750d5203143fc808b0502183c30683a71472017c0ad806f354a50ac41c905282b7101c28d94bb121e2a841fc40c5813617fc089803700820814441883704ea1aa400180852766183c24f85dd2716027604d81130d52456c8194085808e0e9cbf993a280f71b44442895f276a6a94b43406fa3ca6a94826403f90ca61b2002c243006e00ec04d85ff02261aa4008800d23ce2214441895f106e490c002860f0b2617743318407007e01bc09b8ee080df46cc34c9ab70cea116201fc03b006e004404d85ff0226479c3548883106e00348ad81371d9d001601b80110142026c2ff81130076479c4418837110e230c444926f00060034354803f16320bec097806f356e01ec1dd8ec31d9e062c2f2860d09ba001203dda1120660ca42f287a50f66063430691450bb21cf4af98e9c80df067c772403f806e1aa404d8113007600448f3888512be490c0068e8d224d00de01b800d1d9a01bc01b801101360034766803304de044c354803f12ae213c03d92911f7d01ee01994c323e23fd201fd56b22b63fd4a618fbe806f17fc01b803f030e3f1a01fc03f00061fe4766806f8776400a01fc3a70bfe0d8cb098a552cf100de7ad85ff007e3b3404d826f048625fc09e9003013a000c15d8fcf010a00dc03d806e813b400c01f8ecd0076090c7e18639013609d409e86a906c65dd4880849f080e02742b4836b030a066c0cc88df1b9a21bcad28d18807f400c0398da50136044c35482831f7e6adc4cb8ff48077026c80485c101361aa48a4803b002209bc006803d1dd60eec1038ab3007e220a01dc09b229207b477583bb0396000c2ff897f0d520314090861310461dc401d894f048617648ba9073112a415c86195af2259031604d85ff12fe452400197e7027a1cf43a691570bb2544ca1680c51f6a28cc4ce876114c231a2062c09b0006544c8a7942d0bb209d409e950d02b614343ff80c52f7507b604d91490396000c2ff897f0ff2513c15d9097010a04843a691572a2650b454e4085813625fc3fc944f2fce208c09d82f50ee200ec12181ed010a0c54c20839a857717fc16c87551fe604820e5c5c101361aa48a483b503960b1c81c41cb81420d8c2ff82bb04de072a15dc09b0d520aec77542c7a7be456a15ddab715664472141c3bb252104de00886a9261e220c41b85c70c1e164cc808889109e00f409b96e900fa02dc68341e5801a00441378ee903ca446ca618cf9206d07969878889109e00f48f8413780224c3c44188370b8e003413786a91d863e84559915b1f22530c7b240a1826e0d8c00680110142286493b40a1826e0034137809b22a63bac1dc80a1298611c481c4137826e079404d801124ee07ac7d1413783ca0d8c09b800d01361aa400881212f2a17348f3888512be10642aa86f30cc907960158363001a026c7769921276a0edc8a540a18022173404d86a923ce49dc441915325a6447201fd991061d00360508275001a00fc1d380231d562694a68889d000600ac04d86a900220a0c7ad8fa51f465494ab9849103ca18dc7cd99591f290a0e04d82832012402c15d8fda8507026c354966122ae5984a9296392ae6124c8a886372286656489740a184ea003401f83a7004661748ea94d1113a000c015809b0022101c20c922306ca442cc90963308064504275891111dd00fe006803f29a2000c015809b02fe4ed49d9849d324100fe00694d10006026c01586a9002240248058fbb137623644af91e11fb500965d78fda801b00fc139800d004a061c8018f5b013640240898dab04de09d4354801105060a047fa860f129e255c4a98833111a23744af89bb00060b1c7df8c31299a4e2c031837d31160b9c050930720150b1e04d90090d52004491e838d1cda) (q (ReplayFast.packedGroup 6 0x429c4d2885f074a11b415080b91572086414e83190fd24a1474940b981361ae43c780b88147205ccf240a1a8e2002400a813d0bf6211c241809d0baa0aaa04ec09b2a0603e2004c733002a19fc338800902c21162004c7330136195409e9861001241f4d5140098d021ccc00a8009182e6b5cd374009880e026c9d1960d1f8e168421880090436064485c90b6811b3dbc64c403d8102026c01e807f84ee01d600a84f0807b026c0408733048a00a401c8655027a09341359a8b032a01fc046803d15c22b9c577868b03b62714ba58191290a6394564403db516093404d8029002a00e401e82590462027201ec03d200e41547749037011e01d444b409d802a027460d8c5706466b5c5a4409d813600e432a868b013a30a4611880903b25d2c9168381033d027604d80390d1600a43998655102e5d3491689710702481c0b293a3033e526c0c594e5034a2d42046c733013600e400a8655182e30b45718c35102e075c34589c5245a5e6c28d838106221ddc1f5870d185501fed458733013600e432a807f182e30b457181d70d165e6c09d831080ff286400a85d705420aac3708389263d01ee651800280df538421d404b87b22bca01fc08115ad00ee61a8c1729225d949de403191a22aea012c00d01020014bfe80252f9a09a458e4025800a18b482f8976801b00340158031080e000cbba8d7d06da237c42c886f2a4a3d6c01d8a55004900ee0068031005626f2012c025002100c6018800d0dc202044d291d5080e00141ee803b08da5ff401f829d10be012c0fb8276809758a4119946119be1fa43fa9445262a09a45d380f4807f471c548802b00064e8c9da403b806200343708081134a001406c93d9053e45e417782c505d6471c2c58f150e2a09dc44c83070f1e00deb628312806300343708081134a001401893d9053e028c17782c505d6162c8b6871527fa09da018d55f02925c543708081000a057423681e704ee4d9480f829d0f425182006c003015602044d28003080e0014006862d1be61cf4018839f252a5494b26900120165dac7ad4031800a000c39c8a5502c626c446d88d912ce257ca92900b201243547ed400d937a101c018801505b2000c0028a5508761104cb6851710f20034bf883b505ee04ecd364031800600143bb97f1001b3e848aa9661200d0016002803f006209cc137802b001a534401d8ba9006d00ee056804f009500de01f8275002228b404d824b001a001403d85d329a21b1435f802b04e600c41548e2d017a0284c838dd5061a042460a98ff04a10036002802b0d8a09bc01f840704e600c4006809b000600dc056824300960aac16c807f130e023460a91c30ac600ec773806f0b060edcd67408d800a00ac01f8031080e09cc1378037015a012c155807f130e000ca1992f91daa0edc85e407f800a00ac04d803f0062101c139826f006e02b402582ab02c61afc0068185018601fc7ed8f7728664be485f9acb2b2a0e9ccb390bb068a547203fc03f006e034406180050d7e1b14018840704e609bc01580ad009638b415482ab0486003413a813d02f20bd40ee89d90242285c6a480db2ae2156cd669a031ead012e13a8bc117be2fcc56d80e103ae2034242939b17da05e47b9403184e600140268031007e003404d82750056214cb0799170242305c5a28ae32eb6302201fc005027a026c025803f011a09bc35f86c5013a013c1548e2d049602f40508dd5061a193c9ee81c300fd02f609e84f9149502862e9809b0fe617b41629823072e57a4555409d84e609bc04682d9009600fc002809b29a2003413a86a917c62b6c5e08bdf22e62fb4827941717e63dcc072880d1fb6430c0a7868f34190236025807b8af60012025c0050056000c02580ab2a49012e04d9009000a00ac00186a90656402c7ed87af2eea593a01bc09b000602847dd400d800a00ac00680370006001428b809b00761f5c0278bf2807f00ac0024037807e00dc022851b01361aa47bb8fa30f66593c24b8f9c807f00dc28d9638806f146c28b809b0d524024a0a97751eb61294b27400d8a360044006803d0136145c002802b00761aa401b900b01a6455a01ec03d00663b3201bc09b0a2e0014015803b0d5200fc01b885910ae2594444989d0402402201fc01101361aa40c88f312926430a01bc09b049609bc0089517017a023401f82fb00963f6c38d803680970014015809b0d522564102888701a6230c19490c2807f026c3548b1904823fec89686311f5100de008809b0d52221c4b0894123c24022002c0050136454c01f803720aa1aa48038045359210548a6824b080e18e47d487a50da2189404f9011105209d413990c1015a1eac44088952fce012c8e194730ac1012ed668f573406038406e822e807f001486080370136092c8a990550c72401c2e386a90006012c94e803f080e082201bc09b000a454c8038243006e0e9c0f24037813609bc0029153200e171c12180a1002200f4102888512be00dc895953d05f6221c461800321823e840c5832903f21eccc71914c80f315c47e4406fa00a45440f58f9e807704c448f4037813600148a986a907b219048f2400584de00dc03785ff001a00ec0028ec3018a3e72002c06f002200ec03d841b080e1aa404d8113006e02848f3888512be490c441883711022254001803d001a02747d4800529de) (ReplayFast.packedGroup 6 0x1ae40818015070e0a5c4d9405d82060054337867d00ba206c1bb405d8492026c39980111c920174081810500e201340b7892f035226847af84171dae6972082c103002a2432081c73304924e1439981050a861f340d487c70f82040c2ea866f034106a600897d3217a0de48a241a1858e5b12082c1030136554a081c733270a005412486b10136017401580151fde0c3c12485d50aca14ec8028609228a04148a640aba41a06b4d014067908e019a048c389096d01e601c8349277a233c4668863120625b40488079019a14bc07a409198ae14bc6264079a77a146c28b807329324d2c4f280ad006601e49288b5680f3024428e81031509010e01c804302ca2d445a48b43088e4d62021c0431852033462b81a126bd010e021815b1836308c07185371955010e9af93a7119e3144a4380e4804700ac02181a9000a0f243cc862d004665ea021d4d1000606a4055801502c6001403884072eea0db446a88332a4a402c7ad90032c9a3fd403c8043096647dc7df4079a9a2000c0d480ab002a058c0028071080e5dd41b688d51066402c7ad90032c9a3fd40218fbf247a400423e80792015010ea6880031cd24ca47e482ad008506a6a688003000a01c420380ab2a4a534400180ab038e5dd40028071080e17fc8058f5b2006370c0e287510232047c95681a920021b2473341c7800a01c420394d1346d071624e87512eea0714377800500e2101c1b19525074e0014038800d309d07162e480050dfa25f446e836d080e01c4a699006825753dca68812b038a40144c0888712ce453c37783f9228a12841088590838b10cc4c3815383ba0d0a095c6ef29a204ac09cc777081504ae09c873d000a18b409541398e7a001409c862d038d04e639e813902a60714a68905e838b260444488dd000a000c2549371080e01c482f4153800a18b48aa41398bfe417a095cfa102723db2093c33501c2104208ec68b2ea503be00284b704c200549f981c9130e017c06c87171db638a42d285fb0f2a08fc90a8126818b075c06240a183920d3202fd4272bbe0a7c38587070e1e007406c800501423f14b62805e814346940028047130e3a7c78f8243096e11e41c481c5174e405a02fc0151fda286485e906f1f3a45240019003023a12c49da91450626553cb88401d81422ea4050801d053e1c1c3878005002a3a7c110824300be04accee8f1f234a3a943e187c9096e099407d97cf058d017e02383a52cb2017c73d80ee829725342b3815281430074173801d0e1e1c1c00280a1096e0e244c38231029658249c7875e8297028400e870f0e0e001412184b70712261c9c7997f289d02868d2801d81421e5c002801502960d4c370821f0532090c94481bf058200740e488910ebd0076050814b06a61e5c121801d0fbd052e3cb824306290286002814b014212da093d1a9143214a2050c0a1130e049a0a5c26b02960284121898705f20e7c3848703271e211c1c482688297028410f959b25d6261c06c91c70ec20f5c50c8be08143005407b814b01a2030c050826b05f20774b42821704c2086a050c00507ea12da040c081014104f609e8d44811b0204046423f810208fa0a6c13d029902160408084874b04f435340f3827a03ca036c08100d905d609e8174874304f427b416f810205ba1cdc08108690b4604082d0868f02041a343978102190a18bc13d062d0e560408724871b04f423a438b827a21a21c3c081148d029e09e80a686fb02043e24377827a2e621b9c13d0d5d0d6e09e897486b3020447a40f1810203c21a9c0811445052e040814a869f0204317434d827a17f21a2c13d07550d0e0408cba867304f4433432f827a0e52196c13d1f610cae04097d8865304f45304327827a20b218fc081127d0c3e09e8e7e861b020458b4303827a39f217dc08135c90b96040998685c30204d6342c7827a39da162c08123a90aee09e8e30856704f4b614283810229ea140c13d157909de09e8ab884eb04f454d427381021a72137c13d1369099e09e8a5684c704f452942318102549a117c13d1429087e0408e64843704f44f541a7827a069a109c13d13c1082609e89d883f3020458141ed81022bea0f5c081161507960408afc8397020457f41c381022be20cfc081160900be09e802e83370204575419181022b620c6c08115c9061e0408adc82cb0204564415b81022b820a7c08115bd04de0408ae682630204571410981022c7a07cc081165103d60408ae881cf020455140e581022bba06ec081164d034e0408aca819b020457a40c581022b4a05ec08115a102e60408b34814b020457640a3935e305457b402180560082011c799097e0f24b21806501020054a6895cb134a028c3b7802300e210ec2268e0081471e6425f80a507920194ae585ef0c5a09ccd5b862d13c637540409685014616b2052c3c90102269403295cb0bde0bd415482e7307a3aac14e8dd501470c345234029810200a2050c25b043e09dc172834d069e099c2fa80a4813b10dcd43844080ff07640dd81791a35002604080090053026c03f4009848a0054040813d04d6098413180090142018c8dc82ab019a175422c85fb15720272004c09b0072098c130826b048a1ccc0409861052e175405c800900520ddc00193a30606305c61680a3185502e6040824504d6098c14b85d5019a1ccc00a813d00c6))) (q (ReplayFast.packedGroup 6 0x15044fa41298e1603dc01581291c521e5c097808b30826baa097c005005604a4714812f0e1600ec007809b074e09bc6db835d07ba122c5cb99fd276a34ea097c09b001e03dc385802b025200ec7f6881b05de38a43cb8e090f2a006416282f7213a060cc0f8451115a65ec1ae83dd09163a94b00907501f604bc0cc95d082531c24381800f0e161c6401d93f2812300ac7f7400f801e026c1ba8003217a127c7bb400fb0821c0c384800f0a820242007d8410e121f0c40d870b032e04ec38587c31c52057c039881b10061cb407b8c9b2432145c04d80c52c0213340078b6303ca24642a69779016e15e2007c00f0135034e430857c8137034cc2087030e121c2c07b881b16d607e4659809b063a32840cb822f0a8200ec66d80390faa145c094889903e230fc6728ebd02ed065e90c8803151208ec133412999ce290451f81f9071215045e7803910c23de204dd8410e1632cc0fc80d31036026c0048ce72622145c3ea41078e061c242a084811399026e385809b19ca1524c0f409bb0821c2c65981f901ee2dac381870909d6041c2a0848126da026c61f8dff0252336a083c70b01ee2dac0b49841196607e401c935f119e21d40cb94bd187e22640838ca0832f145cc0f40d38e161f0c069981f19cd041e18e8167297a4db461f40d3b0821c2c65980f716d61e5c650831d0f2a33940fc851f2621003e0cc80f70e16076c19f800f2e92065c64d8b612b7a2dbc2bb800910361e543ea854d10fa0b6406980ad01ee5de440d87d506ea1cc479386510501034e07b870b001e034c3dd893d231621f416c810683330cfc385800f2e9203dc0cb8c9b0f7624dc49392e703321df43ca85251949066607b870b001e5d2419f81971936034c3dd893d231621f416c86ef0aee002440d87d50332062c083d28f020d0666973853101a61eec49d89152e92206419f84af0156117c05b8ca50a9a5de2069c0d325ce07b20cbc00f10fa0b64ba487030e121c2c07b81db067e206c396819710061a142a08b732db217fcccf4197801e1eec49b89270e1603dc2bb877d0f2a065c5b081ef16de2aa4b544197a5ce3294554943c801f1c2438580f71036136426681970292003c3fa8793042609bc181859b16ca0b64cab4197867e326cd4f8b6c801f1c2440d872d058e200c4ce869f001d05de0e881cc82df0c841c1416d8e66065a0b0c7331c4101fe0eb807e82bb001425b414d8ff607fa03ac075112105160a2921a8137026cc3a4145a6aa0022097c44903c9045e0da82c282231f049f840f18012585202ec05d228103ae078839c81630e9c088406180462ea2005c2d903ba0e9c002800b016217fc0ce862d05de01842288df306ce008c9c797bb31ca0e142d1832a81630e9c009c0eb068e00140ee806102f200240c281170162004c06b80110006110421d91531f42127c2a783d92b32318c07a8c5d20b6316a009c00b002502c60bc800b0161045e1a3800503ba01840bc800b05b2045c06b81dd00c205e400484410a2e0dfa08bc03905b200246578003076a09b4d67865d229103ae00580eb1336004a075c179000a002c16c87152ede649c07591548017001408b840705e20bd4173983d05b205e400481dd030a0d7c06b899b0a9e4ffc981824b105e5b8425b825f03be38bc2ec80090016000c0b680eb2fe20ed4092d3b50dad045e178800505ea60f416c811733ba0694ab8817924fa04bc52a8ba70ebe1feca2796c4822f0bc4002817905ea60f416c81dd0a2e045c0de8177033229140928a1322e60b7c639412580120492097c0eb228d049632097a2822f077451e834317510416199834082070cd415a82b703f50026004803a804b1514d0240098e660094004801501e700ac15540c585060312004c24900110316bce80c506f90326254895080e3026c00a82d080d32f940fe865317d900ee399803b013618b4034803b0b9e026c92c802500520054be68245220603cc98f84b680d300ec014809b002a1ccc0348acf295d01a601d809b0f2100ee0388029802a13c401480318d02032402e40298e2a00ac0188245002a4a140148733004a0c545f08e07025d00c600a8fef104a09fa014c10300d200a401882990b4e00540f4803a82071ccc0148031002a0a64012829524ea167c2d3810280d300a401882990dd20a5403487330b3e169c00a802524ea040e1228f5c80d3026c92581e9096e0914a3081bf34c246da01dd29f24ea0c22018c125002a1ccc0af801525620092014c733005207a401882cb002a0572018c015007613cc018403b83d200a2018d1b70053017404d80150ce219fc159802924b24932014c07100ba026c00a85d500561b8434082450e264a147f7921905da09dc0149653022e01a425b4029843212da012c09b002a07dc25b8029004a00ac00a80311fde217c0fb805d0d02091450e8395007500a601880250056017433f8671002a60ec18b802902c2467413b4031802a07dc02e86810cfe19c404d882f00620514618814d005100c600a885f03ee0174340824500e6040c848809b096e5e7c1728cdf03b2160424693b10062250a081d6c500ba1a04012867f02920782012c0150556017433f82450136005403894d124b20092038c015136500f62d998308013002401e405d81360054081805d0e6601c4cde877680e3026c02e8249048a) (q (ReplayFast.packedGroup 6 0x92a02ec7c90f8600740158425157e0f32028d47102b900de015801d001e509478a842d084a15342038029006e014402e884100be0e8c25f809f0162000c89d8f9d0926191a04fd9fb001e03b202fc01d001e00dc0288425080e00a40328a190345017622695932c2d014600e842507ae00dc032801d001e10b42a687c30f921f3402e81cd1bc6092cace953d072239c4028953d010e0a3a02ec3a7003a003c2ac842d084a153401487cd049609acace8233305603fa01bc037003a10942ac842d0a9a00a43e685170496567449094710592017403993a3079a00e40e59065190101769d1805d079a2e4202ed3a300ba07441e6810880bb092cace9471044e01cc02e8039179e15bc07093af24c90176125959d274601741e68d6680bb51c4125822727460f641e680390212322c93288a7118a47246df8d6480a30dcccb24037803a1094216854d080e00a43e187c90f9a092cace8921059251c421c8fed07a24e8c007800300a20da42618b7b11be1fec1128851111604541028ecc803b00a43e4800f013e051402f9425005600dca8984a7244a0074a3893a307a200e45b281cb197a331c8318c80803b00ac3e4809f028a00dca89800f00be129c1188f1507ae0e8c00e815e80a35b140bf4037806e00a4007809f00be140c07592970dc21c5c2ec85b90f9a13ec0158003143201741898125187d00de0148051001e027c02f850301d64a5c3e487c309f600ac01b8253238e02a201bc6e10e2e17649d1803701530064b7d4051801e027c02f850301d64a5c37087170bb24ff43e687c90f8600ac054810f00a20f343709425080207ec1c88e7113b64e4409e410f8dc21c5c2ec83d681d7003c3e687c90052027c0a2805f005602a412594250802145c490824103f6093412d826b1082069c2ec80eb074e0e4407fcc69034903ae0a199c31e160dfa054c0a90495017e01587c9013e051407f805f0542087ca8984fb0052003c08780eb2746090c553803796f600da075c0ff013e1f0c3e48abf01d60fdc1c5410f8f92027c0a280ff094e544c1eb40ff8e0e1c3c04f87c30f921f3412591b325560d1455f845928e224840db9a15053e4884002409f81fe00a404f855d06a6017c150409f801e509404f405d80060044c85924111de1064908818b06aa017204fd5f1242a00a451e855c8053081c10889490aa6152430193550f92003c91f809f0462485472585a5284a043c01442118aa61524007820700be509490a42078aa6152407fc7cd1461001600280fe808700140214079800a01e2040c00501010236002808c83ff001419e41fb800a08a2036c00500d900e6002803883f3001449941f1800a0d620f7c005050d033e00280ce83db00143af41e5800a42ba0f0c0051425073600283f08393001418f41c7800a226a0e2c005348d06f60028e1e83730014c1e41b5800a4b020d7c0050c4d06b6002882e8353001467041a5b5d62892014c0050051043e087822283475dbccfd41a1801e46420cec197033a314435d8c22833b20448b99a0301c6306a03bc0771855066628d819705f602dc10e419782b645cc072418990da016a0c1c0df021505b621684a682234e9c5a3410d813e06e207fd629096d016e00180599da605b407f908d0c6e0d5c7e781f329a242542dd8e45212201247b68041021a081c44081830e7a1d343a2875320be016c847848929c20e9c1e3908b0bc629a44a286ab00b1016ed4c91950f4a101c6584059920e20cc020863703e6047c25a95ab0da60164235838f19620f9c277805b022206240d84183a9a242547e78f6d0082081c44188370b7642448c187f9211504367b68fcf212223b40088197021a128424d90992a26424a086cfcf11da00447b694d1212a043484c85c503060e9c3d6812a821b3f3c7b694d1212a16ec086963a832f3f3c47680111eda534482f9513212624b404540ffa9a2424402480ff213268f40cb9092821b220c41b94d1212a460c086908a832f3db47e7804129a242541038889011649bc62140ffa12a16ec7e790910e9a03fc84987ad09325f020c1cfcf0a0e3db207fc2a3211e03fc7b6416d9da6238c84b41618826432a09fd28d2a52299c149412f80a60154a44412998762d149bc8c168247001431640a7865a01940534111900e1e0c29587b9132a263c4c283e50d561d62083c0ad069d03de02a803281df09340ae408f827e20d2019c639011e00cc03e88351092213444a894510aa09f46b440a18866004204ed4071ad9026e07182d681230224928402589aa1c7c25e81af004901c63f28a5a80536a2c25b4027801e009c014883b02c261041d684b680530bd4013c00f004e1ccc0b6997c804f01c400787d706ea04ec28b95d30bd20b64c20824f1a15003e0159841001e607c01380090122003c38187090e1603dc40d87d50f2e1e549428029049a050c73096050f4e02740774029820e12da013c2630122009c714815e804f098c0048091001e1c0c384881b0f2e00a4013809b2b82044412687092b820024048870b01ee39840a1409b84261e5c1c980a10b1a39840884027802e009c8ca832f279100a694282ef00ce098c40d87970e164a141778e09012249f49c787090426041c0d1875f1b6e048c007809b0e1603dc40d80290faa42741ae8a750b5611045a340918252024409487030e12) (ReplayFast.packedGroup 6 0x256c4b28833234622dc0848be500d2057419f82dc8213075448095f5251a52640b094e302121492034c0fb0d4a4d94c1591a917d62fa41ec91c8806f2fb401c9261127a25b440a800934ee1ad40348bc10d0a03ec7cc91a9006e453a089cbed0072205434386b50c7218d431b9265120235b45e08be526ca2faa088c5310de21d3c997957d0d0e47a203cc1fd00da2f6c01c8bed09b6075408880790aae14c49308937247224ec4c281150dde464c38e87e5022504564fb89f31042043c5f68039001243ec5f5804b054901e65f9803917da075403c811100da14c4930893724723fe438e87e517b6044e0a382eb05aa082c1358843178101e65f681d5022201b40f581c30de60bac03c934303ce48bc0cf411197da136c0888bde821f2fb426d811317be4f6c089810f17da136c39e853105b206145f6803917c60574785839903fa051c9fe902703660562089cbe317da061413581ee82234f6c5f6410f830a2fb4298856517e61cf438a89d6821318d43c1878723d101b608481e7055a2fb426d81d5007214c4930893b130a0614004826b021e2fccbf1882127f201b416c945d074e09ec37781fd178227dc562804b17d5043e5f681d5007214c4930893912f605bc0fe8bdd178227cc4fb8860821304245f640bb9276246c348838108aa114c06d87f5028101b60c28bed09b601b45ef87210e7a075401c853124c224ec4c280bb0de607147f140bb83ce2fb401c8815021e02ec16c835117e5043e39e81c480db0ab401c8bed05b626a4036410989b62f7c16d93da816f02dc270410387da4dbc87d854d1c3605ec23d955e81ef1e140b3833101ee0adc15881b1117903de3c28331081a03dc45f82af294d03fe02d8ed281ef074453940ed82762fc2075d42717e50326adb80552b8d02c60088fa324ee000a055c279156d02a60568420813f1a3407083350206091a04acfa1093e451a03dc05b1d6e04e202dc07300b63f3c1d393b300f301cc0c4406fa4821d546924065901e05c43aa93b080770f34d789a5a806300ec00a806500620aaa032c0650baa00ec004801502761cd2032c2970075017e7ad8079074e400c02f83c70006127c0328023200e01bc3aa8fcf0e66044c0238e9f005e046495c405fa006008c7ad80790e66017c1e69513200a126c7ed9415031e318c0658b4a80f301ec1b180ad14aa59340118f5b200e01e404a8fcf0eaa400a04ac131007201cc16c86d5182e0bc45f0407b80f6017a03cd00300df01bc00197750bfe127c4ff836b11b6235c4918837012a01e48908ff4812b13a40044079a012019403c900500de000cbba849f06d623644af88db1246237c43788d5112a17fc4ff8d7d008e139c25980951ff6447c9788fbf0b7e3f3c74f8fdb005e04640999585233502560b6844f04e901e603780032eea127c1b588df10de01e413a81190266063c7ed407980de000cbba849f06d623548d185ff13fe35f47fd840904863f0ca8c81e30a3e494a037c05f2a1e544c80481132006401424d806f29c240147fd90030bfe0e9c1e38ff52306253c4ab892500f2400436f84e709665ffc4fc8eff3532545417a928480f3103c276406fb19a017e0119007201601bc00190030e9a3d6c250950f201216f403c83c71fea460c4aa896700bd01e603780032a1e402403c8023200e402c801874d1eb604ac28b87ad1876068409040798046401c0378003012a400a037c02306c60c6c037900b0046401c3a6900280df3d6c80584a90046401cbba895080bf3bec045405d825e060a029c0f713d1012e40a9973127a25b48c58937117248e44a181690a3e0764346906301c2049c4f49265340e4194a6594d500a617942dd80328087009c1e1813b135e010c61483c30276012c01c80cd144e28ac40a80c50afa4ef460a886102ea0e84a308bd88097009c63b4043878604ec062803910121e9402f89c716a2272c0b28b4300ba012c221806f008630543d981750742034ca308b3a80872d0c5a880c500f2010a037c0390d161e949ae89c5182a00145a7405f878604ec062803910121cf41d3805f274e14dca2d815b127224f447b918b12da01bc60d809f18320bec32e85050156108c35982fd2342032204fc039101205749b2845718420f64d0f406fa8b624f44b6918b0a6e202434580e328ce57acb12928d307e02cc1fd405f878604ec06287a50e7a00e40728c2300ba0c8c9af804b119e110c34599371e5a240c146804280971e940258b511692057407d947126ca115cc5787ff07de4ef41ad8f7280974e9c628815d26ca115c0258c6c80bb04ec1e1805d0222311202ec3c3027603143d280390a3619741388c1502ba05d41d09460808b2f7c9d38b3c8053308c632913901c9003ea13800e803b096401c400f803a003cbb7401d8052544c007801d0f9a1e94001912720064524b8880450c6e47740918085143100a6221801d0f9a1e940088029224e400c435914880531f340158011088600743d2802900ba631c90b80031afa30fc24f8f9516223e8a02ec6df003a1f342a6843b08fe1764aec4029801e5b1400e87cd25021fec8d481bf16fe4e3c03795e0803b1f0c3e4800f005200742038425006e1c3c015805d00be0fbc1a2838b05762afcb6293a333f5017e3e6801d085a1534ace824a80bb00dc383870f003a10b43e6805d2556)))) (q (q (ReplayFast.packedGroup 6 0x404d758c1511ee24ec48d845707b20fdc20f8363006a012e01e80270e7a60aca3895bb070217ca01ac6a501f600f414498af0022512c166802103d900b602b8c070072056c93c8937124e51a41ec96a902020c8449e896d007a0e9c013880f13fa2804034804b178e00d422b8c1d1836508c232983f07c200b201ac9fd007200f41d3815b1402015c6039279126e249ca3496a902ce24e44398027101e409c05b819307be00d406f811f1069015e01c815b24f224f44b6918b127221cc01e83a7004e203c4fe8a01020629348e18bc7184201a40b48057183205dc81380b70326306c06f809d006a1e1c3c583f30c0e38aa02bc03902b6009c08180692386308493c893d12da27f4500840700ae1f8c3c187870f160fcc0169a0080af00e40ad8027020601a48e18c21140227f45268bc724f224f44b6918b03b200f41d3880f1ada65341ec84571836038c345962500d6526494683e307c2015c30380b308ce5502080c03902b600f40ae8101180e08cc0028c21022649e449c8873022a2d0c08395e6822b00e40ad811324f224e44bd8101180e0014610815d004e518c61482ff1839044e0808c07000a30840ae851f0a3a2d0ca318c288203044c5a181110072009c407815b02262d0c0b3833102ba15dc00481d9007a0e9c39e89fd140249e41829351126e24f405980af231604049468ed51836022cc1595bb066d040608084630236461a089c85f02b6076401c81130a36498449b893912f65ccc6148f77124e24ec4c2803705b2009c78f82e7183a30845fb84db2d52125413d41139832044c4cd8c288227009c0ad87851e2e3072088c5311839040e113802702b600e41198bc73536040a067c2d9012100f660b8027007a033a084c45d11f9033e013873d03c2048c8a3403d89ba3072013c12102b6044460b8027185204240678c1f09a600f40398113168600e440a84cb126e22e460e9337184200dc17a8115180e529c1538510822b27f4500815b007258a44bc8bc68227002c28741118242043c021410982260482067c121022604841cf83810292056c01c8577102a076406783911836038c345932d2c4a01ccbdd8027135d033e0678c1709b23072067c12102b600e4093812102260484cbd845d073e0e040a4815b007215dc0ec9831126e24e447d892710e657d460d8445007a009c0398c292f762d0c4d7971f1842307406784ad06c2042460394b92c522f1a067c12132f60e7c60e812b024a04542bb8111001200dc06798b703fe5b02095c15b0072049e48a893b3062044a08acc1d024265ec22e815b007212ac08a8125306257ac844893918361f8c4bd8445250600f40398ba9316e239a092cc23021e4dda08ac1210212044e09d8c22821304841cf838102b600e4c18893711f657d460d8445182e0ee401ecc1702b604840138c290072076401e839f32f60e0422e8c1d09b214bc47f93d3127617fc474891502220efc08484ae82231bbc3bb810f85ea00da01ecc1702b6048401c8815183e134c2659975007a24ec60d80e112362f1ca38838122e260ec2f9410986c6056c0138c29007207642bb8009073e65ec1c0845d265a211460d8c21183a13641b2852f09523064832918f07da2f1c056843f0a9e13fc27e8b430a22518460341038ae660c207ece6102b903b60d68e2e81d756dc0c19610803b1cf400e40638bb2509c031813b05e502ae1508036812f0aa401b4091855600da03cd45b127225ec49b88b90a6e1e1419094a7250602ac01b406d8a9a509c00493bf020500de01b806d24962f7a036c03701da00e401b942717e603ac03c8b3d01fa02440fe803706464e0c46788c9119a240c4bd896d00da30fc6688a37147614f46f482ff0f7a1ed490e80970fc61dfc3c083f30cb602bc071883e80db4e0c464897b119e23141918037262a4dd43f5854700da0bfcb8f997119c501b60fe9383119a25b4464897b06461cf401b94270e2a02446728ced30ae37a43da914b07e601b466e40fd80f202440fe80370cba4de407e8b6d0f6a2da207ec07903fa0cfc01b94271ee63cb2075c03717ce03ac39e8037284e1c54c2b84d12295025e0fe81d7035208b46664091812e02445f84097806e509c5f98039102e07f404b9809119623344c2896d17c2182cba987e517ce1cf4c2b84dd0ead025e191803702f22cf2048c13b006d01e60bc803680db038c2ff8755155a170c14940458a2e025a01bcbe717da00dc0228bdf00da45cc03ac2d910bd00de01b8b3c80db00dc5f685170a5e14b428c806d00ea0242036c07917da1464296806d006e2f7c07e8b5916de5d24b149aea81fb2fb45ef87bb128623440ed8517001203f409a85330a4503f65ef802717e24fcc3eb93ed06a60b649d0899b2f4901d603a879519a603f45b74091826a2dd4549852280f32fb426d8bf109b214bc28b8037004e04d45ba80d716ea024461d406d849a0574022c03707ea2cf201bc03717e261045ef803717e22fb40ea80390a6249844a188d12706009c5f9403783fa2fb401c853100d2136c02280370c0e1bd4c1340698c021a24abe404597da075401c853124c227dc4f9893912f606140b7804517ba09ac4308bc0806f2fb40ea80390a624984087840700f227dc4f9806d09b61cf449e896d231624dc49388fb24722fcc08898270bfe071408980370cce) (q (ReplayFast.packedGroup 6 0x59407a995709b64b9c172803702d6053a00dc3f524960e9c027803900d6007440a8051006605945ab89cb138e2cfc0ec98410242006c5a089af01a5006e39081d90d1a18540708815066a1e14239801b091e12ec206885b114a181c30088bf340e007c0854033a49601ac028801d009e61040ea8039102a1a341fa81e7066a048401980cd0736061c30a8721031a014c49b923908e60f940a78783014a470c0c0822704ae562406d81371bb60fb40cd80e7017500ce1fa805b00721a341d380e1006614dca2d8079340257dc83289370cae02cc02a807d24722124b378256806700e483180e103ea075440a868d074e0cd45158c050e42083c106805d126e24f491c88b907ca462c4b6825707e6681c08594cb0c0e00ca02ec039135e49e202dc1d500721a341d3805b01c2210c45188a7247222c4903886312d260c4a2d9a07021642843aa87451456289c60280af01660afc02e808e80b700e440a868d066a03341cd81870e42014c49b923908e60f9412a814f0f06089c8e180a480a300e400e8815009e1a341fa81e7066a0bac0289841152e488409087eb33d2082ca61944f00b6075403680cd0736053c0cd8c7f0f0a1c7c1a5406d80721a3442188a7240e516c37b8c6a80b700e4346805a80a30bac028405b82ca2d34421934f0ded00760278c77003a0bac028814705d600e440480e501c20fd45a8868d03ce0cd454b9221181e1fac10a82d3041609e44f488a1294d0076072803918ee0fd45a893f7188a20240e880e10d1a079c600803705e248840368c6d003a303cbea832102ce03dc02d401d81ca00e48be942931ae470c1458227027a499491788a71dee240c1ec83ed003901b601c880901ca0744070868d0f0605a404f805ba1d6016c9178c6480d7469401b4053a4c200e200fc05324c9005e00b801f047202d2022c1db0aee002439082db2b0e0114ada406983ce48840be81f7027a45f401e4051afc61ca4028938b30824c1c048405183ce394a027c051004e013c9258bd280a30cfc0ae404f82ba2f3c1fa8b3b0322076401c881513da27c4298857d127a481c8c581e7006e61048d2812117b2136c03480790de60bf45e298270cb6195c3558a97178604143d487830efe16645e88945111e060444080eb1c4a648c7de404d8046057a01fc03f0af5012e19384c8807f00fc1e2805702ba51c40878121037a174c0d781b501b20b6439983a729a217fc1288037009e092c119825d022e4acc03087b7004e00e4062977b153e02fc627403f82465344c5b8036803b4d2c628400b8242002c925801d001605e4a1383a7024605740138039007e05945ab81d72182239c60a8b21172a01ac3d78972807f002c0ae803f007200740268027006e0c8c0bc9427019a305499382331642337c62b403f807201cc013815d003a002c1d3812300960b64036803f00e213741d8805101f204743458a9f12e206acb344071803a451a01fc073003a05e4a1382cf00e2333c8fa803f017a2d1c38f830080e3135c05c80bd01ba0c8c0e9865d053501b60398027003a07a40bc9427074e048c74184dd09ae01b4028891718d62d349bc8bbc80db05e4a13808c80a3115c9ba84251421012e00e83a702464254005815d074e048c013801d02f2509c16d804b182a4302025c03716422ad4860400b80a2009c0ae800b018a048400e8039009601ac01b806d0fca1d24b6c8b51330a01c49a3406d804e00740628039074e01ac01b8123218201b4cc2807196425dea036c4df1fc5013600e804c80d701c4217404b8dde0144013800b018a048406783a727da5dbc025405180a2015e1788036807b00f40484051874e07da005c3f5024200741d3812300ea002a026c3a702464302025c039199e0482010c021036900f6bfd80aa806b2e9c07e400b80164252016d97702b9009e0168c2302f200b46119427185200e4013880f02b62d0c0e8803518320bec32e85211b0e301c119962918421e0ca20809b1ee6306c22b8983050a25aa01ac02d1846509c614815b0072012c6108c1d006a306c01e8c1f161a4c540a483810fd60424263403d8072012c610802d1846307401a8c1b0d16509c6148027101e1c7c2688e8b2d7500d601e802d18460574a138c290f0600d401380510f6a115c1c08c1f07b2117c26884b8809700b419d8c22806b145c0169375184500b6016851b1832145c088835f168500b60168b430072056c93c893d12da24dc47d803518360a441ec804d185236ec01c815b24f200b401a8c1b0522038c025893d2316076401e83a7158501360ad803913364dfc60c8e6b184100d60258381005a2d0c01c815b24f224dc493803502ba518c3ec8c0707b251a478f8c20809700b45a181dd256e00e40ad9279126e249c47d95f5183600d402680cb02ba03ec3529463180e012c7068f391841012e01e80d103da08249798338806b00d460c802d168600e40ad9279127a25b449c88f70aee30a432e90e3178e02a46b04035805a2d0c0ee803902b649e449d891b007a035c044815d009646ac5ef402d8072056c08085770012076401e8027101e061402b8c1535d600b46108795006a3064036854d18364fcc3eb80e30d160a44b12870707b20e04a279304806b00e40ad9279127a462c01a8177183500d602b803902b649e449c9063178e061417d802d1842) (ReplayFast.packedGroup 6 0x1400b8010800b00040568fdb04e630540e480050ffe0672007c03702ba0bd4090800b05ce45dc126802704963984119800f003a0114bbd84db2f55007600090c11daa03247de4011804e5decbbc851b22e5003e0009427182a3f6a001c15d271e0b3c0f4830b00060f52006c00100bd001e0008fda8007211cd2d40018062003c000800301b2025a001c00d0006004401b82f505e2002c1eb80071855004601b82f102ba0004001927d003a269c5d482d9001a577c126800d0006398400881952ef23054a138198803b00ec01b400d800202ac0878001006e0104019800d05b200a406a80d7018e02b40198003007e10cc214836f0f4e0e0401c812104124dd400f826b08ae009c06293ed033a233c4d788630c0a007409f838d189e00946284029800202ac01b82f5006e0004014804181b20aa2014c00300520f5c0194029806600dc125808100060bc40ae81f104be08d45d4812100720dc41788209004e0dbc01f82d9000600ec37787b701da03141c593ed2daa233c63492072cf600a201dc001055100ce00080ab007600dc12182d900720bd417382f10016009c0ae81310126233c4318cdf006500ee00784070496010401b82f50102089c091803b04d608cc0138039000607cc504812100265d146048b451daa4304a36878d0f1203a42e086010f0a47a48154041821e002a019c039004e04c4616807f027d000601b800105e2003a000c00f0066000c5d482f5001649f401f829f02ba0484000924520ee0f54192400180660124a87803f001e0a7c22d82031112213c93782f50016000c9c7927d17520b9c12181ed0fea030418c80472a0a0104000404980920bc40248033308246947fb8090809300cc01f800302ba003c00a829f0496116c8bb8233040a2224937884f05ea0b9c5d4800b2a0a0124a1380470003305476a822b000201f2024c15d001e0054125823305ce5414001829f17520bd48bb8033007e116c102888924de097c16c8049057a1f5c9408517024231a4022822b357d0126a82829f04f207e40ef8119008e542c1159aaf0095011e60a8f76806700dc019802b008e000c028801502c608f417882e705ea01844438027001606f44b3927d271e0164119946104963edc3f987f503da4ecc92283670cd213240f4804880b3541414e837b023230345a594df063a3dda028c0f3006700dc023826b004e003c00a829f1fda0b64001803905ce0bd45d4800b00a20dec61780f516960f4c1c09245052600cc626831d060e3032028c12d2dc258a4a824045804e224c60a80452ef5012e051802680930a7c00a8c6908fa441c85490f924125e1a023c047006d00ce0018ed5276600ca023c00f00770bc40ae40338fde408a007c00302bd00361eb8003800600da003c131080e00e416c801300ee509c0944003800e0bd4006801f05e2009c090881305b201cc00780030ff251c4019851b007602b44c38179033900ee039800705b20bc401382f50242204c007800d003e0b9c00187f928e200cc043801102e6066498a87e90fda00ecc78929e80770b640088199284e00ea019ca070319000e1d380270072005416c8073000600cc9da80ad130e146c36a8179032d00ce00180b1276a4ecc24f9240801f001c17a800d003e09340418121002a008c00787f900664dd498a854708661fac02380812372018c931845b0406220444a80a1195221e43a691572c6e4162023c00d00664c543f687e9001e001ca13801f02aa021c04187cb05e200ee3b28c15011500ce00382f5001a003c0aa808701061f2c178802700720b640398033015a1b54045801d05c100ce00382f5001a007c00787f906de05541788121002a36ac1008881111a39841268151153a012c0f8834e801f011c006c00705e20bd40aa815705ce008c009802702420b64039800b168a04c40dd91f5119e218c9468c2d02ba03ec3528019002a019c053830703da0124ba2800332164ed2003c023001a01ec00785d90092001ca1381e926ee020c23697fd262a04ec00f817d05e60ae43f695f30a26405a007c007001a008c0f49377010e020c23697fd02fa3c9400f85130075001e006802300f6001c0439195001a00cc021800700460e9c03980ff0e66048403a890f00de003a003c073001a03fc011807b080e01441e3836f00665ff401c8043004e048400f82db28e2001c172979f00ca2ff2003c01f049a1cccb359451221241fc3888c6920a21e94003914880a30034023c3a7080e003e9da8002801b0034007802300b62524039805500b10036007817912920034a13813b0072009c0058c3b18562d149bc8130801f003c0118050801f01740118047055602ac1a9890f00060024125858f001e1f243e180f1276a4e8c55f963e808f0174011806b008e2e9c155824301561b8403483f503ba030c104806d0132510c380815d010a01dc174831080db01ac5d3824302a601a6055804700ba000c0048023021a15942939525276a274c034406b80ba002423b858e80d302541da9a1280bb008c006805180e6016402d800b00aa46941fa805080b70124794400d801a02aa026c2f5009900f6c1d803c80ab0574005831080a300e461a813118762d145028a0928b601e40288c0880a7518460a401b84d6006a028c26b10c2013a019c62900d1007e00d815c803b509c090802701ca))) (q (ReplayFast.packedGroup 4 0x1f5c28b92788043008458d401b86ce0014380400d80360034399800300850036399800c803f013401b401d80aa00da00bc04f062200da009c1b9006d00461738036800300047e9400f80023f32006c00f0006217c006815d006e5ff4008807b000e004c12180170a12000c006800f02ba00440098243006e11b442f8007002e4a24166807b01561b840418087186205341e69af10bf658144fd9aab2895005e01b8027182a16a45ca8323305d004e000803701560d3c7308235027a16c409683dd17fd00461eb800f80023f6c001885f001a5ff400783c700f611b405585d90dc2017c0ae80271cc200148848b95063a2fd2007c00302bd003600080031f9d00160ae823306321fd401640038002400c01b82f100060bd4005815d004e00e403982d9000a00d4009813103ae024c4678863251a30b41839745000d001601b82f10006003401b82f1000605540ab815d072e021c041802f05ea092c0b98237046609747528dcf05c6001c60a94270e1e0ca463440039752000401b82f524fa05740058003064a3f6a001c00f048600dc17a81210016057493e938f05ce0b640018011000a4ff41eb8001018e035410481211fb609cc0228605071a31a2002c2d904860574126800502960f4c4238269003a1fd402940118002090c1eb8fdb0382) (q (ReplayFast.packedGroup 2 0x63c0f2400d8006001ca13924b02f203bc0138091005604ec005801718760004007832303c9000e00a80030026001e00380230019001e0af8057001a008c0068061000e007c0064007801a036401f824f037a1ccc01382d900224e3c93e80970072006c0e781e9038e233c9038021000a001c5bc830d1a1a) (ReplayFast.packedGroup 1 0x180013082003400480072ffa057c2368019006a001401e40018006001c0fb80070016000c048802b001a009c00e80011eda003c61a917310be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39874 : (runProg 6 (evenMask 217) (s39874,get4 s39874 0) p39874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3261 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4211 u20 20) u84 84),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1920,(R (R Z5243 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2652,Z6098,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z172 76),Z3488,(R (R Z7645 u40 40) u104 104),(R u76 Z172 76)⟩,⟨(R Z1259 u26 26),Z4600,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2135,(R Z5421 u26 26),Z2135,Z2135⟩,⟨(R u86 Z2799 86),Z6618,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z354,Z3684,(R Z7759 u108 108),Z354⟩,⟨Z1464,(R Z4817 u26 26),Z1464,Z1464⟩,⟨Z2329,(R Z5656 u106 106),Z2329,Z2329⟩,⟨(R Z2991 u26 26),(R Z6907 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),Z3854,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z5138,Z1765,Z1765⟩,⟨Z2496,Z5803,Z2496,Z2496⟩,⟨(R u63 Z3126 63),(R Z7129 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),(R (R Z7336 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4245 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5263 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2687,(R Z6186 u82 82),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R Z7688 u94 94),(R u65 Z232 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4668 u106 106),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2152,(R (R Z5525 u26 26) u106 106),Z2152,Z2152⟩,⟨(R u127 Z2849 127),(R (R Z6647 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3726,(R Z7788 u108 108),(R u1 Z421 1)⟩,⟨Z1510,Z4866,Z1510,Z1510⟩,⟨Z2353,(R Z5718 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3025 63),Z6993,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z3883,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1814,Z5167,Z1814,Z1814⟩,⟨(R u113 Z2528 113),(R Z5842 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3166 127),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u1 Z43 1)⟩,⟨Z1075,(R (R Z4395 u26 26) u106 106),Z1075,Z1075⟩,⟨(R Z1976 u104 104),(R (R Z5279 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2727 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3601,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u86 Z276 86)⟩,⟨Z1369,Z4722,Z1369,Z1369⟩,⟨Z2230,(R (R Z5544 u26 26) u106 106),Z2230,Z2230⟩,⟨(R u88 Z2898 88),(R Z6738 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3763,(R (R Z7821 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1619,(R (R Z5061 u20 20) u84 84),Z1619,Z1619⟩,⟨Z2369,Z5744,Z2369,Z2369⟩,⟨Z3074,(R (R Z7018 u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z749 79),Z4034,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u40 40),(R (R (R Z5208 u20 20) u26 26) u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2545 49),(R Z5883 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3208,(R (R Z7191 u82 82) u94 94),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),Z4500,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2086,(R (R (R Z5296 u20 20) u84 84) u106 106),Z2086,Z2086⟩,⟨(R Z2775 u22 22),Z6548,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3642,(R (R Z7741 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z4773 u20 20) u84 84),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2263,(R Z5563 u26 26),Z2263,Z2263⟩,⟨(R u113 Z2947 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3814,Z7839,(R (R u76 Z616 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5103 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2398,(R Z5771 u106 106),Z2398,Z2398⟩,⟨Z3097,(R (R Z7049 u74 74) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z787 79),Z4170,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R (R (R Z5225 u20 20) u26 26) u84 84),Z1885,Z1885⟩,⟨(R u49 Z2596 49),(R Z6030 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3237 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3266 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z8 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4215 u20 20) u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1929,(R (R Z5248 u20 20) u84 84),Z1929,Z1929⟩,⟨Z2661,(R (R Z6126 u74 74) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z185 76),Z3495,Z7651,(R u76 Z185 76)⟩,⟨Z1265,Z4616,Z1265,Z1265⟩,⟨Z2140,Z5463,Z2140,Z2140⟩,⟨(R u63 Z2811 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3699,Z7763,(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R Z4823 u26 26),Z1471,Z1471⟩,⟨Z2339,(R Z5673 u106 106),Z2339,Z2339⟩,⟨Z3002,(R Z6915 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z683,Z3864,Z683,Z683⟩,⟨Z1786,Z5146,Z1786,Z1786⟩,⟨(R Z2504 u104 104),Z5812,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3137 63),(R Z7133 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3298 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z4250 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1957,(R (R Z5267 u20 20) u84 84),Z1957,Z1957⟩,⟨(R Z2696 u84 84),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,(R (R Z7692 u94 94) u108 108),(R u65 Z239 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4680,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2156,(R Z5529 u26 26),Z2156,Z2156⟩,⟨Z2859,(R (R Z6652 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z3735,(R (R Z7799 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4876 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2357,Z5723,Z2357,Z2357⟩,⟨(R u127 Z3045 127),Z6997,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z726 15),Z3903,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1820,(R Z5174 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2532 113),(R Z5848 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3186,(R Z7159 u74 74),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7448 u108 108),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4408 u26 26),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5283 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2738 113),Z6470,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3615,(R Z7719 u94 94),(R u86 Z285 86)⟩,⟨Z1376,(R (R Z4751 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2240 u108 108),(R Z5548 u26 26),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2912,(R Z6747 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3769,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),(R (R Z5065 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2377,Z5749,Z2377,Z2377⟩,⟨Z3081,Z7025,Z3081,Z3081⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4122 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,(R (R Z5212 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u49 Z2549 49),(R Z5958 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3215,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,Z7591,(R u65 Z127 65)⟩,⟨Z1181,(R Z4528 u106 106),Z1181,Z1181⟩,⟨Z2104,(R (R Z5301 u20 20) u84 84),Z2104,Z2104⟩,⟨(R Z2779 u22 22),Z6562,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3654,Z7746,(R u15 Z320 15)⟩,⟨Z1424,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1424,Z1424⟩,⟨(R Z2268 u12 12),(R (R Z5569 u26 26) u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2956 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3826,(R Z7846 u108 108),(R u15 Z622 15)⟩,⟨Z1735,(R Z5107 u26 26),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5781,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3108,(R (R (R Z7100 u40 40) u74 74) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4184,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,(R (R (R Z5229 u20 20) u26 26) u84 84),Z1894,Z1894⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3248 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z3270 63),(R Z7282 u82 82),(R u1 Z16 1)⟩,⟨(R Z939 u20 20),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1933,(R (R Z5255 u20 20) u84 84),Z1933,Z1933⟩,⟨(R Z2671 u20 20),(R (R (R Z6142 u40 40) u74 74) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3501,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u1 Z201 1)⟩,⟨Z1277,Z4636,Z1277,Z1277⟩,⟨Z2144,Z5484,Z2144,Z2144⟩,⟨(R u63 Z2824 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3706,Z7767,(R u88 Z385 88)⟩,⟨Z1493,Z4844,Z1493,Z1493⟩,⟨Z2344,(R Z5692 u106 106),Z2344,Z2344⟩,⟨(R Z3012 u106 106),(R (R Z6964 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z691,Z3874,Z691,Z691⟩,⟨Z1796,Z5153,Z1796,Z1796⟩,⟨(R u49 Z2511 49),(R Z5819 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3151 127),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R (R Z7370 u40 40) u104 104),Z35⟩,⟨(R Z1048 u22 22),Z4356,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1967,(R (R Z5271 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2700,Z6298,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3575,(R Z7697 u94 94),Z251⟩,⟨Z1345,Z4694,Z1345,Z1345⟩,⟨Z2162,(R Z5534 u26 26),Z2162,Z2162⟩,⟨(R Z2881 u24 24),(R Z6713 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3745,Z7806,(R (R Z480 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4887 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,Z5730,Z2361,Z2361⟩,⟨(R u127 Z3056 127),Z7007,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z3994 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1827,Z5178,Z1827,Z1827⟩,⟨(R u113 Z2536 113),Z5853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3196,(R (R Z7163 u74 74) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z1142,Z4470,Z1142,Z1142⟩,⟨Z2022,(R (R Z5288 u20 20) u84 84),Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R Z6510 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3619,(R (R Z7725 u94 94) u108 108),(R u86 Z290 86)⟩,⟨Z1389,Z4762,Z1389,Z1389⟩,⟨Z2245,(R Z5553 u26 26),Z2245,Z2245⟩,⟨(R u49 Z2927 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3794,(R (R Z7829 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R Z1655 u94 94),(R (R Z5069 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2384,(R Z5754 u106 106),Z2384,Z2384⟩,⟨Z3087,(R Z7030 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z760 15),Z4144,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1867 u104 104),(R (R Z5217 u20 20) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2569 113),Z5990,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3225 u94 94),(R (R Z7233 u82 82) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3451,(R (R Z7614 u40 40) u104 104),Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4554,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2121,(R (R Z5305 u20 20) u84 84),Z2121,Z2121⟩,⟨(R u86 Z2789 86),Z6570,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3666,(R (R Z7750 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u76 Z1432 76),(R (R Z4781 u20 20) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2316,(R Z5576 u26 26),Z2316,Z2316⟩,⟨Z2968,(R Z6877 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z645 79),Z3831,Z7852,(R u79 Z645 79)⟩,⟨Z1751,(R Z5111 u26 26),Z1751,Z1751⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3118 u108 108),(R (R Z7113 u74 74) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z811,(R (R Z4195 u20 20) u84 84),Z811,Z811⟩,⟨Z1901,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1901,Z1901⟩,⟨(R u113 Z2624 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3252 127),(R Z7256 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3274 63),(R Z7289 u82 82),(R u65 Z21 65)⟩,⟨Z961,(R (R Z4240 u20 20) u84 84),Z961,Z961⟩,⟨Z1943,(R (R Z5259 u20 20) u84 84),Z1943,Z1943⟩,⟨Z2679,(R Z6154 u74 74),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z221 65),Z3521,(R (R Z7672 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1285,(R Z4656 u106 106),Z1285,Z1285⟩,⟨Z2148,(R Z5510 u26 26),Z2148,Z2148⟩,⟨(R u127 Z2840 127),(R (R Z6642 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3718,(R (R Z7778 u40 40) u104 104),Z406⟩,⟨(R Z1497 u94 94),Z4855,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2349,(R Z5710 u106 106),Z2349,Z2349⟩,⟨(R Z3016 u106 106),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z706,Z3879,Z706,Z706⟩,⟨Z1800,Z5160,Z1800,Z1800⟩,⟨(R u49 Z2524 49),(R Z5838 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3162 127),(R Z7150 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R (R Z7381 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),(R Z4386 u26 26),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1972 u104 104),(R (R Z5275 u20 20) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2707 49),(R Z6330 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3589,(R Z7709 u94 94),(R Z270 u22 22)⟩,⟨Z1355,Z4714,Z1355,Z1355⟩,⟨Z2210,(R Z5538 u26 26),Z2210,Z2210⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6724 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z484 u26 26),Z3759,Z7813,(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4899,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2365,(R Z5736 u106 106),Z2365,Z2365⟩,⟨(R u127 Z3063 127),Z7012,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4016,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1834,Z5186,Z1834,Z1834⟩,⟨Z2541,Z5870,Z2541,Z2541⟩,⟨Z3200,(R Z7169 u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R (R Z7473 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),(R Z4488 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2761,(R (R Z6542 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z295,Z3635,Z7733,Z295⟩,⟨Z1394,(R (R Z4769 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2253,(R Z5558 u26 26),Z2253,Z2253⟩,⟨Z2935,(R Z6836 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3800,(R Z7833 u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5088 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2394,Z5759,Z2394,Z2394⟩,⟨Z3093,(R (R Z7043 u74 74) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z767 15),Z4158,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R (R Z5221 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2575 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3229 u94 94),(R (R Z7240 u82 82) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3460,(R (R (R Z7636 u40 40) u94 94) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1235,Z4584,Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R (R Z5310 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u86 Z2794 86),(R (R Z6603 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3677,(R Z7754 u108 108),(R u79 Z344 79)⟩,⟨(R Z1442 u84 84),(R Z4813 u26 26),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2321,(R Z5583 u26 26),Z2321,Z2321⟩,⟨(R Z2987 u26 26),(R (R (R Z6894 u40 40) u74 74) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),Z3843,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1760 u106 106),(R Z5131 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2476 u40 40),(R Z5798 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3122 u108 108),(R (R Z7122 u74 74) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4202 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R (R Z5237 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u113 Z2635 113),Z6086,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3256 127),(R Z7263 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3263 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u1 Z4 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4212 u20 20) u84 84),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1922,(R (R Z5244 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2653,(R (R Z6102 u74 74) u82 82),Z2653,Z2653⟩⟩,⟨⟨(R u76 Z176 76),Z3489,Z7646,(R u76 Z176 76)⟩,⟨(R Z1260 u26 26),Z4606,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2137,(R Z5422 u26 26),Z2137,Z2137⟩,⟨Z2800,Z6622,Z2800,Z2800⟩⟩,⟨⟨(R Z374 u24 24),Z3686,(R Z7760 u108 108),(R Z374 u24 24)⟩,⟨Z1465,(R (R Z4819 u26 26) u106 106),Z1465,Z1465⟩,⟨Z2330,Z5659,Z2330,Z2330⟩,⟨Z2992,(R Z6909 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z669,Z3858,Z669,Z669⟩,⟨Z1770,(R Z5141 u106 106),Z1770,Z1770⟩,⟨(R (R Z2501 u104 104) u108 108),Z5805,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3295 127),(R Z7343 u94 94),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z4246 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5264 u20 20) u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2690,(R Z6194 u82 82),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z233 65),Z3539,(R Z7689 u94 94),(R u65 Z233 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4672 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2153,(R Z5526 u26 26),Z2153,Z2153⟩,⟨(R u127 Z2850 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3729,(R Z7790 u108 108),(R u1 Z426 1)⟩,⟨Z1516,Z4867,Z1516,Z1516⟩,⟨Z2354,Z5719,Z2354,Z2354⟩,⟨(R u63 Z3031 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z721 u94 94),Z3884,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1815,Z5168,Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R Z5843 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3175,(R (R (R Z7156 u40 40) u74 74) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7442 u94 94),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4396 u26 26) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1977,(R (R Z5280 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6434,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3602,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u86 Z281 86)⟩,⟨Z1370,Z4724,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R Z5545 u26 26),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u88 Z2900 88),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3764,(R (R Z7822 u40 40) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1627 u24 24),(R (R Z5062 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2370,Z5745,Z2370,Z2370⟩,⟨Z3075,(R (R Z7019 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z750 79),Z4036,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1844 u40 40),(R (R Z5209 u20 20) u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2546 49),Z5915,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3209,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R Z7586 u94 94),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),Z4502,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2087,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2087,Z2087⟩,⟨(R Z2776 u22 22),(R Z6550 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3645,Z7742,(R u15 Z309 15)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z4774 u20 20) u84 84),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R Z2264 u12 12),(R (R Z5566 u26 26) u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u113 Z2952 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3816,Z7842,(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1712,(R Z5104 u26 26),Z1712,Z1712⟩,⟨(R Z2399 u106 106),(R Z5773 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3099,(R (R Z7052 u74 74) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z788 79),Z4174,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,(R (R (R Z5226 u20 20) u26 26) u84 84),Z1886,Z1886⟩,⟨(R u49 Z2597 49),Z6042,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3238 63),(R Z7249 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3267 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4216 u20 20) u84 84),Z917,Z917⟩,⟨Z1930,(R (R Z5249 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2664,(R Z6130 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z3496,(R (R Z7653 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1267,Z4620,Z1267,Z1267⟩,⟨Z2141,Z5469,Z2141,Z2141⟩,⟨(R u63 Z2814 63),(R (R (R Z6633 u40 40) u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3701,Z7764,(R (R Z378 u24 24) u40 40)⟩,⟨Z1490,(R Z4825 u26 26),Z1490,Z1490⟩,⟨Z2340,(R Z5687 u106 106),Z2340,Z2340⟩,⟨Z3004,(R Z6921 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨Z1787,Z5149,Z1787,Z1787⟩,⟨(R (R Z2505 u104 104) u108 108),Z5813,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3138 63),(R Z7134 u74 74),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3299 127),(R Z7351 u94 94),(R u65 Z31 65)⟩,⟨(R Z1044 u22 22),(R (R Z4251 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1958,(R (R Z5268 u20 20) u84 84),Z1958,Z1958⟩,⟨(R Z2697 u84 84),(R Z6222 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z244,Z3553,(R Z7693 u94 94),Z244⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z4684,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2157,(R Z5531 u26 26),Z2157,Z2157⟩,⟨Z2860,Z6666,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z450 65),Z3739,(R (R Z7800 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4884 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2358,(R Z5725 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3049 127),Z6999,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z3907 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,(R Z5175 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2533 113),(R Z5849 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3192,(R Z7160 u74 74),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,Z7451,(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4410 u26 26),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2003,(R (R Z5284 u20 20) u84 84),Z2003,Z2003⟩,⟨(R u113 Z2739 113),(R Z6494 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3616,(R Z7722 u94 94),(R u86 Z287 86)⟩,⟨Z1381,(R Z4754 u26 26),Z1381,Z1381⟩,⟨Z2241,(R Z5550 u26 26),Z2241,Z2241⟩,⟨(R u49 Z2914 49),(R Z6754 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3773,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2378,Z5750,Z2378,Z2378⟩,⟨Z3084,(R Z7027 u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4123 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1860,(R (R Z5213 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u49 Z2550 49),(R Z5962 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3217,(R (R Z7222 u82 82) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R Z7592 u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4538,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2105,(R (R Z5302 u20 20) u84 84),Z2105,Z2105⟩,⟨Z2781,Z6564,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3656,Z7747,(R u79 Z328 79)⟩,⟨(R u76 Z1426 76),(R (R Z4778 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,(R (R Z5571 u26 26) u106 106),Z2295,Z2295⟩,⟨(R u113 Z2958 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3828,(R Z7847 u108 108),(R u15 Z630 15)⟩,⟨Z1736,(R (R Z5108 u26 26) u106 106),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5784,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3110,(R Z7108 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z792 79),Z4186,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,(R (R (R Z5230 u20 20) u26 26) u84 84),Z1896,Z1896⟩,⟨(R u113 Z2621 113),Z6070,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3249 127),(R Z7253 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3271 63),(R (R Z7283 u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z4232 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,(R (R Z5256 u20 20) u84 84),Z1934,Z1934⟩,⟨(R Z2672 u20 20),(R (R (R Z6143 u40 40) u74 74) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3506,(R (R Z7669 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1280,Z4638,Z1280,Z1280⟩,⟨Z2145,(R Z5490 u106 106),Z2145,Z2145⟩,⟨(R u63 Z2826 63),(R (R Z6638 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3708,Z7768,(R u88 Z391 88)⟩,⟨(R Z1494 u94 94),Z4847,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2345,Z5703,Z2345,Z2345⟩,⟨Z3013,(R (R Z6975 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨Z693,Z3875,Z693,Z693⟩,⟨Z1797,Z5155,Z1797,Z1797⟩,⟨(R u49 Z2514 49),(R Z5821 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3152 127),(R Z7142 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z36 1)⟩,⟨(R u86 Z1051 86),(R Z4374 u26 26),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1968,(R (R Z5272 u20 20) u84 84),Z1968,Z1968⟩,⟨(R u49 Z2701 49),Z6310,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z258,Z3582,(R (R (R Z7698 u40 40) u94 94) u104 104),Z258⟩,⟨Z1349,Z4696,Z1349,Z1349⟩,⟨Z2189,(R (R Z5535 u26 26) u106 106),Z2189,Z2189⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6714 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z481 u12 12),Z3746,(R Z7809 u108 108),(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4888 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2362,(R Z5732 u106 106),Z2362,Z2362⟩,⟨(R u127 Z3057 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4002,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,Z5179,Z1828,Z1828⟩,⟨(R u113 Z2537 113),Z5864,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3197,(R (R Z7164 u74 74) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,(R (R Z7470 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z1150 u24 24),Z4478,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z5289 u20 20) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2750,(R Z6518 u94 94),Z2750,Z2750⟩⟩,⟨⟨Z291,Z3620,(R (R Z7726 u94 94) u108 108),Z291⟩,⟨Z1390,Z4764,Z1390,Z1390⟩,⟨Z2247,(R Z5554 u26 26),Z2247,Z2247⟩,⟨(R u49 Z2929 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3795,(R (R Z7830 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5070 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2388,Z5755,Z2388,Z2388⟩,⟨Z3088,Z7032,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z761 15),Z4146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1868 u108 108),(R (R Z5218 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2570 113),Z5994,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3226 u94 94),(R Z7235 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R (R Z7616 u40 40) u104 104),Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4564 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2122,(R (R Z5307 u20 20) u84 84),Z2122,Z2122⟩,⟨Z2790,(R (R Z6575 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z340 79),Z3668,(R (R Z7751 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1433,(R (R Z4782 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2317,(R Z5577 u26 26),Z2317,Z2317⟩,⟨Z2977,(R (R Z6884 u74 74) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z646 79),Z3832,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1754,(R Z5112 u26 26),Z1754,Z1754⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5792,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3119,(R Z7117 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4197 u20 20) u26 26) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1906,Z1906⟩,⟨(R u113 Z2632 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3253 127),(R Z7257 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3291 127),(R Z7290 u82 82),(R u65 Z22 65)⟩,⟨Z962,(R (R Z4241 u20 20) u84 84),Z962,Z962⟩,⟨Z1944,(R (R Z5260 u20 20) u84 84),Z1944,Z1944⟩,⟨Z2681,(R Z6162 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3522,(R Z7673 u108 108),(R u65 Z225 65)⟩,⟨Z1286,(R Z4658 u106 106),Z1286,Z1286⟩,⟨Z2149,(R Z5521 u26 26),Z2149,Z2149⟩,⟨(R u127 Z2841 127),(R (R Z6643 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R (R Z7779 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1499,Z4859,Z1499,Z1499⟩,⟨Z2350,Z5713,Z2350,Z2350⟩,⟨(R Z3017 u106 106),(R Z6986 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z712,Z3880,Z712,Z712⟩,⟨Z1808,Z5161,Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z5839 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3163 127),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R (R Z7382 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u86 Z1058 86),(R Z4387 u26 26),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1973 u104 104),(R (R Z5276 u20 20) u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2713 49),Z6410,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3591,(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z271 u22 22)⟩,⟨Z1356,Z4716,Z1356,Z1356⟩,⟨Z2212,(R Z5539 u26 26),Z2212,Z2212⟩,⟨Z2886,Z6727,Z2886,Z2886⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3760,(R (R (R Z7818 u40 40) u104 104) u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5058 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2366,(R Z5737 u106 106),Z2366,Z2366⟩,⟨Z3068,Z7014,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z746 79),Z4018,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1838,Z5188,Z1838,Z1838⟩,⟨(R u49 Z2542 49),Z5871,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3201,(R Z7171 u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,(R Z7479 u108 108),(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),Z4492,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,(R (R (R Z5293 u20 20) u84 84) u106 106),Z2029,Z2029⟩,⟨Z2764,(R (R Z6543 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3637,(R (R Z7734 u40 40) u104 104),Z300⟩,⟨Z1401,(R (R (R Z4770 u20 20) u26 26) u84 84),Z1401,Z1401⟩,⟨Z2254,(R (R Z5559 u26 26) u106 106),Z2254,Z2254⟩,⟨(R u113 Z2940 113),Z6839,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3810,(R Z7835 u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2395 u106 106),(R Z5761 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3094,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z768 15),(R Z4162 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,(R (R (R Z5222 u20 20) u26 26) u84 84),Z1873,Z1873⟩,⟨(R Z2593 u82 82),Z6006,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3464,(R (R Z7638 u94 94) u108 108),(R Z164 u20 20)⟩,⟨Z1248,Z4592,Z1248,Z1248⟩,⟨(R Z2131 u106 106),(R (R Z5311 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u86 Z2795 86),(R (R Z6604 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3680,Z7755,(R u79 Z346 79)⟩,⟨Z1447,(R Z4814 u26 26),Z1447,Z1447⟩,⟨Z2326,Z5605,Z2326,Z2326⟩,⟨(R Z2988 u26 26),(R (R Z6896 u74 74) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),Z3847,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,Z5133,Z1761,Z1761⟩,⟨Z2477,(R Z5799 u106 106),Z2477,Z2477⟩,⟨(R Z3123 u108 108),(R (R (R Z7123 u74 74) u94 94) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4206 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R (R Z5238 u20 20) u84 84),Z1917,Z1917⟩,⟨(R u113 Z2636 113),Z6090,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4213 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1923,(R (R Z5246 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2655,(R Z6110 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z178 76),Z3491,(R Z7647 u108 108),(R u76 Z178 76)⟩,⟨Z1262,Z4608,Z1262,Z1262⟩,⟨Z2138,(R Z5457 u106 106),Z2138,Z2138⟩,⟨Z2806,(R (R Z6630 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z375 u40 40),Z3688,(R Z7761 u108 108),(R Z375 u40 40)⟩,⟨Z1467,(R Z4820 u26 26),Z1467,Z1467⟩,⟨Z2331,Z5661,Z2331,Z2331⟩,⟨Z2995,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨Z1773,Z5143,Z1773,Z1773⟩,⟨(R (R Z2502 u104 104) u108 108),Z5807,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3128 63),(R Z7131 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3296 127),(R Z7344 u94 94),(R u65 Z27 65)⟩,⟨Z969,(R (R Z4247 u20 20) u84 84),Z969,Z969⟩,⟨Z1955,(R (R Z5265 u20 20) u84 84),Z1955,Z1955⟩,⟨Z2694,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z237 65),Z3540,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z237 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z4676,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2154,(R Z5527 u26 26),Z2154,Z2154⟩,⟨(R u127 Z2852 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3730,Z7795,(R u65 Z446 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4869 u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2355,Z5721,Z2355,Z2355⟩,⟨(R u63 Z3036 63),Z6995,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z3885,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1817,(R Z5172 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R Z5846 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3177,(R (R (R Z7157 u40 40) u74 74) u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z7445,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4400 u26 26),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1998 u40 40),(R (R Z5281 u20 20) u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2732 113),(R (R Z6465 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z282,Z3613,(R (R (R Z7717 u40 40) u94 94) u104 104),Z282⟩,⟨Z1371,Z4726,Z1371,Z1371⟩,⟨(R Z2237 u108 108),(R Z5546 u26 26),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u88 Z2903 88),(R Z6744 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3765,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1628 u24 24),(R (R Z5063 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2372,Z5747,Z2372,Z2372⟩,⟨Z3079,(R (R Z7020 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z751 79),Z4038,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1847,(R (R Z5210 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2547 49),(R (R Z5927 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3211,(R (R Z7197 u82 82) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,Z7588,(R u65 Z118 65)⟩,⟨(R u88 Z1165 88),Z4510,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2089,(R (R Z5299 u20 20) u84 84),Z2089,Z2089⟩,⟨(R Z2777 u22 22),Z6554,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3647,(R Z7743 u108 108),(R u15 Z314 15)⟩,⟨Z1421,(R (R Z4775 u20 20) u84 84),Z1421,Z1421⟩,⟨(R Z2265 u12 12),(R (R Z5567 u26 26) u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u113 Z2953 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,Z3817,(R Z7844 u108 108),Z618⟩,⟨Z1723,(R Z5105 u26 26),Z1723,Z1723⟩,⟨(R Z2400 u106 106),Z5775,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3101,(R (R (R Z7061 u40 40) u74 74) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4176,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1892,(R (R (R Z5227 u20 20) u26 26) u84 84),Z1892,Z1892⟩,⟨(R u49 Z2598 49),Z6050,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3268 63),(R (R Z7278 u82 82) u108 108),(R u1 Z12 1)⟩,⟨Z934,(R (R Z4218 u20 20) u84 84),Z934,Z934⟩,⟨Z1931,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1931,Z1931⟩,⟨(R Z2669 u20 20),(R Z6132 u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z194,Z3498,(R (R Z7660 u40 40) u104 104),Z194⟩,⟨Z1268,(R Z4624 u106 106),Z1268,Z1268⟩,⟨Z2142,Z5471,Z2142,Z2142⟩,⟨(R u63 Z2815 63),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3703,Z7765,(R (R Z379 u24 24) u40 40)⟩,⟨Z1491,(R Z4831 u106 106),Z1491,Z1491⟩,⟨Z2342,(R Z5689 u106 106),Z2342,Z2342⟩,⟨Z3006,(R (R Z6925 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,⟨Z1788,(R Z5150 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2509 49),(R Z5817 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3139 63),(R Z7135 u74 74),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3300 127),(R (R Z7355 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1045 u22 22),Z4336,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1959,(R (R Z5269 u20 20) u84 84),Z1959,Z1959⟩,⟨(R Z2698 u84 84),(R (R Z6266 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z247,Z3557,(R Z7695 u94 94),Z247⟩,⟨Z1341,Z4688,Z1341,Z1341⟩,⟨Z2158,(R Z5532 u26 26),Z2158,Z2158⟩,⟨Z2870,Z6670,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z452 65),Z3742,(R (R Z7801 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1553,(R Z4885 u106 106),Z1553,Z1553⟩,⟨Z2359,Z5728,Z2359,Z2359⟩,⟨(R u127 Z3050 127),Z7001,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z732 15),Z3978,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,(R Z5176 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2534 113),(R Z5850 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3194,(R Z7161 u74 74),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3353,(R (R Z7461 u40 40) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z1129,(R Z4418 u26 26),Z1129,Z1129⟩,⟨Z2015,(R (R (R Z5285 u20 20) u84 84) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z288,Z3617,(R (R Z7723 u94 94) u108 108),Z288⟩,⟨Z1382,Z4758,Z1382,Z1382⟩,⟨Z2243,(R Z5551 u26 26),Z2243,Z2243⟩,⟨(R u49 Z2920 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3774,(R (R Z7827 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),(R (R Z5067 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2382,Z5751,Z2382,Z2382⟩,⟨Z3085,(R Z7028 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z757 79),(R Z4134 u26 26),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5214 u20 20) u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2551 49),Z5970,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3220,(R (R Z7227 u82 82) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,Z7595,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4542,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2107,(R (R Z5303 u20 20) u84 84),Z2107,Z2107⟩,⟨(R u86 Z2783 86),Z6566,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3661,(R (R Z7748 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1427,(R (R Z4779 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2300,(R Z5572 u26 26),Z2300,Z2300⟩,⟨Z2961,(R (R Z6868 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z633 15),Z3829,(R Z7848 u108 108),(R u15 Z633 15)⟩,⟨Z1737,(R Z5109 u26 26),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5785,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3112,(R (R (R Z7111 u40 40) u74 74) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4193 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1899,(R (R (R Z5231 u20 20) u26 26) u84 84),Z1899,Z1899⟩,⟨(R u113 Z2622 113),(R (R Z6073 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3250 127),(R Z7254 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),(R (R Z7284 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R (R Z4234 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1941,(R (R Z5257 u20 20) u84 84),Z1941,Z1941⟩,⟨(R Z2673 u20 20),(R (R (R Z6144 u40 40) u74 74) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3517,(R (R Z7670 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1282,(R Z4652 u106 106),Z1282,Z1282⟩,⟨Z2146,Z5504,Z2146,Z2146⟩,⟨(R u127 Z2834 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3710,Z7774,(R u88 Z393 88)⟩,⟨(R Z1495 u94 94),Z4849,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨(R Z3014 u106 106),(R Z6982 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z694,Z3876,Z694,Z694⟩,⟨Z1798,Z5156,Z1798,Z1798⟩,⟨(R u49 Z2515 49),Z5828,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3153 127),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R (R Z7379 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u86 Z1052 86),(R Z4378 u26 26),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1969,(R (R Z5273 u20 20) u84 84),Z1969,Z1969⟩,⟨(R u49 Z2705 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z260,Z3585,(R (R (R Z7705 u40 40) u94 94) u104 104),Z260⟩,⟨Z1350,Z4710,Z1350,Z1350⟩,⟨Z2191,(R Z5536 u26 26),Z2191,Z2191⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6720 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3756,(R Z7810 u108 108),(R (R Z482 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4893,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2363,(R Z5734 u106 106),Z2363,Z2363⟩,⟨(R u127 Z3061 127),Z7010,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4006,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1832,Z5181,Z1832,Z1832⟩,⟨(R u113 Z2538 113),Z5865,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3198,(R (R Z7165 u74 74) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R (R Z7471 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),Z4480,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z5290 u20 20) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2753,Z6538,Z2753,Z2753⟩⟩,⟨⟨(R u86 Z292 86),Z3632,(R Z7729 u94 94),(R u86 Z292 86)⟩,⟨Z1392,Z4766,Z1392,Z1392⟩,⟨Z2248,(R Z5555 u26 26),Z2248,Z2248⟩,⟨(R u49 Z2930 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z599 76),Z3797,(R (R Z7831 u40 40) u104 104),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5071 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2389,Z5757,Z2389,Z2389⟩,⟨Z3091,Z7035,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z762 15),Z4154,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5219 u20 20) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2572 113),Z5998,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3227 u94 94),(R Z7237 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨Z148,Z3456,(R Z7618 u108 108),Z148⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4568,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2125,(R (R Z5308 u20 20) u84 84),Z2125,Z2125⟩,⟨(R u86 Z2792 86),(R (R Z6576 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3670,(R (R Z7752 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R u76 Z1436 76),(R (R Z4783 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2318,(R Z5580 u26 26),Z2318,Z2318⟩,⟨Z2979,(R Z6891 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z647 79),Z3837,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1757,(R Z5114 u26 26),Z1757,Z1757⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5796 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3120 u108 108),(R (R Z7118 u74 74) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4198 u20 20) u26 26) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1907,(R (R Z5235 u20 20) u84 84),Z1907,Z1907⟩,⟨(R u113 Z2633 113),Z6078,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3292 127),(R Z7291 u82 82),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z4242 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u40 40),(R (R (R Z5261 u20 20) u84 84) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2684,(R Z6166 u74 74),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z7677,(R u65 Z226 65)⟩,⟨Z1287,(R Z4660 u106 106),Z1287,Z1287⟩,⟨Z2150,(R Z5522 u26 26),Z2150,Z2150⟩,⟨(R u127 Z2846 127),(R (R Z6644 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,(R (R Z7780 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1503,(R Z4861 u106 106),Z1503,Z1503⟩,⟨Z2351,Z5714,Z2351,Z2351⟩,⟨Z3018,(R (R Z6987 u94 94) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z3881,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1812,Z5164,Z1812,Z1812⟩,⟨(R u113 Z2526 113),(R Z5840 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3164 127),(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R (R Z7427 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u86 Z1059 86),(R Z4388 u26 26),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1974 u104 104),(R (R Z5277 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2718 49),Z6418,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3595,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R Z272 u22 22)⟩,⟨Z1364,Z4718,Z1364,Z1364⟩,⟨Z2214,(R Z5542 u26 26),Z2214,Z2214⟩,⟨(R u88 Z2889 88),(R (R Z6731 u74 74) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z512,Z3761,(R (R Z7819 u40 40) u104 104),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5059 u20 20) u26 26) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2367,Z5739,Z2367,Z2367⟩,⟨Z3071,(R (R Z7016 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z747 79),(R Z4024 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1839 u40 40),Z5189,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2543 49),Z5872,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3202,(R (R Z7177 u82 82) u94 94),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R (R Z7571 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),Z4494,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R (R (R Z5294 u20 20) u84 84) u106 106),Z2083,Z2083⟩,⟨Z2767,(R (R Z6544 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z302 15),Z3639,(R Z7736 u108 108),(R u15 Z302 15)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z4771 u20 20) u84 84),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2256,(R Z5561 u26 26),Z2256,Z2256⟩,⟨(R u113 Z2943 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3811,(R Z7836 u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u106 106),(R Z5769 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3095,(R (R Z7047 u74 74) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4164 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1879,(R (R (R Z5223 u20 20) u26 26) u84 84),Z1879,Z1879⟩,⟨Z2594,Z6018,Z2594,Z2594⟩,⟨(R u63 Z3233 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3465,(R Z7640 u94 94),(R (R Z165 u12 12) u20 20)⟩,⟨Z1254,(R Z4594 u106 106),Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R (R Z5312 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u86 Z2797 86),Z6606,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z349,Z3682,Z7757,Z349⟩,⟨Z1452,(R Z4815 u26 26),Z1452,Z1452⟩,⟨Z2327,Z5607,Z2327,Z2327⟩,⟨(R Z2989 u26 26),(R Z6899 u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),Z3848,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z5134,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2478 u40 40),(R Z5800 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3124,(R (R Z7124 u74 74) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4209 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,(R (R Z5239 u20 20) u84 84),Z1918,Z1918⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨(R u127 Z3259 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3265 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4214 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1924,(R (R Z5247 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2658,(R Z6118 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z182 76),Z3493,Z7648,(R u76 Z182 76)⟩,⟨Z1264,Z4612,Z1264,Z1264⟩,⟨Z2139,Z5460,Z2139,Z2139⟩,⟨(R u63 Z2808 63),(R (R Z6631 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3697,(R Z7762 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R Z4822 u26 26),Z1470,Z1470⟩,⟨Z2338,Z5671,Z2338,Z2338⟩,⟨Z2998,(R (R Z6912 u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z677,Z3861,Z677,Z677⟩,⟨Z1774,Z5144,Z1774,Z1774⟩,⟨(R Z2503 u108 108),Z5810,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z7132 u74 74) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3297 127),(R Z7345 u94 94),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4249 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1956,(R (R Z5266 u20 20) u84 84),Z1956,Z1956⟩,⟨(R Z2695 u84 84),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3542,(R Z7691 u94 94),(R u65 Z238 65)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4678,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2155,(R Z5528 u26 26),Z2155,Z2155⟩,⟨Z2855,(R (R Z6651 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3733,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z4870,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2356,Z5722,Z2356,Z2356⟩,⟨(R u63 Z3037 63),(R Z6996 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z3886,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1818,(R Z5173 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2531 113),(R Z5847 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3182,(R (R Z7158 u74 74) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,(R (R Z7446 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),(R Z4406 u26 26),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2001 u40 40),(R (R Z5282 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2733 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3614,(R (R Z7718 u94 94) u108 108),(R u86 Z283 86)⟩,⟨Z1375,Z4732,Z1375,Z1375⟩,⟨(R Z2238 u108 108),(R Z5547 u26 26),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2906 u104 104),(R Z6746 u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3767,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,(R (R Z5064 u20 20) u84 84),Z1629,Z1629⟩,⟨Z2376,Z5748,Z2376,Z2376⟩,⟨Z3080,(R (R Z7021 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4121 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1848,(R (R Z5211 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2548 49),Z5954,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3214,(R (R Z7216 u82 82) u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R (R Z7590 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1167,Z4518,Z1167,Z1167⟩,⟨Z2102,(R (R Z5300 u20 20) u84 84),Z2102,Z2102⟩,⟨(R Z2778 u22 22),Z6558,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3651,Z7744,(R u15 Z317 15)⟩,⟨(R u76 Z1423 76),(R (R Z4776 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2266 u12 12),(R (R Z5568 u26 26) u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2955 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3823,(R Z7845 u108 108),(R u15 Z621 15)⟩,⟨Z1734,(R Z5106 u26 26),Z1734,Z1734⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3106,(R (R (R Z7075 u40 40) u74 74) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4178,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1893,(R (R (R (R Z5228 u20 20) u26 26) u84 84) u106 106),Z1893,Z1893⟩,⟨(R u49 Z2609 49),Z6062,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3247 63),(R Z7251 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3269 63),(R Z7279 u82 82),(R u1 Z14 1)⟩,⟨Z935,(R (R Z4222 u20 20) u84 84),Z935,Z935⟩,⟨Z1932,(R (R Z5254 u20 20) u84 84),Z1932,Z1932⟩,⟨(R Z2670 u20 20),(R Z6138 u74 74),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3500,(R (R Z7667 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1273,Z4628,Z1273,Z1273⟩,⟨Z2143,Z5472,Z2143,Z2143⟩,⟨(R u63 Z2821 63),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3704,Z7766,(R u88 Z382 88)⟩,⟨Z1492,(R Z4842 u106 106),Z1492,Z1492⟩,⟨Z2343,(R Z5691 u106 106),Z2343,Z2343⟩,⟨Z3009,(R (R Z6939 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z690,Z3873,Z690,Z690⟩,⟨Z1789,Z5152,Z1789,Z1789⟩,⟨(R u49 Z2510 49),(R Z5818 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3140 63),(R Z7136 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3316,(R (R Z7363 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R Z4344 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1960,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1960,Z1960⟩,⟨(R Z2699 u84 84),(R (R Z6268 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z249,Z3559,(R Z7696 u94 94),Z249⟩,⟨Z1344,Z4692,Z1344,Z1344⟩,⟨Z2159,(R Z5533 u26 26),Z2159,Z2159⟩,⟨(R Z2880 u40 40),Z6706,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z455 u74 74),Z3743,(R (R Z7802 u40 40) u104 104),(R Z455 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4886 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2360,Z5729,Z2360,Z2360⟩,⟨(R u127 Z3051 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z3982 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1826,(R Z5177 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2535 113),(R Z5852 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3195,(R Z7162 u74 74),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7464,Z88⟩,⟨Z1141,Z4436,Z1141,Z1141⟩,⟨Z2016,(R (R Z5286 u20 20) u84 84),Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3618,(R (R Z7724 u94 94) u108 108),(R u86 Z289 86)⟩,⟨Z1388,(R Z4761 u106 106),Z1388,Z1388⟩,⟨Z2244,(R (R Z5552 u26 26) u106 106),Z2244,Z2244⟩,⟨(R u49 Z2921 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3793,(R (R Z7828 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),(R (R Z5068 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2383,Z5752,Z2383,Z2383⟩,⟨Z3086,(R Z7029 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z5215 u20 20) u84 84) u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2568 113),(R Z5986 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3224,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4550,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2108,(R (R Z5304 u20 20) u84 84),Z2108,Z2108⟩,⟨(R u86 Z2788 86),Z6568,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3665,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z334 79)⟩,⟨(R u76 Z1430 76),(R (R Z4780 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2313,(R Z5573 u26 26),Z2313,Z2313⟩,⟨Z2965,(R Z6874 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z634 15),Z3830,Z7850,(R u15 Z634 15)⟩,⟨Z1750,(R Z5110 u26 26),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5786,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3115,(R Z7112 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4194 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1900,(R (R (R Z5232 u20 20) u26 26) u84 84),Z1900,Z1900⟩,⟨(R u113 Z2623 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3251 127),(R Z7255 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3273 63),(R (R Z7286 u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z960,(R (R Z4238 u20 20) u84 84),Z960,Z960⟩,⟨Z1942,(R (R Z5258 u20 20) u84 84),Z1942,Z1942⟩,⟨Z2678,(R Z6146 u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z213 1),Z3519,(R (R Z7671 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1283,(R Z4654 u106 106),Z1283,Z1283⟩,⟨Z2147,(R Z5509 u26 26),Z2147,Z2147⟩,⟨(R u127 Z2837 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3716,(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z401 u104 104)⟩,⟨(R Z1496 u94 94),(R Z4852 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2348,Z5707,Z2348,Z2348⟩,⟨(R Z3015 u106 106),(R Z6983 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z695,Z3878,Z695,Z695⟩,⟨Z1799,(R Z5158 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2518 49),Z5833,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3154 127),(R Z7146 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,(R (R Z7380 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u86 Z1053 86),(R Z4385 u26 26),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1971 u104 104),(R (R Z5274 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2706 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z262,Z3587,(R Z7706 u94 94),Z262⟩,⟨Z1351,Z4712,Z1351,Z1351⟩,⟨Z2203,(R Z5537 u26 26),Z2203,Z2203⟩,⟨(R (R Z2884 u24 24) u40 40),Z6721,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3758,(R Z7811 u108 108),(R (R Z483 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4896,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2364,(R Z5735 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3062 127),(R Z7011 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4014,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1833,Z5183,Z1833,Z1833⟩,⟨(R u113 Z2540 113),Z5869,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3199,(R Z7167 u74 74),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R (R Z7472 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z4482,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z5291 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2755,(R (R Z6541 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u86 Z293 86),Z3633,(R Z7731 u94 94),(R u86 Z293 86)⟩,⟨Z1393,Z4767,Z1393,Z1393⟩,⟨Z2250,(R Z5556 u26 26),Z2250,Z2250⟩,⟨(R u49 Z2932 49),(R Z6835 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z608 76),Z3799,(R (R Z7832 u40 40) u104 104),(R u76 Z608 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5072 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2390,Z5758,Z2390,Z2390⟩,⟨Z3092,(R (R (R Z7042 u74 74) u82 82) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z766 15),Z4156,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5220 u20 20) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2573 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3228 u94 94),(R (R Z7238 u82 82) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z154,Z3458,(R Z7623 u108 108),Z154⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4576,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2128,(R (R Z5309 u20 20) u84 84),Z2128,Z2128⟩,⟨Z2793,(R (R Z6602 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z343 79),Z3672,(R (R Z7753 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u76 Z1439 76),Z4803,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2319,(R Z5581 u26 26),Z2319,Z2319⟩,⟨Z2986,(R Z6893 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),Z3842,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1759 u106 106),Z5128,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2454,(R Z5797 u106 106),Z2454,Z2454⟩,⟨(R Z3121 u108 108),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4199 u20 20) u26 26) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z5236 u20 20) u84 84),Z1911,Z1911⟩,⟨(R u113 Z2634 113),(R Z6082 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3255 127),(R Z7262 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R Z7292 u82 82),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R (R Z4243 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1946 u40 40),(R (R Z5262 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2685,(R Z6168 u74 74),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z227 65),Z3536,Z7682,(R u65 Z227 65)⟩,⟨Z1318,(R Z4664 u106 106),Z1318,Z1318⟩,⟨Z2151,(R Z5523 u26 26),Z2151,Z2151⟩,⟨(R u127 Z2847 127),(R (R Z6646 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3725,Z7784,(R u1 Z415 1)⟩,⟨Z1504,Z4864,Z1504,Z1504⟩,⟨Z2352,Z5715,Z2352,Z2352⟩,⟨(R u63 Z3024 63),Z6992,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z719 u74 74),Z3882,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1813,(R Z5165 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R Z5841 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3165 127),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z7434 u94 94),(R u1 Z42 1)⟩,⟨Z1063,(R (R Z4393 u26 26) u106 106),Z1063,Z1063⟩,⟨Z1975,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1975,Z1975⟩,⟨(R u49 Z2719 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3596,(R (R (R Z7714 u40 40) u94 94) u104 104),(R Z273 u22 22)⟩,⟨Z1366,Z4720,Z1366,Z1366⟩,⟨Z2229,(R Z5543 u26 26),Z2229,Z2229⟩,⟨(R u88 Z2892 88),(R (R Z6737 u74 74) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3762,(R (R Z7820 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1606,(R (R Z5060 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2368,Z5743,Z2368,Z2368⟩,⟨Z3073,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z748 79),Z4028,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1840 u40 40),Z5192,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2544 49),Z5879,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3203,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R Z7580 u94 94),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),Z4498,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2084,Z2084⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨(R u15 Z305 15),Z3641,Z7739,(R u15 Z305 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4772 u20 20) u84 84),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2259,(R Z5562 u26 26),Z2259,Z2259⟩,⟨(R u113 Z2946 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3813,Z7837,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5102 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u106 106),(R Z5770 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3096,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z786 79),Z4168,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1880,(R (R (R Z5224 u20 20) u26 26) u84 84),Z1880,Z1880⟩,⟨(R u49 Z2595 49),Z6026,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3234 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3467,(R Z7642 u94 94),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1256 u26 26),(R Z4596 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2134 u106 106),(R Z5420 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u86 Z2798 86),Z6614,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z353,Z3683,Z7758,Z353⟩,⟨Z1456,(R Z4816 u26 26),Z1456,Z1456⟩,⟨Z2328,(R Z5635 u106 106),Z2328,Z2328⟩,⟨(R Z2990 u26 26),(R (R Z6906 u82 82) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),Z3849,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1763 u106 106),Z5136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2479 u40 40),(R Z5801 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3125 63),(R (R Z7127 u74 74) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4210 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1919,Z1919⟩,⟨Z2647,Z6096,Z2647,Z2647⟩,⟨(R u127 Z3260 127),(R Z7270 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39874 ok39874)
