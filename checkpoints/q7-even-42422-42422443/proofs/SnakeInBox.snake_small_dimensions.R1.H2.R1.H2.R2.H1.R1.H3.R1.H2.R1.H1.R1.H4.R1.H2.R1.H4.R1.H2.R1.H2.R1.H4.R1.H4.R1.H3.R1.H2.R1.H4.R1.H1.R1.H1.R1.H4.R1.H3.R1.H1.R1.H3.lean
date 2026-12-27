import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s27740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 1116976278524985368) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410282221707) (lf 9298276037806919712880) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 8117333079141820743688) (lf 7852679251) (lf 7852679251))) (node (node (lf 9740061028098951421958) (lf 878301993096364056) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11142328850567594852366) (lf 8265006121918684200988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134471) (lf 860280998322323492) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 1044916484390223892) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 123158389325868) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 864791188308672556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 8560199067492894195748) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 981896881838440512) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 1004423676739420234) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 990889780730888242) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 9150404799263056248856) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532717255) (lf 1004411577682149384) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1044909887320457224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269899) (lf 878307490923020316) (lf 1269899) (lf 1269899)) (node (lf 131954281660560) (lf 9150593952646429409308) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978131) (lf 945846088077295652) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366077) (lf 6567788577942053109796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 1135007172595253302) (lf 10268876933) (lf 10268876933)) (node (lf 8120705081) (lf 15033172012) (lf 8120705081) (lf 8120705081)) (node (lf 843811) (lf 122607895412792) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 765703203366191142) (lf 3219847) (lf 3219847))) (node (node (lf 14832345243) (lf 1135039060579942512) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705601568) (lf 117661569302606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136355080093924) (lf 1044956066809110620) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440961) (lf 909828287046959160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 981896879154085912) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026216531) (lf 1004392886789505044) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555354756) (lf 107214597963816) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 4094058517) (lf 12214255656) (lf 4094058517) (lf 4094058517)) (node (lf 1810525) (lf 1004403883113906214) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 765702103854563364) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 981890282822516800) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780440) (lf 105564793733166) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990819) (lf 14966161468) (lf 1990819) (lf 1990819)) (node (lf 3358995) (lf 8560280133385698639910) (lf 3358995) (lf 3358995))) (node (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 178125514752004) (lf 136354475212896) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 1044956066809086012) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 837759150552727568) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1008892084880736284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14161584277) (lf 1004410478975811604) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259417144) (lf 801722101559345172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 100066497314860) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950965997588) (lf 14630469672) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 139103053766861) (lf 122606955495466) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 891802890870947876) (lf 2056415) (lf 2056415))) (node (node (lf 10805780629) (lf 16107462768) (lf 10805780629) (lf 10805780629)) (node (lf 4362575931) (lf 9150593966940080570422) (lf 4362575931) (lf 4362575931)) (node (lf 16443547813) (lf 1098986069003329604) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 93465736609834) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 702645107438092312) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 1080987069562355808) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943791) (lf 8560027915313891016712) (lf 16040943791) (lf 16040943791)) (lf 3490135)))) (node (node (node (node (lf 548869) (lf 3260771) (lf 548869) (lf 548869)) (node (lf 417827) (lf 10200907800) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 860268901815189512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 828737102253850632) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 963859940656201752) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 117658213859356) (lf 16040452267) (lf 16040452267)) (node (lf 1843415) (lf 860288694903832612) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 136352529055788) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 12482723884) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 8560235096289913225252) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 8855446067257749012544) (lf 532543) (lf 532543)) (node (lf 66527500754985) (lf 111057922941002) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 9003056040948131495986) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8265006119719660945432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998050958) (lf 1004418174752014344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 891787500258377736) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 981874339434151964) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 102258474057768) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357895706) (lf 1044925280483532836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 7305658340891777351716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910035) (lf 112162669617210) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 119860458373164) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 107764957872188) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 828753594928267302) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 9150269686876188377104) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 136353267253326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742795) (lf 1098999263142862940) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 1044936275868319800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 57727112241161) (lf 9150512885654113337368) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668770955282) (lf 1004396185324437524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 738671709997269012) (lf 16712130791) (lf 16712130791))) (node (node (lf 112160656195716) (lf 1597480) (lf 112160656195716) (lf 112160656195716)) (node (lf 7852154901) (lf 1116992771199516712) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 7305712384087305895972) (lf 1007711) (lf 1007711))) (node (node (lf 18143619751945) (lf 1116999922857476160) (lf 18143619751945) (lf 18143619751945)) (node (lf 67623924949035) (lf 131953073193006) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 828755793951522858) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 15369609413) (lf 138555109113976) (lf 15369609413) (lf 15369609413)) (node (lf 13429788191944845590572) (lf 8117233999950018412552) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178833) (lf 1099005860212703292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 112163273441296) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 10469343260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1810581) (lf 1004413777510744084) (lf 1810581) (lf 1810581)) (node (lf 136905775456441) (lf 7231952420594004721684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1224996691971784712) (lf 105564055535660) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 16912449576) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 909832139498405930) (lf 16980386013) (lf 16980386013)) (node (lf 1958111) (lf 1044925280483246116) (lf 1958111) (lf 1958111))) (node (node (lf 101715631349897) (lf 16912769148) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124077) (lf 13691732026) (lf 4094124077) (lf 4094124077)) (node (lf 7986815079) (lf 945864779774967878) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 9002893906963499352106) (lf 3162407) (lf 3162407))) (node (node (lf 4362346513) (lf 8043483061248158040088) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 8265123242996786741326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 6567788562548890320904) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1008889885857513496) (lf 1466531) (lf 1466531)) (node (lf 13758980293) (lf 1004392885984198664) (lf 13758980293) (lf 13758980293)) (node (lf 16443662515) (lf 8117396129536604045320) (lf 16443662515) (lf 16443662515))) (node (node (lf 83572548509830) (lf 1116999920173121560) (lf 83572548509830) (lf 83572548509830)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868569) (lf 882810541331480612) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 9002920916466635718676) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1116999921649516590) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 12885426220) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321697) (lf 1099000916571226162) (lf 6510321697) (lf 6510321697)) (node (lf 17249018081) (lf 1044925280752042020) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069845) (lf 1135026965952036954) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581247) (lf 9298276011418640646208) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004648) (lf 990907373118521426) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 990893079265771576) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 13691453464) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510206993) (lf 1044957718224109576) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028069) (lf 9003001974662858768392) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537279627) (lf 1080953531236483100) (lf 10537279627) (lf 10537279627)) (node (lf 1089971177395601554) (lf 113254932512808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139035) (lf 122606553235492) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 9002758795676143108132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893331) (lf 1008908582051905594) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 1008919572671741996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 122609103093820) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 9002839861568947552294) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 8264843985735028801552) (lf 778273) (lf 778273)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1099005865245966440) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1044943972181000252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 9150593950447406153752) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 860288693830090772) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 747678906030800916) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 119857706909736) (lf 5301985295) (lf 5301985295)) (node (lf 3825508373) (lf 927847081589604392) (lf 3825508373) (lf 3825508373)) (node (lf 1567320846287716380) (lf 1044957720237375526) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 7231952429390097743908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 1671363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 8855301946572114755638) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 990899676537126980) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 8117396148228301717546) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 1117005970976735310) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 6272631650169745866760) (lf 7584210991) (lf 7584210991)) (node (lf 3293521) (lf 1044942872938086468) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 1134992876326191132) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482309) (lf 1044957719029415956) (lf 16443482309) (lf 16443482309)) (node (lf 16712114361) (lf 8560117993903508357140) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319057) (lf 13691543596) (lf 1319057) (lf 1319057)) (node (lf 101717107957911) (lf 1008926169741606952) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 1044957720505810986) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 7453367401470543560740) (lf 2105473) (lf 2105473))) (node (node (lf 6789122479188201341064) (lf 123158994116704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860077) (lf 13691781184) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1044957722384859206) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 8117513241818613563434) (lf 3457321) (lf 3457321))) (node (node (lf 10805813393) (lf 83565836828696) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 8265123247394833252438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 8560036922513145774088) (lf 70926084186217) (lf 70926084186217)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 100065759117336) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 860288693024784392) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 882780298319200264) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033385995) (lf 107212853051420) (lf 5033385995) (lf 5033385995)) (node (lf 16174817425) (lf 1080976071224852508) (lf 16174817425) (lf 16174817425)) (node (lf 16711950489) (lf 1004411579561197604) (lf 16711950489) (lf 16711950489)) (node (lf 9298289549712696230074) (lf 9003001981259928535060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657363) (lf 981884785264377910) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136297) (lf 1671212) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 1004413779926663224) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 765703200144965670) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164982626875818004) (lf 1135030262339436640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 15034056800) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 115455969452114) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 8117450199120411656248) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 131951596797976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 184724396556304) (lf 1098953083654496264) (lf 184724396556304) (lf 184724396556304)) (node (lf 1135043461982863588) (lf 6567779561946705330196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13758505093) (lf 1134996726765027356) (lf 13758505093) (lf 13758505093)) (node (lf 3825623077) (lf 136347495268392) (lf 3825623077) (lf 3825623077)) (node (lf 8191345281055680184474) (lf 1004396186532397094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946140) (lf 7305676355290286866468) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897432) (lf 1135026961187029036) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990891) (lf 127550328922172) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 1098969576328626214) (lf 3326217) (lf 3326217))) (node (node (lf 778263) (lf 927820693310373904) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 134148204101727) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 111057922768956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 837755296490520604) (lf 32438747504683) (lf 32438747504683)) (node (lf 2007251) (lf 81370236289044) (lf 2007251) (lf 2007251)) (node (lf 66528440393833) (lf 765693304540315668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 131952334995496) (lf 13892722831) (lf 13892722831)) (node (lf 7852236837) (lf 1135012667535654952) (lf 7852236837) (lf 7852236837)) (node (lf 123709890977949) (lf 1098969576328912934) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 8560118002699601379364) (lf 2105567) (lf 2105567))) (node (node (lf 101715094462601) (lf 14631329882) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078634) (lf 123157516910646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778560549) (lf 107764958199876) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 891806189405831210) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 138548129792016) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1135024767532761174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 7231862342004387381256) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 8117513259410799607882) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 1134996725959720976) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1098959680724262932) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 891794094777925652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 117660831105068) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1117024657037197352) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 1098971775352168490) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067521) (lf 8117459195324550135844) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 138552156323875) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 828760191998033970) (lf 3391789) (lf 3391789))) (node (node (lf 12953329817) (lf 112160386908184) (lf 12953329817) (lf 12953329817)) (node (lf 120410416455883) (lf 9298239996915272777818) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 765686707470549000) (lf 16175194345) (lf 16175194345)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 303139) (lf 1134990677302902808) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 122606687084582) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 8560054936911655288840) (lf 7852679219) (lf 7852679219))) (node (node (lf 9740061028098951421956) (lf 837759151089598488) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650887) (lf 1004396186398179364) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 81371108704276) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 131952334995500) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 12214255660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 909817291930681380) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1135020366734786638) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 1008918479602712640) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 1044946171204460618) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 1044932977064640562) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 909801897895477256) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131123) (lf 74774038937608) (lf 8121131123) (lf 8121131123))) (node (node (lf 1400971) (lf 13087506460) (lf 1400971) (lf 1400971)) (node (lf 16107700368) (lf 9298239962830412316700) (lf 16107700368) (lf 16107700368)) (node (lf 51133398278171) (lf 1004418176631062564) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 6789149506826970382372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312389) (lf 864793393975787578) (lf 10537312389) (lf 10537312389)) (node (lf 3825541145) (lf 16107044908) (lf 3825541145) (lf 3825541145)) (node (lf 942187) (lf 1098983324787834936) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 6789203551122010554406) (lf 3252619) (lf 3252619))) (node (node (lf 10805813397) (lf 6715299469142098378768) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705568800) (lf 119860592590926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136355549880550) (lf 1044957723861254236) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473729) (lf 8560280143281303289912) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1008918476918358040) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512453668972421186) (lf 860278798225293332) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 112159850840196) (lf 102265520603176) (lf 112159850840196) (lf 112159850840196)) (node (lf 7852236851) (lf 927841584031383592) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057755) (lf 105014501015590) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 6789203550022498926628) (lf 1056863) (lf 1056863))) (node (node (lf 7896026202252887867526) (lf 1008911880586788928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136352328261784) (lf 13691633710) (lf 136352328261784) (lf 136352328261784)) (node (lf 8929278100447367282850) (lf 134148203995196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424531) (lf 1044926380263669798) (lf 3424531) (lf 3424531))) (node (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 138553498501216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 666607515668217864) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 120953527566396) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 1116978477548240924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443400341) (lf 891794096455729172) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710125199416) (lf 8560090972305744085012) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892968591) (lf 107214597963820) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 15033172008) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 882810541734133802) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 909817289648865316) (lf 2056383) (lf 2056383))) (node (node (lf 101715094446217) (lf 16107044931) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 105565599039546) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 1099000917779185732) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 1098971775351881770) (lf 3195173) (lf 3195173))) (node (node (lf 2214797329) (lf 702645107706527768) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 1117015866581385312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 738665112927502344) (lf 16040911055) (lf 16040911055)) (lf 3539287)))) (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 112160386940952) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 1004384089891045384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 684626317392527492) (lf 963877532842246168) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 119857237147676) (lf 11745419407) (lf 11745419407)) (node (lf 2040023) (lf 1004403882979688484) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 8117459186528457113620) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 138549404860460) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 1008908577555300396) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8560280132286187012132) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 9150593972437638709312) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 122609103372362) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 882806686598266936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8855301930079440338968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998018190) (lf 1004423672310235144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 909801898767892488) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 105557411594280) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1044957720103157796) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 8117315080136474017828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 927843788759089210) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 123158993305644) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 107758515421244) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 7231952430489609371686) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 9297843639466133225488) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 138552290541646) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1098979471933669432) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 31338833158153) (lf 9298086838244058185752) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 860285395295158292) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 9002749779680795328532) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 13691543592) (lf 3154255887) (lf 3154255887)) (node (lf 4094107685) (lf 12482723880) (lf 4094107685) (lf 4094107685)) (node (lf 1567320846489067610) (lf 1004413778718703654) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974959) (lf 8560090981101837107236) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 105565330604086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 909834883244310596) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 7231952432688632627242) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 9150449830861283524624) (lf 1269903) (lf 1269903)) (node (lf 13758931077) (lf 963883583645859918) (lf 13758931077) (lf 13758931077)) (node (lf 13429788193594314358828) (lf 8559955857719852957704) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211601) (lf 134148204101692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 981870486713892892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007237) (lf 945837291984273428) (lf 2007237) (lf 2007237)) (node (lf 141303956283577) (lf 7305739396888977145876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187983) (lf 107215269134380) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 123158993305640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 909820589593149482) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 90167201726500) (lf 1958079) (lf 1958079))) (node (node (lf 10805780617) (lf 16913031292) (lf 10805780617) (lf 10805780617)) (node (lf 4094124061) (lf 123157785346106) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 891806191956049962) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 8264843990133075312664) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 8855419053356566134862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 6789149491433807593480) (lf 1974385) (lf 1974385)) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1116976278525018136) (lf 1351717) (lf 1351717)) (node (lf 14832738507) (lf 1004393985495842824) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572548509828) (lf 89620666974236) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953444497) (lf 138548935098396) (lf 12953444497) (lf 12953444497)) (node (lf 2040033) (lf 882795693293994020) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 8117513229723985657876) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946361877) (lf 837769597188259894) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558553) (lf 1008911876090232876) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695200) (lf 122607895019576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 9003056033251550101540) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521685) (lf 1080987066810892384) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564859) (lf 13826097230) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044840) (lf 1004423677276291154) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391803) (lf 1044936275599523896) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 113259898847256) (lf 127005875298439) (lf 127005875298439)) (node (lf 7583948817) (lf 74774039224328) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 1044909887589253128) (lf 16980582645) (lf 16980582645))) (node (node (lf 13758505099) (lf 1080971123422527516) (lf 13758505099) (lf 13758505099)) (node (lf 1089973376418857106) (lf 117653515894824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 1098983323445657636) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 6789167521225479897124) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893319) (lf 1080966176089964602) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184567) (lf 1135020364117164076) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 122609640030268) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 990883183661121574) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 79167790317584) (lf 221207) (lf 221207)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1099005860212703327) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 108858899480636) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440740) (lf 9298167903037351002136) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8929206034056095482002) (lf 828743701672427540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 7231871355800711905300) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 119859854393384) (lf 9731956875) (lf 9731956875)) (node (lf 7852204069) (lf 1008911876090232872) (lf 7852204069) (lf 7852204069)) (node (lf 15101305051) (lf 91266713640998) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 7305739405685070168100) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 13825761358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 9150449851752004452406) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 8560118005998136262698) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 123154966773776) (lf 1564823) (lf 1564823)) (node (lf 56630687883271) (lf 1135020369486250062) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960527) (lf 6567779555349635563528) (lf 7449960527) (lf 7449960527)) (node (lf 3342673) (lf 1098986069003436100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 95667980976156) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443482261) (lf 81371108990996) (lf 16443482261) (lf 16443482261)) (node (lf 17249018089) (lf 828743702544842772) (lf 17249018089) (lf 17249018089))) (node (node (lf 1204243) (lf 13691805740) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 1135026961187029032) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 105014769844266) (lf 16980353229) (lf 16980353229)) (node (lf 8658067577) (lf 8560172045895129923620) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 131955086876784) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 113262583201856) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 108858899685446) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162411) (lf 8560280135584721895466) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 819738698689347608) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 9298167937122211463254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 747672312182259720) (lf 7584194665) (lf 7584194665)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7600878297068635340824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 1004403881100640264) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 891787497708158984) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 819744752848519196) (lf 5033517067) (lf 5033517067)) (node (lf 12886327440) (lf 8043708243428550230044) (lf 12886327440) (lf 12886327440)) (node (lf 136354475983000) (lf 909832139095752740) (lf 136354475983000) (lf 136354475983000)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 10268876947) (lf 1008906383028650038) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 13825065004) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 1004418177973239864) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 7305676356389798494246) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 1135030264486920288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 16107798640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621465828) (lf 122609640243282) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 136349643374616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184725470298128) (lf 1099000913752653832) (lf 184725470298128) (lf 184725470298128)) (node (lf 2023543) (lf 6789140490831622602772) (lf 2023543) (lf 2023543))) (node (node (lf 13758603409) (lf 1135014318951071772) (lf 13758603409) (lf 13758603409)) (node (lf 3825623061) (lf 138546786959400) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 860285396503117862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105000128732) (lf 7453250307880231714852) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429642899) (lf 112163273834560) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 1117015860944044076) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 127558314950716) (lf 1925315) (lf 1925315)) (node (lf 3440907) (lf 882796793678037030) (lf 3440907) (lf 3440907))) (node (node (lf 778255) (lf 1008885487811002384) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 134155384815724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 1098989367538040892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 4764803079) (lf 4764803079)) (node (lf 25841543503883) (lf 864776894657396764) (lf 25841543503883) (lf 25841543503883)) (node (lf 1728661) (lf 122605479100436) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 8117333085738890510356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 136352529055784) (lf 11745222795) (lf 11745222795)) (node (lf 7852236821) (lf 1671208) (lf 7852236821) (lf 7852236821)) (node (lf 14832853197) (lf 1099000915765919782) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 828752498637864996) (lf 2105535) (lf 2105535))) (node (node (lf 10268893321) (lf 15033720928) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 131953610063926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 107759388057668) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 909820588183748650) (lf 3473695) (lf 3473695))) (node (node (lf 2214830105) (lf 9298086833846011674640) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 1008926176989413466) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 7305649318299359805448) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 1044956067077619804) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9739988966106397196292) (lf 734172511369134104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 8264979100320919928860) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 1099000914557960212) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 909808493555843092) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 119857706909740) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 837765192095219756) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 8560181053094384680996) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 981897979403911246) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 131954281152576) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 945866978798223434) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 9002839868166017318962) (lf 3457325) (lf 3457325))) (node (node (lf 12953329809) (lf 927825091356852248) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 9298276025712291807322) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952553) (lf 7231889363602151653384) (lf 17248952553) (lf 17248952553)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 319523) (lf 819738698689380376) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 122608834625599) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 765686710691774472) (lf 7986896979) (lf 7986896979))) (node (node (lf 84122371432583) (lf 878307490654584856) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452199) (lf 13691486236) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 860285396368900132) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 1098959680723976212) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 131954482479148) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1116992771199516716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1004411580500721714) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 9002920925262728740900) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 1008923977362178134) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 1117004870659801152) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 97863783120946) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 918839887300919320) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 1004413776705437704) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389566579) (lf 1098953083654209544) (lf 8389566579) (lf 8389566579))) (node (node (lf 1663115) (lf 927831143905607708) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 990882084351082532) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 747687702123823140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 702645114753925252) (lf 12483584058) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639529) (lf 16643981356) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 1098979471933562936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 801731997163995174) (lf 3285391) (lf 3285391))) (node (node (lf 14832378013) (lf 7084234350616960499728) (lf 14832378013) (lf 14832378013)) (node (lf 12953526433) (lf 123159127523406) (lf 12953526433) (lf 12953526433)) (node (lf 136355549880548) (lf 120953527591004) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506497) (lf 990893080339775544) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 1117004867975446552) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078690807826) (lf 747678908379611156) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 8117306064141126238228) (lf 7986667575) (lf 7986667575))) (node (node (lf 112160656195722) (lf 105564055535656) (lf 112160656195722) (lf 112160656195722)) (node (lf 3422855189) (lf 1008906378532012072) (lf 3422855189) (lf 3422855189)) (node (lf 53332555816989) (lf 122606687060006) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 801730897652367396) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 1080969474624847936) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 134155384815676) (lf 1876069) (lf 1876069)) (node (lf 3490067) (lf 9003056034351061729318) (lf 3490067) (lf 3490067))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 136355548954736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 7305577260705321746440) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260747) (lf 1098999263142838332) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 1134992876326158364) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810629) (lf 1004411578487455764) (lf 1810629) (lf 1810629)) (node (lf 136905775554745) (lf 9002812830075578630164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7600842263877932630150) (lf 102265520603180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 16107044904) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 891817740988891178) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 945846087204700196) (lf 2023663) (lf 2023663))) (node (node (lf 10268876937) (lf 16107724912) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 8265006138411358617658) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099005867796758692) (lf 909835982755938374) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941))) (node (node (lf 4362346521) (lf 7084252369413516525592) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 1135030265090900064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 9002749773083725561864) (lf 16040911023) (lf 16040911023)) (lf 3391835)))) (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 927825091356885016) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 860277697908342792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 7305739390291907379208) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174032212100) (lf 1008895936929988632) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 123155772080156) (lf 16040452263) (lf 16040452263)) (node (lf 1761433) (lf 105014366797860) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 9002902902068126203924) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1116994970222805036) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 1044957721042681906) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 990882085223497764) (lf 17249050817) (lf 17249050817))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1098989367538212938) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 891813885987225656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 9150449835259330035736) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1044940126038065160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 8117513223126915891208) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 1008895937198424092) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 360488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 105014367191076) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 8560036937906308562980) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838675991) (lf 963872585778118714) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 136353133035564) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 122608700391484) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 7084252365015470014480) (lf 270359) (lf 270359)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 127550597431391) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 1044942872669356092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 8265123213309972791320) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 801722103908155412) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 6567788569145960087572) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 113260637044776) (lf 5301723147) (lf 5301723147)) (node (lf 4094107669) (lf 12885426216) (lf 4094107669) (lf 4094107669)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 974943) (lf 9002812838871671652388) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598996) (lf 1135014321366990912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 7600923349557583544374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 945863680263340100) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 7305739408983605051434) (lf 3408153) (lf 3408153))) (node (node (lf 1564827) (lf 13691387920) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 981897982155374670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 891820485607211076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898341) (lf 1008892084880769052) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613973) (lf 1004418175557320724) (lf 1613973) (lf 1613973)) (node (lf 16712114409) (lf 7453313349478921994260) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731956873) (lf 1335340) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 136353133035560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218701) (lf 1004423674591936554) (lf 139103322218701) (lf 139103322218701)) (node (lf 1827007) (lf 1098968476816998436) (lf 1827007) (lf 1827007))) (node (node (lf 12416458905) (lf 113263389204558) (lf 12416458905) (lf 12416458905)) (node (lf 8389107771) (lf 131953878499386) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 990900776048754758) (lf 7047274535) (lf 7047274535)) (node (lf 3375401) (lf 8560199070791429079082) (lf 3375401) (lf 3375401))) (node (node (lf 6510092321) (lf 9150287705672744402968) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 9298167932724164952142) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 747672308961034248) (lf 7584211053) (lf 7584211053)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 3020234789) (lf 1134990677302935576) (lf 3020234789) (lf 3020234789)) (node (lf 14832738501) (lf 860280996443275272) (lf 14832738501) (lf 14832738501)) (node (lf 16577880243) (lf 828737105475076104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 107212853018652) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 927853683893977116) (lf 16174817455) (lf 16174817455)) (node (lf 1843353) (lf 1004410480049553444) (lf 1843353) (lf 1843353)) (node (lf 16846250171) (lf 9002956945263654748180) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329093) (lf 864791194952532022) (lf 1946329093) (lf 1946329093)) (node (lf 66524816023607) (lf 1116998268757737516) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 1004410481391730744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 1098968476817391652) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569877) (lf 1080987068958376032) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 14362968150) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028456) (lf 1044950569250971730) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440955) (lf 101162318004280) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 117657945423896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7584096273) (lf 122604674187272) (lf 7584096273) (lf 7584096273)) (node (lf 16712114405) (lf 9003056017858387312648) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758603403) (lf 1116982328255512604) (lf 13758603403) (lf 13758603403)) (node (lf 8929061901273685835922) (lf 123151745122344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 1098968476817285156) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468946164) (lf 765702100633337892) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282175639) (lf 1116994973108994106) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 1008923970718318636) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 120952655151164) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 1044926379994873894) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 9664004112) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1099005867393450088) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 990902974870536252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 9150666008041444212760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1810643) (lf 1004403881905946644) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 9002758786880050085908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 123156241842216) (lf 9731956871) (lf 9731956871)) (node (lf 7852204053) (lf 1080969471201902632) (lf 7852204053) (lf 7852204053)) (node (lf 123709890977997) (lf 122606687453222) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 7453313358275015016484) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462613) (lf 13826023502) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260044443) (lf 13691699254) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 1044942872669577284) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 828755797172748330) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 981902380201885782) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 6789140484234552836104) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 9003002008747719229510) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293831) (lf 1080971122617221136) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351139265865949226) (lf 7084369465202851627036) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443285653) (lf 122605479493652) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185273) (lf 9002839851673342902292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 113260637044780) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1117015860944044072) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 93465736896554) (lf 14832738461) (lf 14832738461)) (node (lf 8658067569) (lf 882795694166409252) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 131955087138928) (lf 3959660571) (lf 3959660571)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 16040927463) (lf 122608834936902) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 990885383758381098) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 864774695634141208) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 8855446081551400173658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8657969261) (lf 9002758780282980319240) (lf 8657969261) (lf 8657969261)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 11074289796) (lf 8264961083723387158552) (lf 11074289796) (lf 11074289796)) (node (lf 7449731147) (lf 122604673794056) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056519836713138) (lf 909801896486076424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9814001136677396004875) (lf 837759151358033948) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 16107700398) (lf 8265105201110486532124) (lf 16107700398) (lf 16107700398)) (node (lf 1794139) (lf 909817291058266148) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 1098959680724369428) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312403) (lf 1008913531129298998) (lf 10537312403) (lf 10537312403)) (node (lf 4362543145) (lf 14362001452) (lf 4362543145) (lf 4362543145)) (node (lf 942183) (lf 1004423675531460664) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 7453250308979743342630) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958042) (lf 1117024662070427760) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601592) (lf 16644669560) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664621465828) (lf 1098993765584724050) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375425) (lf 882806689282687032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470445584) (lf 860277698713649172) (lf 184725470445584) (lf 184725470445584)) (node (lf 8121147507) (lf 738671706776043540) (lf 8121147507) (lf 8121147507))) (node (node (lf 13758603397) (lf 10939105320) (lf 13758603397) (lf 13758603397)) (node (lf 7852204083) (lf 11677319208) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 1004400584578973734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468896988) (lf 8117333094534983532580) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780440) (lf 1135030259721961516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 12818677820) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 891803992932794406) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614215221262) (lf 1134986279256424464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 62129722712109) (lf 6051198663690790535176) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260743) (lf 990907372917112892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 10469310492) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832787605) (lf 882810540257738772) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710259515448) (lf 765693307761541140) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 138549404860456) (lf 13892706443) (lf 13892706443)) (node (lf 7852040213) (lf 13825065000) (lf 7852040213) (lf 7852040213)) (node (lf 16980353243) (lf 1004400584847409194) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 9002839860469435924516) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 15033983072) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 138550679928886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241477) (lf 122608700719172) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 990885382684377130) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 9298167898639304491024) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1080983771027472474) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 7453223270889304653832) (lf 16175194287) (lf 16175194287)) (lf 3293523))) (node (node (node (lf 9740061023700435124228) (lf 89620398571544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 860278799299035172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 945837291111677972) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 119859854393388) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 11677319212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 105015306321970) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 891802893421166628) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 136352327729216) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 882803388063383602) (lf 3359023) (lf 3359023))) (node (node (lf 15100813457) (lf 1008889885857480728) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 9298240000213807661152) (lf 113813212455051) (lf 113813212455051)) (node (lf 140753663541480) (lf 7305676339897124077576) (lf 140753663541480) (lf 140753663541480)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 286725) (lf 286725)) (node (lf 352291) (lf 864774695634173976) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 127558314950719) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332435) (lf 9002812823478508863496) (lf 8255332435) (lf 8255332435))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452175) (lf 113260167282716) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 1004400584444756004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 8560172037099036901396) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 136350381572140) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 864793387331960876) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1004413779524010034) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 8117513238520078680100) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 9150512907644345892928) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 111063493083210) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1098976173398392882) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7600923333064909127704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 999912930287337614) (lf 945830694914506760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389599349) (lf 882780301003620360) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 100059182366760) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 7231871364596804927524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 16912449580) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1099000916973879352) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9002812839971183280166) (lf 3293443) (lf 3293443))) (node (node (lf 14832345237) (lf 83572547584016) (lf 14832345237) (lf 14832345237)) (node (lf 17248559289) (lf 131955220676686) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 122610311331932) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 9003002001051137835064) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 57728185999399) (lf 1135019266484961304) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469747699730) (lf 1004393986301149204) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 8560027921910960783380) (lf 16712130803) (lf 16712130803))) (node (node (lf 112160656146564) (lf 1335336) (lf 112160656146564) (lf 112160656146564)) (node (lf 7852154917) (lf 1080963973643681832) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 7231925407792333471780) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 1080971125838446656) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 123156980039726) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 891820484734795844) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 801734196187250730) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 105562780467216) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 138554572243056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314407980) (lf 7453151213295266594824) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293515) (lf 127550597431356) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 864776894657429532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2007261) (lf 909808494965243924) (lf 2007261) (lf 2007261)) (node (lf 16712130793) (lf 828743699323617300) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187857) (lf 107214866432044) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 16643981352) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 1004411579963850794) (lf 15101305037) (lf 15101305037)) (node (lf 2023647) (lf 990882084149493796) (lf 2023647) (lf 2023647))) (node (node (lf 12416393365) (lf 16644595832) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 882798992701292586) (lf 3326245) (lf 3326245))) (node (node (lf 6509830169) (lf 85772107743256) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 1135039061183922288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 6272640657369000624136) (lf 16040714415) (lf 16040714415)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3506535) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 981868287690637336) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 738665112055087112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 7453313342881852227592) (lf 16443662547) (lf 16443662547))) (node (node (lf 83572078723204) (lf 1080971123154092056) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403384971407) (lf 131951865233436) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 122606552842276) (lf 16711950551) (lf 16711950551)) (node (lf 16846315739) (lf 8117477200926966628372) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 1135009369000722476) (lf 8120639543) (lf 8120639543)) (node (lf 8657838173) (lf 122607492759602) (lf 8657838173) (lf 8657838173)) (node (lf 17249018097) (lf 9003001990056021557284) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 9298239982621621616704) (lf 516143) (lf 516143)) (node (lf 13282160193960349040680) (lf 1099000918181838922) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 909828284765143096) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 9298023787849274884120) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096335) (lf 1044909887320743944) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 8560280116893024223240) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 1008913529384468508) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 13690568744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 90167202013220) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 747687705345048612) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 981886984287633466) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 138552156323884) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 122608834625596) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 828753598149492774) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 85771570872336) (lf 270351) (lf 270351)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 127558314983528) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 107759387836476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 9298140881439586730008) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309248211) (lf 1004400583371014164) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 6789149498030877360148) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 117660831105064) (lf 5301723143) (lf 5301723143)) (node (lf 7852236857) (lf 112163071459368) (lf 7852236857) (lf 7852236857)) (node (lf 12839492374438441861148) (lf 1004423674323501094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 828752495416639524) (lf 909407) (lf 909407))) (node (node (lf 10330428896601853558792) (lf 1671331) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 8265006136212335362102) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 7453313361573549899818) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 113259361976336) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1008919579919646798) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 6125057697579801018376) (lf 7584211023) (lf 7584211023)) (node (lf 3260753) (lf 909834884116725828) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 1116978477548273692) (lf 59926403964965) (lf 59926403964965)) (node (lf 2007189) (lf 1004423673115541524) (lf 2007189) (lf 2007189)) (node (lf 136905641238713) (lf 8117396136133673811988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187977) (lf 1597484) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 1117005965339246632) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890863261) (lf 1044928579018416170) (lf 123709890863261) (lf 123709890863261)) (node (lf 9445859000902036996286) (lf 7305793448880598712356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416393353) (lf 123158993854560) (lf 12416393353) (lf 12416393353)) (node (lf 33539064438813) (lf 138550948364346) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927751) (lf 1004423676470984774) (lf 7449927751) (lf 7449927751)) (node (lf 3424553) (lf 909820590465564714) (lf 3424553) (lf 3424553))) (node (node (lf 10805813401) (lf 9297861658262689251352) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 9298239990318203011150) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 8117315064743311228936) (lf 7584211049) (lf 7584211049)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 24741763391493) (lf 7084369463003828371480) (lf 24741763391493) (lf 24741763391493)) (node (lf 120960038027460) (lf 1004400582565707784) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 89620667007004) (lf 2885804043) (lf 2885804043)) (node (lf 16174669969) (lf 1008918477186793500) (lf 16174669969) (lf 16174669969)) (node (lf 2039961) (lf 891817740586237988) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 990873289130475540) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 1135012667535654956) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 6789167522324991524902) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478020867438799962132) (lf 1117015865977405536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 14631403610) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 1044957723190165586) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 1098979471933276216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 123155503644696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 184725470445646) (lf 1098983321566609416) (lf 184725470445646) (lf 184725470445646)) (node (lf 16980549861) (lf 6272631656766815633428) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279621) (lf 1116999920441557020) (lf 10537279621) (lf 10537279621)) (node (lf 4094107699) (lf 131948911886376) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675210) (lf 1099000915631702052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 7231889378995314442276) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429659287) (lf 1135009371618508858) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184537) (lf 1008926169741606956) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892515) (lf 122610311200828) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 91266713354278) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 9664036880) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 134153237332076) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1044946171204288572) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 85764860084252) (lf 1400875) (lf 1400875)) (node (lf 1728709) (lf 105013293056020) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 6789167512429386874900) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 123158389325864) (lf 11745239183) (lf 11745239183)) (node (lf 4093943829) (lf 1116998268757737512) (lf 4093943829) (lf 4093943829)) (node (lf 139103322218715) (lf 1098983323579875366) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583))) (node (node (lf 10268893333) (lf 14362894422) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 113261912113206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564517) (lf 1044957722250641476) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 882798990016872490) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 136349106503696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 1008923977966157910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 738665109706276872) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 1044943972449714246) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541666164741) (lf 1116999919636250640) (lf 22541666164741) (lf 22541666164741)) (node (lf 1351139265865949220) (lf 100066027552796) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1098999269451923604) (lf 1098983322371915796) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712016057) (lf 882786895388966932) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1135030259721961512) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 1098983323848310826) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 9002893903664964468772) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 136353133650040) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 119859653066816) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 1044928579286925354) (lf 3375405) (lf 3375405))) (node (node (lf 10805780625) (lf 10200875032) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 6789167505832317108232) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 8855256894083166552088) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 1004410478170505224) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 990866690986704904) (lf 2007157) (lf 2007157))) (node (node (lf 1171595) (lf 864780749122306076) (lf 1171595) (lf 1171595)) (node (lf 16107552912) (lf 9150566931048665137180) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 1004413778584485924) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 6272640672762163413028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537345173) (lf 1080963977066709046) (lf 10537345173) (lf 10537345173)) (node (lf 4362543129) (lf 14630469676) (lf 4362543129) (lf 4362543129)) (node (lf 843843) (lf 1044957721445335096) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 8560054953404329705510) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 1135039058432458864) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 16913105020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 1099000918718709842) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 891813888537444408) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 927853683625541656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 738671709124853780) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771571773572) (lf 100066497314856) (lf 85771571773572) (lf 85771571773572)) (node (lf 4094058533) (lf 864791188308672552) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 8560054952304818077732) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 927848738507571264) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475160) (lf 1135043453861691436) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990851) (lf 7248535612) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 909818391442309158) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 95667175669776) (lf 1319067) (lf 1319067)) (node (lf 178127595151426) (lf 131956428636256) (lf 178127595151426) (lf 178127595151426)) (node (lf 68726792478765) (lf 6567707497755597504520) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162443) (lf 1098993765584617532) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 89619861700624) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 981870486713860124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443400389) (lf 882786897200971796) (lf 16443400389) (lf 16443400389)) (node (lf 13872496543863466164280) (lf 9002776801278559600660) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 138551552344104) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966112276) (lf 14362001448) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14832853149) (lf 105014769451050) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 882795691481989156) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349909) (lf 16107044899) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 9150512902146787754038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 1098986074036666436) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 1044928579018129450) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1135026966556016730) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 8117306057544056471560) (lf 16040943823) (lf 16040943823)) (lf 3424599))) (node (node (node (lf 9740061028098481635332) (lf 107212584615960) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142112669538808283150) (lf 105563585773596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248573974) (lf 1004393987374891044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 990873288056471572) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 123156241842220) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 837769590141796396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 122607492366386) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 8117477209723059650596) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1080977167783411747) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 990902975072010314) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 945853783786094642) (lf 3408175) (lf 3408175))) (node (node (lf 15101075617) (lf 1080947480969150488) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 9298276029010826690656) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 7453250292487068925960) (lf 1990771) (lf 1990771)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d4e1088b52884f142c21344258a161092215c50b08550bfe1ca82fe86070e541814305872a0c121afc39306bd0d661c9835886af0e4c1ab423b841a08ea11bc20d046d08f6106823c84d3083c13442ad84220ab2158c2110561114e1dd8452846b083411a43e9876e0fa2243c509090d0bf61ca82fc86030e5418042b584220ad2157c211055d0ace10882b284d7083c13543eb876e0faa1f3c3b707cd0f8e1db83e287cb0edc1f2440b8772102a206c3b908190ea61c883a8a1bb176c7f944bf8a0e12fa25dc507097512e628384b8897b141c25e4fed87723fb228ac5050a29434e1db90d2a1970cd4865508b841e422a86dc561043d40f6108903c8b8f08342e350d9829a1fe43a7c83d0e9d435e29986388edf20f43b747e18ffe1f823c6c83d0f19435614380a704cd434e037858507d5434606f80db005d433e00d852d0441433629a80230471432e1ca864d026a0c02863c4fd0e0a144a84ed0c7213a27dc1898ac0a13b0ca484e50c98d16139435b50c794462d2c18b8acca14f082c02190a70a4e0882862c1df06ca05d40cd47578f521d5a5b3c1ed16cd430e0fb8170a1831a341ac50bf8af6168285ec5d90bae150a85dc395026a0bf285cc7f9107720f441d50b78af61672841c06300820222586c563210529f65868a8314fa0d8c53750b5947601e44eb4b6789fa1c14289904f1fe12c365b38b1506ca2c32859c04701250d6e1c9835aa16306fc0e48170a15f071c0ea8170a15b428c0f781c9035142ae00d8023011142a636b86b8a14f018c11d50a58b0615fc37750a383de05c25b3c36f06f62d9a850c68d06b540b62d5820704e240b2820c7092081427e38683a8a13b28641888a22a13701fc84cc8170e6f1fcc39b5097860604d409e808ea12b0edc2bc83e6a12708342bd8236a1230e440fc83a8a11f032c141435d87260d72846c3930d1a0d72845c5b7015e09a25f3c6f30c4e1aa22f2c54b0b2117862f285e10a850f162a583c48e532f745f384c317c109861d885ad0e52081c04d82608f671fcc3d950898bf617e4377421d80920872843c7b50e931e6c3a450858abe17f2841c05104413fd629885330d311b8e2c28ff484631b8c36f8231052110a628280d9085142061c8871903fe0ea283fc7190a2941f638686b8904f2124425882687431bdc1c481ed06fa0e8283dc6f9073d0f0e1d68551078541e62a786a10b9141de34387070ddd41d61db850b0a120faa839c6690cea1bba054c2910152038c2055071965617045f2421f8416013410f4f2b9e56092c1228ea69e573cac1208ed09def3bdc2ab85531fa53bde77a854f1ded0436086845285d70e34175506f806e0f0c03d906d8e621eb2823c389208d41ae01b83c2a0d30bbc7fa5067814a1022832c18102fa1022831c509027600bc0bd81d6a0c31e743bec8530ef9417e3fb875390961d4a343c6890d0e150a064c5af0bd103160628015019108e61068238a0bb02942054ff5841a3fd282dc55b0cde167282cc68b09ca1ae282bc177095141562e882250505404628580e32021414e052840ca0a31a3c22784baa09f1e943fec7ff0ff941362af904b80920882824c38d0622411e0f683a2a08b1a140bc834aa0870e4c34a90418bae1bba027c04f079940fe31986b6a07b186c08682b0a05b149481685c8a07715c402e83daa073090410d807d0ec61cc64228730a06f1a3437750358e121aca819c0e7018540c68108764903f093c10d47238f5e17cc391881f0b8940be38e87aa877f0eb41df502d9036210c401502b8b521712814c03f01de030a1e3c3ad078d409e05f819f0346075a812c3c30b92408e3d79021906a207a3dfc7bf10861eaa80fc55500760f1a3a3c8230e8d407602583cca03704b432081510cc240663a887ff107d405e330878b10a620da809c68b0975024e05180be8123024c00980908ce7199c33986ee8b970ee480945c78af60bd4035823a8a33172c28c85c6a02b16a42e450138b6e02bc205500981460a1413340ff824a009407e80f1017d03f607f80fd03ad1da68048768a023179c214500f84e23af235ecebb04e23b8a35dc6bb0da61af2801c06d005d3fbe1088fee8013002400190028ed7142c214472d8e5a1daa806c285053d402e42187be8f6f1584110471d8e3a1eda804c8431021401e2d585a91d751dce42187728fb71ee43e04007800e000c2d5825e8e4b1c943ed500580120004409c56b07b11c8639088128f0f1c943c347b98e421ee2801c5a907e540063e188350fb11dd62af82208e530fcc39487748f8f082c10e47298e521f1a7ffc8430ed1088610582209ffb1984314413b827604fc0174ffb827a04e40174ff9826604c40174ff78d16060425d4ff580de08ea7f9c50707f210a27f8c38907412d4e08082b0957f2afc1908309063a2b2255fcabf16a60c2c56b4abf861e0c9455f4a179fe23fcc193830f142d3fce7f88b53061a28b27f8c32106120c7c5104fef820218441584fed82fa06042064feb8a92196c3144fe99f4e0b6476b421b8406086a7f3cf7b1fce3fa477682b91f0d3dee7bd82cf056e0b2c7664fe9857a0b4c7624fe79fce3dee7bd82c305b23b0a7bdcedd057e3dea7f3cecf1ef20b1c7cb4fe59f2617cc7ca4fe3973210d44e64fe1863e0c844484fdf80ce01ac0eb43c1875a0f027eec1ed073d) (q (ReplayFast.packedGroup 6 0x29ac59c84c514e129ae26184c914d546c60a08486a35f130c4f751ad83ce05428d5c6410cb9041e085810703ad46a60f283790df20c7c1cf51a7872605fc0eb51a582fe0d728b3c2670bbe459a8d1c5e701c610aa8c0c12f230144861b182592241468621a8bc0a33f461c7f350f5869a46747f8468583da09641b1868502f243d41a6919d8f261e7a8cdd061050146660f690f4a32f2f044eb843117511696200818b224a0d722d1c5a30a4e16928cac12f0c8a06f43c782eaa327046c090802ea32300fc05f518ba3160614156518f80b208aa8c5d03d23160aba8c6c6810d55462e30c84ba85fb0bf432782b2a31304b40de518782020ab2837c51320de1aa28c2c2ad054e3e028c1c3bb077212e27eec17f035104c60998131017a3f728c0c64505d510062008189097945fe1fc917ea2ef45dc0a8474d8e9a065a8bfc6d30dae45f625e917b83961daa8bcc7570339448e0ba8683224606728bbc74f0e8145d602380bea2e7072c25e51718e421eb28b7c4c3215145b60fa913ca25f44bc1d1503f808240fc017516b86f645628b4c74f0f420e8a8b3c5b70ed51c660ff871921f545960fe90e38e16438a8b1c5612095449613382630b6e44928b0c68904d1457e38486b8a2bb422c20b44ed89da1452885c1f50e2a442a8adc1f509de44f28accff1033a455e3aa87a4a0c702dc831513f82ea44fa8aac17b02fa00ba89fc373227d454e0eb82f9052142360bf908ca2a305ec08e81a8a29f1b5436e86b8a193432423181a8a29b1254048514b8d1a1ae230ac6150ddd45262ea8280a28f1c843b1514582ea0d940ce510d86fe44328a1c6e5052145060ba913f8d060d3289ec7150a2944ee37c91399fe21aac89bc80d0f3d13c638584f0a207060488151358e1613b487351338ece1ed2898c1d102e144be8638150a25b3fec181512b8d2e12fa894c645025e11fa893c047018144960c584bca2471aac3abc757109d44860bc86850699447e31786b2a23b04d4181511b8af6445a88cc3f9082d445e0318238a1cb1c5487251158bba17f2889c57b047144460b78090a21f04b40a8510d8df23fc2885c4eb0a2944260c084bca20f16141f4510582ee131c34084a8a2070fe425e510187f2404287fc1f509de145287ec1fd21f7139c28a50f987f221460c5869709792136428884ca1ef077c86ac7031fe113c627890d48ef73fc413b877b0f4543d63828ff0a1e7010c11050f1a0be0672877c0d921b943b62ad85a0a1d705d40ce50e9814a031a418c7a71061439e0fe8514a1cb07f4871c4e90a29438602187748e9b1d4c3a650d583ea1452863c7510f49425e81f808ca11f1754141507f8e4a1ec283dc5130d5641be40687f6a0d71e943fe90a8a0af01343ba5049a07e410601f8088a07f017c03081d68e4f1c9c3ac5039837a2022813c5db0855409601f80bf201300740444fdd816a00ba42cc5db0bf9215e02187c690ab1bdc429c4c90a2521463fe851281ff011c07f484b808e409a424c3ad204921161ca909690870eb483740a9877202a241ec03520710f1601b83c4906b1a24820426181360982419c38f211d20b6282907e90570e2483d4823875a41aa409c4ff20ad1ffe1d788128fe71c1482447e78e0e40fa1fbc20f20110e8e1c483a285030e3c140425d840e097212fc20704bd0fce1d883f687ab0ebc1ea43db875e0f6a176c38d05d908ae102822a845308141144227840a089a141c38f050509fe1c7827e85530ec41f9420984120aa23d4c3891fb90e7e1c4839e873b0e241ce439b87120e6a223c3b3088d0f5e1d783d687b30ebc1ec44438766110a222c3b3088912a627f84a88e871ea43a147a78f521e9a0dec7ff037903ee3ff80fa8eab1ffc3aa479b8ffe1f9a39fc7ff0e7d1d463ff875080231e6c00847678f361d9a39cc79b0e711c9e3f987268fe31fcc3f847d18fe61f423eec7f30fb9203e416882a8f0720b43c1477b905a1dea3b8c82d0ee115ce41e85728e7720f439d4789907a1e223efc83d0fbd203642588488fcb212c3f2479390961e4a3bcc84b0ef1201642988048e57214c395479190a61e423c5c8530f15202e41188328fdf208c3f747ed906a1fb23e6c8350f991f0e41a87c28f9721143e5475b90861d6a38dc8430e351f5642187d48da32164368480990ae1b42403c8550da1201642886d08ae720342b94803901e15ca292c8090a491d7e40385248ebb2014292475b900614923acc80b0a4906f63ae81bc8e8b1d6c0de47438ebe06f23a0c759037903ee3a280fa8e771d0c07d472b8e8203ea04ec73b0139004639580108e4f1c9c008471f8e3e004238dc71b00210d2e1c5834a869b0e2c1a644a789fe129a23ec50108f911fe280847e87e30ec41f843f587620fd21f7c3b107dd11261d984488a2713f428950c1841e4352854c1ed218d42861c990c0a027141c809509f8722427a834c6df2151419e1c990a0a08f1614834421d84160872118c705208d037e06f8230a0cb0ee4832461b8772419a086c61b0219414e1dc9052a03f0eb480f50458716411282ec3b920b940ee1d7903a809f0ed4027501d876a4072828c50720a13fde2728ff6a1bf01343e34291872e0a42216c50b0859098e107826284cf083c1334265841e09921e6c3b5079912de28384b6881f0ee4207440987721022203c3b9080d) (ReplayFast.packedGroup 6 0x436e92490db18e134ee9228d57149e368c4d58d851b5e15442d4803d07861ebc8108d3b0d4a09cc2e45249a48a355c5278da3246a365c6d7803b01ee0f0c3da8749022e065469d52358a12141c1dd810d1a1a116c63882c9058a48d46da524780ca41d2922c4571b2e11ac6da89ab1b0a36bc37086d90a0e11946d192438d66127c34f8bbca44f16a424f83ee9a3f142428592269863039c14d4409814a103a203c5090a0e142c2048407004a14e422949aba48233c4283850b0c3602946d78411081e16ac6ab85290a7215444d58c7100760f1c3d79021209632ac168826f05ba347c2e48db50ce21a6c31c49ab8a16141c30d8411014a103c6ab8daf0aa214f437486d90bfa0ee44d5816518621414285919300a647240738842a483141c285923f815e16dc2074a538c220aca4d5c9ab149f11a463884671b6a292e16e821d1955283e00e80be819f0334067871a93571414283850b1b46293c4f48a0f149626ac5294a0f9b46283c1c18d3a941f141450784c31421283e2838a0ea47b1424283922aa4771424283850b07c60f94298801d081d48e623786e10db21aca91bc2412381293e37086d90d7126ae52380bb086226aa526c6a31a7527a64f49237149a13245275237898a131c5295235a2c632aa8a4c0d122912f66284850717aa130c5ec5233807a00ec65590df18e1421e8438116a33703442ea919aa46302ec8e4522f8e060e7289bd1370d5148b60818452a4570eec08652298f5a1c843da87390f561c74818522780ca0f92356c6f70d59489634b818b06b944e637c8681227146ce2a88c08a20f01bc88351afa3662a1a4f4c9e9235e27aa81bc709206d488e1df9221a2e2163a388c71121cd487e02e8228a43b167c2d085db20e5486e2bd8db69ba70a1411c4dbf9b7e0b1c1648dbc9b7f36fc16e8dd2a43314e413452178862133290ac6df096d484e37285fca4231a2c25b520f84ce48362988238a41716dc20651478a8e48248a3821aa3b705b40ae81d6a39f16a42f985c4a2b315ac02d83d88f7b11243de87fe9b6f0bbc11d4cfd8d1a1ad2659c56d231d323632991b098af41fc1e34c4b987a09ac62582bf058a315a625cc4b05ae33f2642c8410cb931760ef915881f303e4304844890831e9c4204c3d84d6321462e8c3d0582323262ec26b18ba32246428c8d0586473c6594db18826476a691c6ff0cba21043d383a299ef1bfc1d14cc3893e112262ecc85056e3232396c72d0f6909ae1358cc307260e548c382af0c2232cc61e82db191909ae13585590aa63562135c26b23e5314600b8025018530de2d585c4985b00740614c09878e408c2e2426b98ba3144621826b047e3024168826b98ba31441358c2d1812348c16e8cf701ce310c6af8c369a4730241c983951b620b748e88d229b6333dc6db82dd1b6136de1ca839102de19dc1a04c0981ce310c0778c091abf01648fb4c2d9886090461680ef181133de1c9839523a130b6621824105ba03bc1ca8391183230dc616866f067531461c98395230d09ae1c98395230e3174135803d075a310c2b68243072a0e4467b8c0900b20f143d587b50f5a3ffc39c8721045601fc2f2830f028a195c19e8c5099ef00f4621856d04860f1c3d687212416163a135cc5d007a310c2b6824307260e541cb82dd055a0abc01285ff0a7218441358cf71abe086c1378db69abf0eb462182050ec21d6c2d58db698bb0a941c98395230e357c16e8c5ca41717ac1cb839101de0a82818c56b00b6163c03e843307b132ee81885c498871bac36d8c43197548262b592078be6163a902c07d240742642c752018e3a0f623edc41b00121f6c80251ff8ad6163a8fec7db055147ee34f8848a3f314e413551f7806e0f1c836807ca3eb1e343a051f3872e0e4414d51f1825a46ac80cd019029947be02d807ea3db14e431c51eb87260e541cb8235003e0ad429982369abf0e4c1ca8d5f23a234028f4c5310ace417420c83d8a3cf0e4c1cb85b7015e09aa8f2c5ab0eb5310e8ef8c42a3c716b415447bd8e4a1ef28f0c50301a206f24d1c9a3062a26928efc395072e424a060c01d018147762b583d4a3b712ac82951d980ca0fa265dc397072232ea8ebc55d20391d163c18744a3ab0e4c1cb8cd6a3a71bac36d83970722413465d51d18c220aba8e7c3950722059c338833c87b715ac02d83daa36f00f48db51cd8af20fa266bc0a304c5330e1c98395055e0ab42958cbf802e088265dc5fd053931f624b83389887473465d8c4318fa0afc6614c43a39a32ec1ca8391239e335c16482bd188632fc0b38338a39f473465d83950722436c62182bb197e19c419d47b780861eda8e6c393072a0abc15691870a56184400b8c430442335c16e8c7ca3970de4415438b87161a0c40251c9a392273e4e78ba50866274a4e7c435085e273a8e4c9d5174e10c45df51c7807a44ce1df91330435185630c8614a38b1a0c35551c38e2a439a8e0c059006e01fc83683c0a007075c0839002a0df062c34b84ba8e171bdc837408781a60354017408582fa05ec0438085005d13b638584eca37f05d4341834a83ff07fc41651bd8ca20c12176c645025e0bb28a0c38704b245028ddc4c9033946e6096864108f946de2ac83c6a2470dcc89151b5978a10bc5d451b3885e2a3a878c1e102ee1314838d0f10a252ce68388be094d7))) (q (q (ReplayFast.packedGroup 6 0x15bc01b8c030ad2145c28e851f0a42142427d850b08de1a742338459078e0f4c61087ab01ee1f542238449093e128c2f6924100ae05240a3847f0fc61d0c02a871b012e339a02bc5f50ada15ac22c8c2108ce0f4c28e924308de1a7407b8c050ade00dc28b83c70f561f5422484a3088e1ed439c87490ce2300c2b4850509f6045c26280570b1229422fac56d0ad61164610846707a61474921846f0d3a03dc602856f006e145c1e387ab0faa112425184470f6a1ce43a48671180615a428284fb028a045c0c780570b1217d202bc08300fe077402b80550e8211fa921c56b0ada161c6609235088225fc2b5856d198248d422082d122c6301a91ac58705a60b5491a4c058b0e490c2b38c050ad615b4922846b088149162b582db1a5d490e236847a980b142428583e2980714242858c0521a6300a91ac605180d48ce664922d80c636da8fdc7af210740842e14d6b9a0a434c65e4c218a12142c66690d31ad5304e284850b1842434c6094d179a5e142428590d319893306284850b1a2e434c6604c498486093c6094c078a12142c6034c0b8146099a5fcc0ef011125fe237847a82c7058c077908288f731d4002860518821534283850b12fe11ec63d8bf918d2490430d89791892104c630826f18de00f48fd4bf98c0a3104101847b000a15344bf869d18f648b41d8875f204217cc2e192330d3e31842328c6e88f725fc23d44098a0e142c204497f8b5216ac6349241189111ee23d845918d911ee3028c41000a1ba436c850708f631842388c6f12f231a424f85fd0be62ee24bcc5070a16104430d447b8a9a00f423d8c692482312413787238e460f1a23dc2030a9a1a741d9803d078e1eac3ad8609189e1ebc81087ad0e4217cc8e7858f04de31241268243049e3154623847b181518168b1917118ea45c44bc860518c125e62328bf88c0b45c4285850718f6181430d8c690b520ec491680050a921a7437086d92466316c35a86a112f118168b8922d000a152434e8bf90dd21b64209841518d2318463a85fd076216a42f992330a12142c102897f188e106c30252338eb21ecc1df522d8a12141c300860318da48ac62751e588362e9a8b8c46917f1436e2d4875aa1b3081c2a391e497f3437c5fc506b863e36be0a690c7073d368e6c5849f1b352fe66378c7522c631ec34f86e10db21acc6378c75000a1ba436c8505038e073c28381a90bfa17cc551cbf915452cce2188b329b2f11b464a45e5a2e21792673cce721a632e2314c69f0c5136162378440907b016441e4bf997f213145fe4d71820204926abc41b1b6933c62b68059049208a240fc54d103d31c62a583c6980f15b42b58bf598fe434c64c4beb83da1c1483583a2949705bc24d469d8a12142c2b6856b188e18168698c648beb2a442628bc08bdb1424285856d0ad6332c8698d668adf1424285856d0ad6133666390d31a9111ee03182ef050a08d2220c5090a16336c8698d78883b1424283922c87a71424285856d0ad60f4666790d31add03e624f80f88133184408082b2800b43646ab8a4b08de31c401d84671b460f043d587d5201611646cb80f7013200146c280cf893e106c224852307dd001686c8d57149611bc638803b08ce368c1e080990f5a1f2c3d587d50f6a001486d812d08b2365c07b83ad180e13ec9208cf1040e1074067851d07a60f4422480110946025c3a181e703c610e2067c41d21b2355c283924119e2081c37486d90bfa292c22c8d9721b611bc638803b08ce368c1e087b10fde1eac002812d01ee0eb4603850509f6142c220847b099a2fa40ed8191019e1d0a23dc5070a16107e5dc842f1745107686c8d570a0e36bc2a8924119e216ac10386e90db217f452584591b2e436c2378c710076119c6d183c1013211ec3d687cb0f621fbc3d587d501ee0eb460384fb0a161074220875b0c0e15bc287841f0da217b45f5456f8a0a13ec28384cb17ea1a742f686d0883b11ec28e856f07a2112425086d10a1e17d421b40999496119c6d184591b2e35c404c849f2476361204cc50b0a1235c48698cd1040a1ec43f787ab0faa402c00290db025a43646ab8a4b08de31c401d84671b4611646cb80f7075a301c27d84490a46181c302847f0fc61f8491d8d8507de0fd4067841d013220243a1850f03b61332220d0db1496119c6d184591b2e43646ab83ad093e11046c2924119e236bc2d585510eb5436e86c8d57149611bc638803b08b2365c07b86e90db2436c6c28daf0bfa0f0c3d5871d0faa111c28e9233247635c2919c3d50a0a14245d7842f1761436e86c8d57149611bc638803b08ce368c22c8d9701ee127c22287250f620f0286cc46b1495107e20f850f0da136d602e857107b1292e6da86e10db2141c5258d5708ca368c22b8d9721b210446c292431b5d4366283850b0c36361424f8a9b8a0e2e5a526c5070a16106c24f8a9a949748cc6da8a4b149a195c00281451a771414686c509093529366388db51a1a18042aa83c70f62202c3148a4d1a7534366da85090a0e365c1dd810d1a1a116c1648c708e831f7c3a04d3b88d2368a655c12d03ce1bdc86c8512949f0cbc80d49ab8cae126a002c9ab1b0a36bc2d492451aae293c6d192351b2e127c0018cab1b6a1804224800f000a0fd43df83c29957436c69d8caa800716a43ec87250f861ec41fa80030785) (ReplayFast.packedGroup 6 0x3e9a936c44b0935291e297852d148d49ae23c849a8ea31d440a8526982820c0a933c01f011537ee01a803d1bf5487e2b8921ea02f405c17647e58fca1e7a703c42f1569159633b85649b7f05dc8bc918c835b19dc2d14153842636fc6e682c51c0d053e0a981ad029d49960d9819aa4c7126c22a8486a4c31c04878525f865e28aa563c9ff15aa0c4c563525d866e024292dc719093549664fb811314b9495e2e08b9ea4ab062c1af525380de08e2919c06b246533c62b68cf10ed31da42c752518c4e2f12927cdbf1bc949361cf924b90821982924c6272355491e036848507d149163a7878d10760bac0a682c90cb9490e37986270cb948d600a801d011d15963388564941f004c507523385ea08ea916c31b065e2a9a914c14d0366065a910caa715720c6c4f8520981fa0492854c4f309ee0312827d0a9209e1ea284cd09900f9041e0838452a40f019484a506da0da208a587c41320b920a641d8828960f2c1c1bc8361161d2c1e583836d162d478605180c2a39f0bc408282b0a37f0d748d28187018d46ee01f80c2a36348841e3519595b20e1c52d5171803a099a8b5c52b0a4e0bbc6db801f05694516280919490931544424483383d220ca314c54f0c5144362a39206a20707848dd45a58d2e1692054c3970151330e0848cc291170784445469d898a1a7286cc0ef232140de1c99036a0eb151c90450558a8e473a813c38f23c13fde1c79054983b194c60e481f806a207a659c24919650dce1b991be9f13077c88644e389c6440a416c1fb10591ea638287a89ba704448b84d8581b2409a6bac5071fed33460068cd09ad700f41e343679ad60d9c49b836511710d9e1b3837f113935ae491894b06e6227a6b3c54b104534be025841121d1345e2ba85770ddd340e2bd8dd299cf137c67342eb8c860baa673c44b097527465db89d108622e8a25dc1810975336e207841699ab16bc2074ccd80d2075a665c435173520ce1cd9061106533260f880d503ad33166628f8905ba398a662c2c7058a3a6a661c1cf039a32f630a82b29973142c06c81d6984307940a64c1d88b246c2445c4c50a252226444888b0a851f663f687d89837177c2a14c1389aa0fe48bf8515037e070c25e86df0ed5301e0f0870522d5301605684af0819300e051826897f31b5c36f86b297eb07cc1d44a479ff205c234ec1770d391d060f0819a8d3b07840ce460f83be45122fac315062629422f6c5050a0e2edc54584c91779162616e82c9190d15be2618a468a3f03dc6614447885e2c6a1e9c5090a0e183c22941478c2218e2067c58712fe033c8b1846b192a00341688d15058a0f4c68140cf8b0e25fc8b180cf001a161c0a38cb1049e09342238d20828f015c2a5803b078e003465882d1058a48a46908d0f028e30d21e2c03f0789128e3ad85a70811033e2c380cf08de11ec006916307a6128c64382d719fd128e16282c1191d0f4e37081cf0c220bbc15882af003e0f4a223c44722c611bc23d8c1105ae3072223c03f09450f160318bf8819f003406783c5049a09448b1810d18210f1600691631916093c60d810d807e018c29040cf80ae152c2c3846f08f600ec1e387ad0e424822006c587001a11ec3028c7f08b633342a6820300ae0ebc02a80cf19b618042368cc7088e0f1c3d5875b078a3352067c58712fe003666a810d199a015c2b78cc70b0e111c2a583c70f56033c667846719b6180428f8ccb0e3a0ebc02a85a90eb6003420d87fe8a3f015c1d78055248232e486c8cd4819f015c2b78cc70b0e111c2a583c70f561f54805810d199a147c2c480cf199516262b78587198e111c2a583c70f5e40842048cd50b4e17cc2e186a5198915be0868ccd08ca333c02b856f12f2332a2b7c5070a16106c24f8ba2821b142428383bb021a32f422c82c919b5147e284850701ee03d4666922b197913360128017017d111e01d803d0c0a31fa0a3c6e1039e018c1778db7046a14cc0a382ae87a708d40a3c28506b9015e1e984410b0e015c0a3860505b6345a1e9c05722c6051e284850b17e9015e2c383d308f6015c22d8c2080af015c0a38440878b169c2d484091995015e1d983d30b0e11ec02b8475088d015e02b8c13049e153402a85090a160f143d68721099a434c9038d74899b015c609824f0a9a01549038cd4888f142428584cc87a70b5c68b42a585de0cea02bcd1f1a5e0f4c68f80570a62149c02a904b081232646b3854d1aea09cc8e7881d0e42163c16b82a487a7347c2f98d74854b161c23d8cc9049a058c66040578b0e491c1528057088e33041e98c990c0a1edc16a844087a70a9402b84471982491c664858707a60b4c6c2847a854b491c664806303aa1b9c152851f060208ea28fd2470a3d15a601f852181de023228fc03f1992128e031814981de05bc04440558b0e159c2b6856b00aa304c92381490c0a11ec60384a300ae0b1c6c244a38b0e159c2b6856b00aa304c923814908f6111c66092351b09111e9239232829315b42b580551826159c66483d3180e43cc3db852b08820b541648cc10292015a1e9c2c505a2015c9168cc08293332404bc2ef0562007c6db40558ad615b42c380550882025c3028c07028f0b6468b40978ad615b402a84412486159c16e82c9180e015c04b80130f8d025e83a8db71991015e284850b1ad501562b5856d180a)) (q (ReplayFast.packedGroup 6 0x4c865e18b7906fe2a32982c55926092e2637d8b888e630c6c39852698ca649a2929c58524a5400e1db9002a43b142c90e5153872e454a5c2c5e70bb60a72522c58b144b2efc5dc84c5151d27e64fc8a25148a2e12512c32b065e289298fc6fd0a254c762e19023a0460efa98dc5c30f962072522c329148943a620990e88edf1dbc3d053199e6e3bac1218fc69e8310bc4b04e8782a2431c1cd4e5380c64c0a3f6c7ed0f5d37be71f8e5304863a1a528c32b14a12bb66f78aed049e09047a0457f8afe08da986d30d25b54c5e5a7831714512d465a8831714554c567948e0904823b3a989ced904de3d4a223cb23088e2c82988ce03048e379a719d3111c66091c6f9531184a209147a1530fa6223b6c9878de2a6234c44987823f1be54c4670a82411e5d381e7038ab6a61f092c1228eae9c0f381c5584f2d9e5a3d0c78882411c653cb67968de3048637ca796c24f1e592c4e7048f2904923e4a53dca7b16254c3641892d2a6172b34556837b14b94a7694e8a38a613122c1f152d7a5ae2e6a8f1c09b23c537be6f78ddf048638ba983c1fb213d430e12582411e613aae1228eb095db3c2c1248eaa959f3fe486149f993f22bb41968ace9e5b3abc1248f109d5b016402d8ea896030cac18c8b009be31ad423886b89bd73ab46f58de11b9e091c6ea4deb9bd6093411f8df09bd737ac7094ead9e5a0944122824b1d593cb67968ea304923b62796c24f04823cb2982c5510a963c427e8c54d0aa615647e853038afe08e26f5c2431bd54c06797826f1e2d4bfe70182431bcd4bf697e8e211bae090c6f652fda5fa3ba41248ea4a5fb09041278f348f7f1efc15452e786ca4b9a97dc5df20a64ae297ccae515ba10bc57152f7a5ee09241278e9ea5ef3afc1208f1ea5eb0c5450d40c988420322979cef525e33d9c1368faea5df016c02c8f3ca5db154477b52eb9d5a09bc78f4b1396262a02974cdf704de37527f0cf4b04de3b4253cca7914fe2c441b78b6293d727ac7f04b658efa4522589cb6506de2c4a53cca7906f60d945844a7994d20d8c53c52e782ea3172972c31b169949fe93f849aa0330c6c80c52b58f2e1e0c8a44fe19fc24ad232fc6ff0cbe0e8a971c64124992d8600c8027018d183e546860f16d517d62fa8b61065a2872970c1e503be279a96acb7925aa2dea96fcb6725bb22c4262898ca5b71c0c1d152d98ab2471a96bc42f17254b562178b72905320a42fb52cf901e17da53dd2cf14f60d8c53652d38e0617da968c7030bee20c486a52cf86f60d945855293816602e47fd5067a1424a4c83349eb9fc207940ef89ea889b113424d44a78d0205dc26384a6a59b1b7c0c1927106bd2d862fa8b60a59746d45e042eb85d606cc1a552c989ba1aca86dc43116e53de6313865f9082197a4e5c841248508ae02e822a90a71bcc42949c5864e4a2a4e0c6270de607a419091cb108246aa4d4ce671ef20b147674761a1b61d824d2c9a913960c9c4d249a9863e0c844d449a3938a268c196831b138127164e589a906262712963c3df00e148a60ed811324514b160ef837724994b0e66a84168183004c06052c186da29e288fc6df0dae447a94ed29d146d49c637586e9020a49c253ac11314e94afe35a92bd88ce1ae295dc61105614ae606c842697131bf437f8b88a49b1bfc92640d581aa01c295bc32725113f860f681e103ce27924a4c57d07c522167f08949064e221295aca2903b62a0247cc12d11f14ace31b8bf8a56315448fb515783be0ddc9329157032d4abe050809f03ad4ab602580bea55716c41335181854e4602954c0ab03ad4a9e0cf80c6a54b004c00e80c6a54713ac8e152a1803a0f9a942c12706091d5e34084c702ee1d5a881c6270dfa4a1282fc4c920be440a94fc7e10f494a762178a32a48b012404947a98636079c37e924506ea1e843d452458256190c922529b898211da94cc21106094a5e47788ed0a8515d62ba859ea4cb077c1bb839e8bd314cc29c85e897cf044c1bb81db073e1e843d2874f0eaa49923abc19b0eae2f9a80cc12b0c86406294ac30105fe04f411c5293830e099a945c6f7022613249454c85865a46a43138c84a5131bcc0f09288889f113c1fc84b6a523011c092528f841a084417f528d8b62302a944c38525114a2e0ed85130ff21fdc3a7875324cb49940a652898992189c942d2850a2536be36f86d70d69306e2f18c1a94cf0e14533490989ce20b247cc1e51211238e1dd83b711f23234471490982260ddc6d7490190fa21fc2a146bf920e24242a1466391fe24042a1465f8cc61afc32f528781ca075a4d6c1e113594a163fc87f71076203432e86c517cd4a0e0538266a4fb20ec406862724f949ce939849aa5030c841938a06a4ff115c243527986fe29b2939c44b1919493e27c86b8a033406432e484d804a007c07246ad82820c1223ec1db0de6132442686ac825f04bc23e49b9886a10bc4dc505fa0be144a662ccc524e649e4789415382a6493a93ec6a70d8a197293dc065084d49e616482dd1d9549de0f88cb8a09f13241bf904ea4eb0724182473182560baa38fc07d0e621c7a875c36f21d511fe320847e9073203441c5273998a391a3a6c1db0e9a053284cc05b213247fa0a1c0fd02851e3e1a781d68ea31e3c0958750a4e304240eb526f81b202840528cb9248e109a7d3c6a50d42) (ReplayFast.packedGroup 6 0x1ed439c85730e560b4c03f82410022147430183f10c4a02762dd80a5014633aa008c2c70f0206ec36782830f2a140438e850307ae0b64101900b1aee15146c68773075a1b240db81b906961cec11480fb002202742d5825c84531b3c366883f100608a239dc2030d9e1b340db81b9037609bc2de809d0eb61c6c07d88028e57080c8058d77006e36341d681b7036206e40dd8079238e09bc16982c7013a1c6c395874b0299188e311875a8ae7039c0d881b90e9e15cc169814c8ae720ec280871d0a060f5c1018545006e363439c83ad0d9e1b340db81b905a601fc1208573045216f43ad86030e76004404a85bb0c4b318c6298c4d208e31122ddc1a722e908a61018545075a08a43ad85bb0d9a1b0c7fe42298a4608a21f8c2030f560eb42d5826f0eb608a63128848823314a4367850309fe06ec3618d25023235842fb83f107de2094005809b0a361df467a828107ee334c1208228987f15144118c33181e00f41e1482f8f621fbc41783d5185f329416c8d34905f13fc27e8da509961a8c69f445d8a8a30bc22e8da110461ec43f783d51b5911762a280371b1a11546ca4041809a15144178041077e1eac3d887d50fde110c1ea8d9508aa3682020c82f0a8a140c280804100a601941df87ab0f621c743ea87ef07ae110c1ea8d691ada117461f40418a8a01043d583be80831f5422180ef187e01040b28088987f20bc8058d770abe14a462c8c9d194230fc80f87b10fde0f546d88ca499f309e414f4c5985b20b7462c482f80e61b3c0d881bb0d86349467c81190bee20bc39fc73f01d134966928dac9b1b0f1c83f84429ac336946c48db11b3134962af8cae996b18341df40438086023a62fc1a718be0b6c69544438c0213fc28084428fb313fc280860107aa1f6422143d589fe13f41ea4c798c0213fc28087d5088530e6051802e888b116c16e8c5e829313fc280860102920f0a1eac69f0995052683f8442809b0f546b08445187201140a48d25009a31e41688cb50ac64002222c1491a4a013463c84451b6641341688cb499b3027c052876a888b140c27e8da907aa36346b0414987aa35840a48c3919b236cc2228d8d8f92402c6dc8d771b1a104456d824f161a32d26bbc50309fe16a41f7444599b211146d94d4380fa1ce43e94cd98a0613f466c87bb0f9a19dc21b85eb0b4533661ea8d610aba140433b90bf0b4233642bc903b1aed05266a187c90e3a423c1ea8d61008a05226cec5030a0247726a1c50309fa10e40739110888b13f42818da887ab013463c803b0a0613f41ea8545078e1eb43e584370bd611146d9855f196a06b41688d24888b13f4281804d18f200ec1ea854526a20f1a1eac04d18f211146ce803b0a0613f41e087ab0f5a1c743e584370bd60f546a18db287ab140427e83d51aee15e4240859b09262eba1eac5030a020f542b3859e888b00ec1e0907f088940066dc850309fe0f3420884571b1a36742d483ef2002111627f850101ee1112026c04d2699040e5cd8b9317321c5442c404d8a0614040268cb50ab24d4c61c81031aee016c1eb871d0f56208a67cc50309fa4012081c04d196a4d4c61c8cf919b201bc1db820d0a0613fc8db87ab20161f540238103005e025405283f11b19040e27f850101e6040c2228d9ca6a701040268cb50a0613f48db87ab0f5a1c743e5843901ce0594044908f8a061404029806507ae35da802d1b70c1a10e208cc50309fa423a026d353187241346d9804d0416140c27e80ef209636e429685f3086e1f243e5871d20161eb41e18009200a36346bb80a500ca45d4017811901114d4e28184fd209a36cc6b393518f5a1f2c6d4c4371a8717cc6dc4cf9848215649a780e7238e156401b84ff09fa0f1c3d887ef1a860e04136838319f2133c85981a71b514d3e2ac8d5f8482357a9a6c46d1ac14d2e2d483f4a69327345cc84311725135e26b81fea68f0e5432686ee949f078c03c8a4ea41702bc905534180de4d029a2c5990b2e150a9a1c019004e030a7efcfdf04794d062c283e6a67f14c429485a0a3731854157461794ba01e44f346138c2e184c377508fa36e183421b47bd9462273403c8ada8c1b1f343d7460b8c1a182c377464983ba0e1c0ce444f8d1e113a303d0530d2a16dc1ae44a181a2423a23fc70503da0e8c3d0883b0c821984096847f065a190438281ed09fa0e2421785ef17d60e8c3d0879d0e9e1f7c4028c2104ee46e430384a101ee016c3de447f865a11fa323c6490c8e150a863c329218d4cf63208660a35b0cd488e50c780f211fe8d690c7046109de096847e810710142164081842a09da000c083000202023f6c7ed09a14cee588832b164916062c086eea673345c2cd5337841a0a428a1d14306094c969928ae8a66b07a47f85333826a05c2998c3b9076a105a997c06908492106420839ca65b4cac5888379164d4cae1ba838316fd4ca608f81a891db23b4477802ea64f023402f806508554c9656f8ae7136a2704566532384e23ba2034c3e900d21daa925c065011944de92583a2a1eb0de437c91372351435631986788f2718cc3bfc4f70d7506d636f86d30bf906be2cc85970d0d06ae1b182590e0617440d58281035e06d487a41ab8efe1df43c9879d069a06ac86a519ba33646625c7c0cf00092876194831114392bde38086f7171d298657b84c714c1)))) (q (q (q (ReplayFast.packedGroup 6 0x15ce26c8c2b0ab212fc8e384ab0482092c6678d1d0af6416c6d582d91a6d13662ac803d097e1364255913289b303bc2858559007a12fc28284d91b0249046768da7078e1ebc81089cf186d140e2198b3089b3142c90384d91add0f46284850b00b2016c1e844fb883631c481787fe89b3106c8db87ab0e3a402c6da8ccf0af6018c11c91e3050a33b2267c7bf236d12fe69b82731b4d112607b80f5089112ae002824d049e090c68e8c2b171e00346d582dd02c631ba224cd0b247a364a21bc6f9064220ac3d0927d0f3d0fc6300844885d70c3c15386430d060bac41b924285d71e2c3c882ea845313240f0870a836f06040fa84d9035106c631a862d0a8503ee0f09070813b15e41f14003813a122400180fa831306241f84149886e1a9a08cc44b09710276001850309fa2e92027ca8d022628da020c04f0855000e08c809d0452000c0a4844b008105261fc809d0291000e0d8809d09fa140427f8bf1000606dc04e850109fa2f5a243c33317e906de1fc8459008106c604e84fd0a0213fc5f884dd09be2fcc54e81b1070e2cd20d8c003013a13f428084ff17e2137426f8a9d17e6130430f86c9036e06c436191790d5104662338002813b122408c8c13013911560c5869706b5110e19b9090886f213c3d38ff087ff156c2fe43f38bc60f7421543f1830a00ba1f7c3ff09c2105a0dcc5db0ae9013e0e88486809b109421386df22e5010625b84b90dbe45ea008c18b2255000e0dc84ff09fa2edc0dc850309fa2e94008804f03720fc427e8003084a0edc4ad83ee8007004402783f10082013427f84fb0dae1b7c37585db0916112c99c84b71b06365423284431aaa000c6d643f18a0213f45d781b9891206e42698118837312240dc43ef884a1dac24083dd039612fc12ec68f0d26150a03ac5db0ed5013e03a8489009e052203ac4fd0a0201d40278bd680eb01d40dcc0410d9a06c4361850103fe2dd424984951766097451a404f87de06e402743ef809e122427e83f90a062e92027c04f023109761969136845313f427f8bb683770364215407580ea140427e81bb09a62eba0ddc11900eb06ec03a841320a506ee26d8489029313f45cc4075809e0ffc201850309fa12245e7404f89fe13f42448bb68083097403a8229009a01040dd83ef1a9605243e487d50ae6120402743ef8be61d2a1a5c28524a50976232807584ba01042f9804d0a0613f403a84571b22110c3eb87cb086d01d602085f3009a140c27e807484bb013402081bb069508a60268041037617cc28184fd0452351c3678d9c845301042f9804d0a0613f422b82290f9210da0ddc54904b9013e27f8501082612ac5ea4041809a01042a48d5b077e1eac38e87d51b3a110c6b98d990902046422a81ba8083013402087c50e4a16ea020c04f082a10446c4804119ea140c27f83ef0b4e0fc2114c71d0faa36742218d6882071f343dd404f8206004402683cd009e014463982dd195d040e6ad804d0a9200440818d8d007a412c65741038a92040c2608229077d040e6cc84551b49010628184ff013616b41f940118022013402081030a8a158c3128465099e30ba3cac51b0b851d2e28184fd1aee10dc39dc7cb0f81133e2f9850309fe13f434f84370f921f3c3e587d120161fbc40e88171aee133c2e1818f0a364434697824f1939040e020804d02060042395c70f0bf9040e31285f30aba149c28184fd0206105420884370f921c748058d9d1aee308c6b28d7f23b21f642408d7a820717cc08146cf8f761f3421b46258ac632bc23682dd18e516ee22184571b31040e28184fd02051116022924a808300442b1855d195236b42a2804d0a0613fc27e804b008210542088da11b061a7c6bb87c50f82402c3f787cb1036133c21c9015031e039c137809319dd0106008804b0aba36b402684ff09fa11140c780411b421a7c2dd84cf012a02943f48d8320164d2a020c4ff09fa010469c86a117be13645f245bb8a0613fc27e869f099e1fac3e5903308711116008804b0aba36b428184ff09fa031c04a80a51b0616a41f987c10f96117421c4011888a0044026850309fa356c2dd87c9103610e421b85f31aaa157c64986250826352c2d48d2b04e641e2312c0e718be03122ddc52920161f546bb8d4b1b6215ce2218d4c88bb039c0624445809a00446a8845d1aaa356c3ec8d4d0abe1114649445d80220d2e0268d510696356a1f8c50309fe302c601901110a22e8a1ebc04701850f5605280c28697140c27e85f300eb10dc3e787ef07a900460268545002201d41df87ab18f208a212eccb5029108a63d587ad0e3a1f2c6ce81491b3235cc24081190377027420b81b987f203ea0a4c50309fa17cc21b411989fe14045d640fb8a0614045d0409d8a022e5203ac04d0a8a01d422187250f620efa03ac04d0022140c27e8075203e1eb43e584370be611546cc40758a8a140c27e83bf0f5a1f2c21b85f31b32116c639404189fe13f427284f117b500460268529008211742af8c3f0f5620bc80580111866303c6bb803d0292308c6d88c26802313043d687cb0f56402c7ff85290a8a140c27e80371b1a04646bb8439086e00446508db11939004607387ab201635dc2a280371b1a14a40088075238e09bc16e809d18ce36c4635401185ba14043d5871d0a060f5c073900b1aee151401b87b11016) (ReplayFast.packedGroup 6 0x20e4277852d092a006c11088a10d9e22ac234823d0a5a006c11083b9077643344b3911d1bd61b7446b84b70c4e08a211ec0230a6a08f46f588688d9f0c1c4b3895d2512228a0a9c839127214fc296863900360884016811f1142225445583310562259c296801b0442189c66281531192093c36748ab927213bc0118535105e08f46f588c8912b14fc2968639023e0ed41dd889508ed228629685350b41225627a8029205121a644a88a111ad08a646988950d0208a241cc53f0a5a18e424a801b044200b41dc83bb107200441598fe710d2130426d8b6712e121a61da83bb02ce11da41cc53f0a5a18e41da83bb10721304455811f08ed20e65b38997131621a4190862712b220e492149a18656413a4cec71717e921a61db83bb0c82190c43448e38dee078482f48cf8c82190c47148c1876e0eec4678c8d118126560bf8c2293230edc1dc842f257225524c2c4eb116d256634086f90d51253614b808c928f073c37740f9807a156462b80f885ff193417f493f82fe0d5a49dc02921b12416436829e91d700d42a98cbb0435237e0f2865e91b7156410d48bba0da01fa115c571045522ce36e86b49143237c46088db061e4a22436c3b7077230aa277c93b09de0a4c4a6886d1166251c216893f076e0ee447585c11f66106c7dc486d89de21b449d8293129a22841c388ea91670a5c27748ab9156264445d488f934224144ca899d111e22cc1c389c4927721b4014801b018e249e1da83b9114f13cc20b486d89de0a4c05d893a903b137c6134803903a200a277cc4510da3134277842d114e3134014801b09ea030a48ec2f70475229e4538295086622ca438c3b90776249c008895890db063c61f4869923a32344c244ef8052006c4368871017e13bc43448758b824712436c42d10da0a542178874989b00a400d8c4c8d4b3cb457686a525f9313699880c2933707cc84f4991933613144c848af8df6162c52748ab9156131c264898a915722bc26188aa988b24ec1dc83b5082e13d461fc029003602fa216c5e7076e0ee4071842c987307240e081a898670edc1dc85db085930be6178fc31eba09bc7734c2f985e403c7864c2f84da09cc7ba4c2b8bb61092613c18123051fd673d8e7f093e39f20cdc17503c21bf444587f90fea1fdc41d87910ea641140cd82bb059246aa611c1f30351303e0f791a697e70cbc1958a2e97e33a0c77582dd1f950b0e16182d910050b0e5f88e4b058638e25f8c2c105b63b32306c60d08752f7e7278f3105923c8a5ead04f14b92ece19890ba975b10bc56e4b8d8e0e435259ac4b308ed2cc695792868f1f0be43c74aff8a5247b257dcfd1260a3bd42a38ef281b70e5c06d80ad03ad2a763258653067d29563868cfc941b099c13185b506b5273e1078065076e00fc61c4519a0461462428ce4705823b2a069c0d901a6102a41fc54b0ada46c241ec0d900e9209e41385f6906f2ab44db807914111ab632986ac8bcb17946b3482f83f24cca415c6570b1920962d984ad0819191e2cc8646904302bc2db8266903b0b1c16c82dd1cc1200e40182c505ae3e1a401ce85057e39923f5c64d23591fa609591f50e611f6e2638dbe8fb3176c1ef842a88871c4c22147d78e1a493a3eac5330a5616823e8c615056906160c2845109711f361458238885307f405284290dd6178c93747c583e206a23dfc285241a0fda3a1c38d02561d0a3ddc6f902ee131c62e478b8d1a41f23a5c237046a14c48b846cf843a3bb2175c36d05d5121e38984868d9b13e435d46c984c6029c95446c38a6214e415992948d4f13ac0ff414f829e1a3e0f291688287050c0eb46258656497a2e4ca5506522e32267c41b099d166e29b852f0b3915ce29885290b35158e107933689f7193418044d98aba15e42d0405180a2158c1e6426b84d6340469484d9068e475467144d989f6310c1c9839709b22bec1128aa889f70e541c98aff09b334a48e98c9104e6356225fc56d0b1d12ae33690ec889304d41ca86ef060a0d4c66143d18b56172202bc4ab194e015c42b8c2a80af12ac65384d90c0a00cc1e88449000a12fc6a983ad0a96359c3d587b50f5a1c7439c872109f640c42b98057012a081438d44fb897e354c2558ca709b2181401983d1000a092482580570a5213ec2048d808ae7136400284bf1aa6152c2558ca700920f446e981c7039e47dc07381a9017d1366255904d194d12fe2558b0d194d12ae2b98005097e13646a984ab1ade347c615881f0eca40844bc8d8120aa369a255c5730956001426c8d5312f2360425f8da70fb6451a2b9c5730a0a142c31a8d6f0c4a30ac07791c88c6b1424285809c8c4b13646a989791b02106c2b9850b174e13646a989791b02106c282850b174a13646a986250aba15cc25f8435107a333c316c57b0b3d15ce2b986258aa6369a2b9c5eb09b2354c4bc8d81097e15cc3128c2b006a086c3b290212056369a312c4d91aa615cc4bc8d810a16347c6b7841b15b915ce25584d91aa617ac4bc8d81009612fc6d385a90b8a206c410871d20161f442b98c2b1a3e03bc6b7808d0836018c6da8cce8ae713646a989791b0212fc284850b0482092c6678d1d21a635bc20d843b23c6039c03c8ced050a424c14d83311419136625f855909b230ac2b985eb1046471c3d782412042333c6d38c370b8a33b42ddc5a707ed)) (q (ReplayFast.packedGroup 6 0x1e407446958862254a0cec7090bf90206040865d121a18fc4b7896d085e25ca040c0810d2a1974486863f0f0e067443747878cba243431f8435086625f234ac90d0102197431f8873130210c44c9419d885e21aa040c65d121a0a4c0408077033a1a544c980bb0ef32514382899f126622c426492e68d2b243432e863f0d2a1de447a842f11fd1de6486865d0c7e17044c1842f13311a56149877901761a523c0cf2f1f52090c76d4779841608347758f370482158e0778e2283bf4b4c418922e833b0204270890d01ae41a42b14081921a067414980bb121a1a543c4890d0cba18fc0ef87870f0223fc45690f70f3e1de404047898cba243431f893d128a10bc4a1419d921a0a4c0ce4787a5ba264a0efc65d03be264c458898d02ee301c48141df8cba243431f870303be1e068cc87a5085e1d54452869d12f5077e4c487871159067648680d70ac6197405d86950f12067496f8992833b1974486863f0f020674452842f1159067638180270a7a243431f840f0cba077c87b87a50eaa06744bd842f13110676878817713320674260841708d62fe23c4c945113e250493089428cbb24344a7865d01ae158c36b90fc8f0f05dc62e47818b821d7644b87bb11f51a5634a836511d2227c1b7892286cb1d7444b836511c91d761b1837b11391d5e108820d041e07240e591428d7f23a44a5837112451976486865d129d1a56108820f06ae0d640e586df0ac5197631f865d12a6219421989608cbb083410785dd0e2a0a440e190fa8c7f038c2f385628c7b137c0d445bf8e2e0ea22cdc08900f2375a29dc59b0b163ba2296c027003202fa277c6f510e9129679c8eed0482389203bc18b00ed10b600d80b722a90eee1ad8357077316d460543b7850a0a721dac1a7014a449a1afc51b23f50bb65e18a8d098e2eda16fc56d0a9a090c2c84221807603dc84383c683bb0114046415180361a4434a9344825300dc424408f83c2077c0ee89c880ef0844107869706bd00b607180d9053500a60a0865324c5006e094849312ba006c4c882de8037259401488c9003600b431f8129076e245c4338d85052e255448780d10baa089414187810efa1e343ce82ed0fe6255c247895c805b24e414c88668053039c09482df0c79008e9808ea2803704a403b8333076e0eec64686770cba2594296801b044224e41db81511b0a0a5c04780290a76099c86681e50c7e00b4011801b07720eec464895711da243c4aa92f7025a0dd410a8259073621c43d2879d204e1df425082491e121294780408f83ca18fc01680230052006c4ab88ed025a023a0a8c93903ca18fc1da87a10e9e10b40a8812d12ad10b6433807911910ed649c863f046218f4094408f86ea3a1a03bc9650d7e01dc09483b50a7e433421690ab011d0ed685581d11866023e4648887011e01e4433408f8c7e0edc1dc8e0d1c1e106c4aa407791de1afc277801b0046023c86780e70c7e00a429d83b507720a5c13390cd0d8a2324443930f00ee3cac1e189510f5a105c3e584c117d610f2277c12912721c4c27785be8e8714fc367c1c107511b169748e148d7f125c094463f8c7e19760948497110d18fe31f83070cba0e6435f465d8cba24e235fc129127219fe389867d83f60ea2331c71317e918fe09486630c7e0a6c183802900362fd405f466389de197619488c88c7f1c4c38782a08c7b124c4ae45bf87520704866853f8c9a0c0a29ac037117510de33f867d0eb90eae2c5924c869b079496d42e189d207fa16fc867086210d44aa886d12c904a6094892712a108f627b847683370dac262819a84531bf4445420989d21aea0a9c3270e9e20ec0a682db0cb904a64b58153047a24e433186f9110a08a4296801b044214fc31c8129112246a43d087a50e9e1ff416f88b7041220744cb916f131d0b7e01683b500360eec0c78be7024a4a6a104c3b50776261423b84890222261c0968c2082531be409482091082490a104c53f0a5a14ec29a83b7077619043218889191a2202094c6270df20eac1da83bb2352079464287a10f3a10dc362863d0c7e190c3a787890f2216fc97690f5098211dc0888c2105c20b7c0d98129040609bc292834d0f0e0822331c6f90a7e14b429d853510fe1afc4678c84847b08a40a9853f0a5a18e4016853b076a14d400d83bb047a049423b86cf10fe1afc44c92b703b6044c331875709a623f2367c23d0052006c2968221045202fc0a9802d024a14fc31c829917e20ed429f852d0c720eec00d8153005a049423b85c112ea139c447423d805214ec1cc84ef04ce14b400d82210a7e18e401681f3047a0ea436991a505663f9a11ec307047a14b400d82210452054c29f86390d9e189c4bb881d131e22441da83bb017613d443b847702221d0c38c89968e870e6427789110196078c27f83b907761bdc26185131dce3ef47da8cab10020854252874311811b3e014853b073213bc1338f631dda09bc7e5423d903a08a429f852d0c7214ec29a83b907761afc47e86271f7e3eec24f8fc509ea23ca114c37912720e44014853b09de099c29f802d00460e141c1836d1132239c0f9817f234a0d5c36986e105622fd417891a701d6241459841538a5a006c110853f0c72054c1bc8939070a0e0c44c811f112a2284455852d0036088429f802d06620ac416141538452054c49d422982a6) (ReplayFast.packedGroup 6 0x13bc03b86bf06ae0d9a277c31516c112a618a80770d7e1e341b382e9041e3d842e0877913250d5e04086f906da1e743be8791229243bc495914111490c56040831505d209e4254431586ae0c549a1435780ee24920d5c07705d2020413c81ab06ae24a4254c0bb05350d5e0d5808105d209e414d831586ce1afc04082590f1a03bc05d87f31062232a0d5c0770d7e1e341b38081004e00640d5889d04b202fc07787f31062224a0d5c0770d7e1e341b382e90102083c0d5892304b205d48a08f5d0f321e5c3c887550f06211c32484ef10c6251418a8356835706ac35f878d06ce02041058f890f3a1df43c8914109521d741378b6109b63b9a3aec027003202fc1b3807711010c5600c8314895301dc35f8081041e3d748a4892b1ec201dc3c68367004e00642e08933017e0c56874883c83570ba41b3878d0d7e01dc18a8081113e22a444e868104b244840bc81ab0f321e5c3c888b10f361e0c3ce84a922921d741f6883d11490c5603b878d05d20c544a0892f0df24b9a18ac0770d7e1e341b382e901021a040bb8315124609648a087990f2e1e443aa879b0f06211c32484a909de218c1f68945107a0d5e8a4893c862b05dc35f878d0df2317203bc6bf0f1a0844107807706ae21dc0bf879f062a24643dd889a862b2124108820f06b21b4c1ab817f00ee1e3418a84c121ce1aae40684c9100d0c56108820f06ae05fc1b380810f3e1e3437c817306b219ec35f820b041a317418a8893044a217218ac6f922761aac0f681e5109e22b443d87a709320e7418a88b4901b22a426188ac900f131c4c4479f85d2083c43b89150d7e0d9c105820d10ea0ba4040822511891afe3c6836705d20844107837d070e1afc49f889e8f1b0d9c1748211041e252c3c6836306f620e449b478d8f1a21e41b38081041e23743cf8225124221dc49b8259100320c40778df88f3f0d9c105820d041e21d23c6c08105d209e4618475d8df24cd47c4885a8e8311ac71246a9810209e414d436786ce0ba40408279112e0a6c05d88f08d2b008429b83e88d0718ec942437383de4ca21b6c211041a3fc41ce919903ca0c1c46a869511190d9e1b682e9031e0d9c485875d11d2239447f86f91f121a0c0ba84c90f4a1e743cf87550f2220343a086a906e51d7648582e906da063c1b3808104f223a447286f91f121a0c3d2879d0f3e1d543c8880d06e6197414d91c309824314354c2c90d511406040838f04220834112827b11c21ab43f588f710fa14048c4465d810209e414e436d92160844107835702fe225c174836d06fe23a229ec22511790db6108820f06ae05fc03b82e90eba23a2174c081042200ac106820f0032197417488bd121608941b6893f06b2225c369853d028a0e1408981251ca10db617480810cba22f41128211041a23941b682a71e490ba632e887310020204105820d041e0ba443385c110fe1e34112880690cf0ba432e80810416083410788dd126e089412c8f1910833c841398e9e85d3197443980810416083410782e911ba0894420887490bb3c641378ea49083197443982e90422083c420482784e24bda174c211041e0d6433d893f00ee0b8c04085d10416083437a85c105d22174403ceaf04da3c82174c081071e08441068d3f1e6e3e1411282e911a2224c40284c7108e463232ec08110e61744108820b041a083c32e8077127e21dc48c889b117e248447084c7070e1bd42e08f371dd6090c413465d90e6200432e892111c2219c2e0887e8cbb020443985d1071e084410686ad10d6197445e890b10fa239447b86f50d06140443789070c82201c41d858b065e4cf2437c211041a21ba3c4c20b0a5e083429b820f1e323ad4121823f1ebe1e247a4465d90020a64040820b041a083c44288dd126e09641b6865d1e31221640088730b8222061b6887f8102082c106820f1e6e3bac7b080ef04b2388c12088c290e7200414c80810416083c46c899f120621cc112891f10ee24cc12c83710cbb3ad4418823f01de197243bc211041a083c1ac83570dba49d2439c211041608341078873126624fc458838710eb3c64752826f1e6d21ce040820d041e09641b88f1890e309647b04827904e4632437c33305fd21b6105820f1bf2375c1378e2290d708441068bb290d30a9c7a3486792420dc44894865841608341078dcf04da379a42ec0810f1a0e1c112889a90930844013820f003224fc05f4841870220e649f88b89063082c106820f1e32090475a45418102082c1068913042a0894752453d81021504108820b0a5e14f41068537121624040fc84430752241c31c83310c4e23841128f271e720afc75848018a8214bc29e8537252e25a440080810422082c013820d041e006405f893f124a0dc412c8f191d6a0904463480192d20064013881d100202fa40ec5410a5e14f429b929690030844107893f0032008404689250fe70204107837104b237e23c6c211041e22f41c38371118624fc449465d8a5e14dc32e8e090f130ccc2ce478783f2427a34ac3112176246a32ec20b041a4bf231fc63f11ca0e0444e463f86d20dac44b436d8c7e0db41c188e48c7f242c1b4893681032434040865d0c7e1a54218885c8c7f18fc14b88cd085e236234ac63f11991976040865d11a90b9e1a482e705d240e2040c90d01020a5c432890d0cba18fc34a895a81d3))) (q (q (ReplayFast.packedGroup 6 0x34bc061906509be1f1423084ba8c8f14dc29785a08c7f14dc2bd857900e200ba2f0c59902a209740c645cd81424a9a2cad06f161e00422c9c6e50dae19e228bc5950a2e164a2c0c57d0b01166e19089cb2395006e00d86468363006c0d8425d803609720c4c01b0311150e00d90628a83006c8aa41af803606ba29ec01b225914ee00d93448a5b006c567450180364a4a27fc01b1835021600d8084810f006c04344fd8036464a27cc01b0bc104c600d813089df006c81f44e1803642f2254c01b20ed113e00d868687db006c7fd436f80363fe209dc01b027500be00d802e86db006c2a1436787f203a21b2c4d510590d5e4a98f4112b50d262a88842868f4bdc97f8dd0862b1f2c21d42e9839a251a173c68b259106ae37f81aa850700f446d428181c21f6213fc331105d09f63828af684f7136c2274081803609e404090d0837b4bec0dd41ab865a23e20bac3212589054e18f8be681970e149454089871a451203bc1db10a5009e2a885c280330204105820f0196006440e82591d6a085446580810032207412c80cb00ee009c27c86bb08de06aa00cc211041e01dc85088e502a6218406580210032230c0ba8089110601e443641758422083c03b90a102ea230c47280cb10d615020bac6a902a7009c05d8211041e01dc85089288197032c01380bb02a601dc108820f21420da4494415391e2009c05d80ca81d303643b540cb8d5203a4065836910bd032e07480cb06d222f2065c02700ee09fc3849059133603a4040820b041a083c0a981bd044a032c12c88408197020411282110416083448388fb09fe05e406582a71d420b5c08f8e4c81970204065838f00420064044817510f906f604080cb060e0e3c108820d06d223ec47084ff02f21ab443588f7037a21f20a9c02701d2008400c8443090e02240a9836911c1054e0408211041a08941b4887d054e01e46f440e9804e0844107807721420204010820b041a006443080e9126a1aa40a9848711ca230c44180891226085403c82251b9d03a6108820f00ee428407488830d52054e03b8211041e4284040820b041a21ac47288c31226089410a8e9f04e23aba074c0270422083c03b90a101d21bf4278893081d3084410780772142218413d89130422083c03b90a1041a1ab44968641025a078c04080cb0422083c03b90a102a61cf407488c284f70514108820f00ee4284430808100420064461808900f2089443288e482eb078c3f4834702e906f609681e300f245da0d5c2110416083c7a383151d69009e01380770a5a44d45b0417581020834107822500f2379a015d19920c20a0a013c1ab004e23fc27e889703c208441078077214223940ba802b01020e3c105820d05023a94762827d04f606f4481870105ce238432e886f117a14ec48341bd8422083c03b90a111ca082c762834901020834752827b04fa008400c82e911c206f4474829910d6217c45e859b10f906f627e8081071e0844106870523321e943ce81bd0d062012174c53d01010a0601388ff112e0784108820f00ee428447281750056083429682811e4a0d2417483571e6613cc5b0435780ee1304262835711f50ba644b808111d246643d2879d0f361df425088f501b2197441e83ed05d223ec86e88f085d31314409428181020a04108820d0d5a23dc17489030e021974435886f117a21f4483823f0482090c80d42e9853223a445e9199047e090c3d2850125c6241a140c53d11c109fe67c8080804f00ac108820f00ee428404080270032096449881ab04fe09bc05f8211041e01dc850887e84ff06ac108820f00ee42840408259113a009c00c80bf16c20a048cc8923053209fa140c211041e01dc85087a50eaa1a74497868b09c21ae4384917f126610bc495427f8422083c03b90a1126608341058ea50102230c112891310de14ec49a41ab8422083c03b90a10c7d00ae0d5802b00ee0204108820d05d20a6447f88bd10be032c1b28785050209fc36085cd044a2384356886b10de067447b887d120e161c5274365917a0a6442f83650102032c44b81e10e7d0d96108820f00ee428431f883085d300ac17488bc86af1a2c83e42e9835600ac108820f00ee4284040820d0c7e3c643c4822511c106ae0158211041e01dc850808104f2083447488ff117a0a6c14e83650e0a3c641b682250f3a23843be86ad22921a546c288f4805708441078077214206ac015892306ca14b4107821100ee42841ab88c28057084410780772142230c31f8081041a083c78c8225005506ae0d5836f0a5a020413c82e9053a0d5c46288d523321a143ce88d10efa452446690ef16c10d5e107880085d306ac1b782e90057083c1058eb5042a083c1058eb504223d1c0158019117e21ac0928315858a3962174c20f06de084443441ab8a5a08441078077214222b431f8081035609e4106820f1e320a7444982250f12226a0d5c211041e01dc8508081041614bc10685370532227c1b291990d0a337c78c8eb50f3a22a43be868b1126452411f8243114a3d2490e8f5e80ef020413c82e9053606ac260807706ce02041ab91c3062a0964492431586ce0c5403b86bf0f1a0ba41078f610b8224cc4588945227e46747c44357862a06ac03b878d06ce0ba404084ef0c9209641ab84a88c932274264893089df227c264894286af1e3418a81ab0d56) (ReplayFast.packedGroup 6 0x412c29483f6819b14a482540898072017410f84c10a12141c28586770f0a42fc3ea933f0aba166c23b405d84461bb437086d90d8212ac5c740398a0a142413e80390ce2292a01cc039043a304463f827d0a0a1424237846b08b219c424d8c41192a328c0a2803b01ee0174002855f2381017664a83ad18fe304402c8205043e1304283850b07821eac38d933f012a336a01cc27d060e080c06780050c6a1024163846f08d611641418c61198e352460f8d4f028a00e407b805d04820ebc8f7872f0e6a1c747ff871b0e8e40ec6da822b019a045c0c88193058a0222163c0cf058e0012204c27d019e0014337821f077a0014260933f0811033e13e846b0a9a09f4067824300aa14142848671093605140b784d1077e47043d687210b1e17cc61a44d18a0a142413e8671093605bc0a284d100721534067824300aa307c02c807f0e7220642c785f31ab913462c3897f04f910762618a5e87e3141428382ed0bda13142618a92858f05bc141c5050a1219dc24d427d84fa0a0c16386351af10b1e141851f04fa0b1c20e863508da3192007d34b001e0fc220ec6351a910b1e20e83bd050609f426082c709a21e1423b44d1a47a18d46824283883a147c13e84c1075e1d643ee85570f0a318462384771ad615c421f923d0506180c62742838aae080c3d5875b058e13442d485ab0506490466e47dd84fa147c63d87858a0a142433b816709351d663ac846d18e91d6636c86e109821acc283846d08ae31ec34f8bbd18da127c2c4c97918d1107628f827d043a32dc63f8cb11882153c20e82050fe61e1464f858907621d643d983bf1b2d1e1665b8cb10d3e10742a7924119061e1491d8c988f0b0ebc2b8902d191d147e13e821d043e1e1465b8c7f1962153c10287f30fb2147c64f923b19320ebc2b887590f66407c2088c948a3f32dc3ec82051962162428f47d98c02180c3ec8ca28b1315c431a8c988a3f0ec43f98cb70a9e1d643ee851f194648f42c447f38b5216ac64f924119051e1616e87848f3f03bc888478585ae35122ffc0ef03b90a0e28485071a0e48ac6be427d843a130437486e10db217fc13e81110d660a0c2fe82dd043e1044282850b1b1e115c8e48d9f0176127c2f644d18a12141c687922b1b350a0e2608477247a1e7a13ec00519a217fc121821d0f0a0a0c6a2821d000a1e1466885ff04860a0c23d80471a8209f42368d2c84fb1a7c6b5803d0f6a1ec416387670fde33fc0b3845b043635c4699826f031e3384268924104f90a0e23d846d05b2358c6dd8d6b04e61ed43b382828bff08743f4441d8bfe180420e8ca28fd332dc002821f09821ba437086d90a0a141c28586b30bfa32c48e4869f0be602ec55147d9a47a321a3ccc5610c2232fc158461b98fa0cea2cdc453004a336a2afc2231892092460844098812105a203c1ed0c82166a015c0d10baa00aa13ec49f1a61087e3f485070a12087c91585050f322f6c26086e10db2142c3598be50c36368c34f8d8f093e367a10fc5070982142c3f4827d043e186c3ec421f961a11dc10f855f1ba509f63f4827d080e1f6437486d9210a412a3f4c45922c61414283879917b62cac285861b1b461fa41398d31093e34ca3f4cc9f093e328a3ecc5050a0e1e645ed87d90f3e116c3f4849f1b1e0b1c68347e99b3e0b1c68447d9993e127c651923d08b61e7a2b7c56f18811eee2618b968f331fcc54d84c3173d1e5e077878d807e30b4046474d803a02322b7c167191509f6283827d031e1e342b787970a0a2f8424b8be30e521e640024729892e168a2b7c505100209f459587e902221414521856f070214242828bd7025a141c5ed81770e9915be282832315d509f63f481110a0a141c403880d10261ca408f881d0f7609f42b78bd9025a141c28587d903ce130c1c1906b170120762828b2b17062ce45f2837d1a812036282880d1656207459c8be50706350240ec4c10dc241f2406c7e90222130437086d90a12141c285880d103a1c042178bcb179a28fc26181e717a6266c35b87e7060e187c8f88bd0903b1414283872910271fa42609238901b047c3f4456f8ade2902403c5050a0e1e343cb8a968fe71b8436c84c10d711fa628384c10a0a071c0e787e90fe620045f28bdb098e06a454b48018a0a141c26087e90fe61ca4283850b100e130c40048078a161f623f9c6e10db2116435947e98a0e142c30d84c10dc21b643f987e91b151fce3f985050a0e142c24f8bdd17b620062178bcc8fe7130437086d91b361fa635c85050a0e142c59c87290f7617043ecc42f17a51eee59484c3165d1e7e2c48c7b18820b1c62745898b1234441628cb68f33162c5754797885e2a642628bdc8f1b1414283850b179a2f3c2628a948f13004c61647858a92153465b46cf895a2cd20efc32b0b16077a097c645025d13ee38986cf09f51e0e14c8a168ef3037407084fc86b7489415a401183161a5c912835b104240f4008475d88960fa239fc259256a450239ec06d19990b9e319870705cd1c9e36986df02a217f2360c223214a15ec5c746bf80b61c9a355cf471d8a09bc7c246a99dda0b2476244e583e61c340c08d7509ca432234ec0e1005d1a5627986ba8d0f02c405b836e8d07137c0c083728cbb494c80893408c93157402584110799051e00c8147089e457a230c41120ba186c34980a50096)) (q (ReplayFast.packedGroup 6 0x18265928b27163a2c442038b208c0b13242618a8a8c0715740dc80450b210b9617292a48bdb089418c90168b97070c898459d872a04d408b40d783ee035c08b459b90061aa471e425584aa1dbc118459183764c9a2c4cae5136a2b8c0dd8bac8b03112c26d906e8ae30204148456f850a20822afc06b00ce045a2abc1cb20ca3fb42ef842a8a47067c08b451f8156045a28ecb190a37495c5cd4005800a1cf2285c0052091142600285808a0f00148dc4505800a482206dc00501b513be0028b3089a3001460744a9800a1e3a0a1c0050285128e002867288ff00148ed447b800a1b2223ac0050fa11126002844888c7001465e4441800a4aba204c0050c150fc60028fde87a7001484b4301800a4d1a172c00519910b1e0028d16857b001484442a9800a40da141c0050c29087e00291a6840b001427741d7800a454a0eac0051095073e0028834838f00148524193800a41ca0c8c0050951052e002904281fb001407e40ff800a03fa0a3c0050ddd045e00281d6820f0014309810681f340448b340d38836016c6a1843a815f001484588210b6e02bc107804b0822414c69791e10b96034c837818b03e2400c8d140f58a360aa2044c5230a3a0aa400583d880ff0cb423f40578ec61c848ff40558a56167201cc41523ad003620a901c800b0034002821d196e351416b803918f5001610e800500ae015464782dd08d2316a02ec03500b2090403f4055843a0b6416d8c41007300142348056801b00142338056800b0014237800c800b00140a2850501121b9c01c86d900aa19e46864055800a015418680390dce07540448b8f04460c0c02a847b000a130436c81c7039e0ea40d4831f14e90156006808908f600e40c880390dce07540448b8f04460c0c68982c10f3233ea006c005028a051a002c039001a064c07a80390dce0754044805d171e088c1818005001a1534101805508f611d42318fef1a2a346c67d83ad1ad603e430487ab0946346207ac08900ba25fc168800c80bb01741f8800c80bb003401c82bc801b00348b1805c801b022402e8605001a00e458682051a2901760068089192a11ac3f4400d801a00ec0448605000a152c02e83be801b0224002854b078e1ec4405800d01ea087c5c740f58072322c04480050db2141437385070cf232dc32d87d917762f042618fea801b022400283bd029600e426081d50dce374c30280f5001a2e3c23b8117247a305c18090a681eb02243028dd3000a152c1e383bd0072130436c85050a121b9c11180f50cf211dc24d923d215e347c08b828319f5045e01c82bb0592349a07ac0390dce075418180890c0a00142a583c70f6a1d2407a8195022e0b1c67f411780721b9c0ea83030f3103d608b80f301ea03dc1e992bb1a110b1e044860500720aec1608d1285071eb439087ab1ffe015412385910cb634446bc82e50455087e01c8c8b0296304404480050a960f1c3d687210f563ffc02a82470b22347c64c830f0455017601c8c8b0f5a1c8404480050a96015423d805d048e164432d846f196d017601c8c8b0f62202c0448005171e32dc32d87d900b9052e044814b08f6087c302800500721414284849b08da0b1c68a856f1ace00dc12792370f6a0a0c66042c78112052c23d846d0c0a001402a8251058e196c16985e519290b1e044814b08f611b4302846f000a358c65b8d67006e48dc3da844105071ce48f7421f811200e436c86e708de19e20a5c1c703aa01cc01c811102e202242608505039e1b9c283814b171a06a44f4414b838e0754039803902e234ea0a3c08900721b6428285090dce19e424d40898812051c236821f01121344141814b0b110a0e0a3828312f230920a5c039029625e468c4089843e0a0c0a3846d08d600e404482c70d3e349c0a58c7a858f31d40a58d20843f051c23586d90dc213043598409038e07542368039050605c422b821f0a0a141c28589e90176104428f82c70d3e368c4e8451f828e11b40e381d500720a0c0b88a3c8813071c0ea814708da00e4141817108ae11ac26086e10db231b468d8c29029610243598a3c8813051c22b846b1b3e1a7c6cd4283828e115c28f828321c2328a141c51f05061344204451f8aae157c141851e8abf051c22b846b1b3e0b646994557828e11ac3ac451f89a2051c23582dd12f2363a268c14708d61b6437084c10d66141c24f8bbc881343840a38979193d0a0e141869f0812438465842838812051c23582828813051c23682c70d3e0b7463a42c7828e087c208846b0c6a1414283850b1af2363c24f841b13a22fa405d84c91499051e26882c7059e10240a39057191d1346204814708de415c65b4409858e051c23783f185a60b2c6a2416582ca0f460778090858f051c01c82c720ae322a163c039028e11bc15ecd2705b2344a141d0e1196d051e01c84c1028e11dc91e828318aa31ec15e8c4e850748f401c82831a4e0b2467d4283a47a0b5415d8d10840b0b546b14147828e081213ec26f07a1081601c81918322064c62a82cb18b5064e16882d71a2506466458c41059a323a0a3c66d0072075436c81c721c205c41d48147142e1e6462a8d13058233ea0a3c66d0ab600e426081d50dce0c04181857b028e42da044cc3b0d3e30d202ec629196100e601c808900ba087c26086e90dc21b64282850b0bfa1acc91883f0819f) (ReplayFast.packedGroup 6 0x94e4438299209a096c44e8887052e1acc8898053217e1514111825b0b0e17ac0738629060e22343ee92b11046094c3d6876d0ee21f2c3be87a3087a12841188b40911b0a5c88d888c8c531acc44382972226014c9298d85217e156c88d904d04b64cfc2f580e70c524ac41a4889711430cbc1948b7c8c53376c6e88de525d216ac3148ddf161e377420d8b7315ba0cac5d446b3a09a096c07386b31dea3abc07782991bc6016445085790b4215144518343028a210a451ceaf1bc6016498791f69143096c82686b305323abc4438ec1052e4cfc6c28efd113e3c0c82e80a5161e103c05d85a514f23baa44fc5ad0ac51ace826825b110e1acc44eceb704e23b7a44dd31b08751ace14c904d0bd6039c2a886b30af222643ee8037104610643da909507c61ce4029807b028a0d0c9348abf112d2266077888c8d67154414c80ef267e41342f580e71b0a22343ee88231d5a4ac442187ab0f5a1ebc0a2871d0f96408421e850d1132225444d85ab04e2170c359873d1dda1a7c5878ee691373ae4935903a9133413444a8245112f3acc1388ece912b3a7c1388ea4911b4134431cdd104e2375a314c5510d3e4c722b1c09b083647f46ab425b910e0a5c99f85eb01ce22342b1825b044642fc84992532226310c2a2855b1b0a014c00e806b0dce218c17b82bd0c524bc4267c4cf04da3dac7b7841b112718348db44cf9ec23ecc2678fb890c7218c7ce82d31fa5218e07391f704960d6e7aa826d1f29096e2b1888d110e096c97885790b42151444380e71abe1dda12dc0e7110e22342b1803504060a5c99f87d51b0a4bbc4498fcd1ece3cec1d78241157a01f456e825b04b21cbc20d871b15963ffc7e780f30456029420782e306b6218a449c5590eee09048fb47779e4209b479b42759e4209d41208777157a2d9456e4563910e2234448826d0ac522460778e04911b221c13782731eae224444382972226424c2f5933f04de03bc1398dfb111a494c6c2801d0532014c2a980e70fba0f0c95888430f5a092c0a287cb087a14341a18f4d0836126c7a78c8d0896103a448c26f04e6221c077888d1eae039c78c888f80b20904958488d910e37e2444c48d07c5221e99f82971815221610783010b6a193a131c20f0b2e098c1f1864b0a491f4e12a84d90c05193e1ca836d0c9e0a0c94a400986923bc4777841b08761f243e9900b0e72002403d488388361f72440c5b5028d21fe5288a2890fb199c387820f23aa149425185b5180521ee5668ae315ba2af41ba919a87cb00141f2811685933f2c74182c91f0921e679b8e2304923f1a43bc9f506422802132c5770ca9098e13282630a624a821b1c36316fe0dc45b148738e121ad21b1c37d06c62dba267c09b0b5a133a437d2030001101e5ca8b9f16e22e742038b98907320e44e943f1a1624ccc1f8486d838a074c0b846618df61982435c6fd0de62ff2434c0b9016614b22aac5550ab24bb478a48678ab6102431c43f18af60fc22e6c0470b99150e058854290cb04142f048638d2e4952430c441018d0ff61fe876a90bf079c881485d96fe189c5be485b800a0fa2429c55f0469213e5668ae917aa2b8a425c707060121260e3823a908f0bdc0a3484584020d0417a811690833b4c20d8ed486372d3c18d8b8a907326bc4ec89a7256e275a417c531105d194628483e68c9f1944327836c906b380c1378de09067062425e48318b66051a417c5390ca919ae37d86fd177d1996332866b028d03360668c0a86370c6c514482d870e28ba40ec0370a964262409d083102920360ab8161022d202e0518a0c900f028405f45838b062472400c2231886045c1f683f08fe708ec2a083ed022d1fa699f82688fbb15443ecc60d10451f4624591068f87072c0e181a8890b1f0c2428a7e8f870df41bd8a928f6306940d0811681131c7480580890eb5165605185b7211616542074799951e0dec5bd478fa32a0dec1be8a648f0b106c3b7d1590207040c21d475f8c1a359a3accf9705ba399a18ac7ad08360c523a4c36f09a11d1e4d7838713b11cf6771841b1dc112161c38b7e87cb12141f247358a9646c2394c16902b21102392c16902b2045a0b5c0590ada48120adc15b02d6045a16ac2d51dd91bbe22080c28ddb150408b46e9820200ba373c0f101d6045a370c05f24f51b6612e85fe8d531aa44db46c984ba12da360cb8706262d7a354c6a916351ace33783428d5310c45904643892647222f6c6430bd9178614182b084ab119412a4021803e008400e85970bc118d631482bc8c1712d42ff45758bf215d212ac0ef04a917fe2d9840e84ab02440b7825487a70d541344255808a02440b5825523e60f4a12ac46b0baa1f542ff855d0b4215dc12a8091267e182c2fc85fb092a007417486350d76184a31ac69b0d3206048c84255812205ac2ff8063008a15742ea85a10aee211430585f90bf61254030805f0b0e01cc1c984d105520b1c1e986350c260d5414882548c6b42440484629896a103a2eac4970121095634d85d50c2a18a431a8255136a19ce2188adc8c6b270c2188b5684ab0c4411282548c5326fc2188b448c2b436c4e345d5a6422b8c4e98b59174a2d1c5bc82250baa0c44419461393b22eac2188bc28c171ca4048454f8d160632292c39302a2051a007c54f0b520ec424f86010ebe14943e18725001d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afa12dc00901ce040c135821d0032016c07380f102062bec12d86e70876158e242817f06c510ee76786291dbd096e073805b0392096c7f08ed90fba207441188411bd61eac035885304721c7428091e884b7096c55f426b84d6096212dc1350282126a12cc21d1bad085e09a850113f1040e1378553020600847a9824b01a5040e13782130d8a380c12680d2801303c407580e7041e028c6058cd7019a14c42b1800902063bec6ed8547042e087c2428ee0842f48cc1298ea9006205aa081c25704e6386c7d8824f01a5002666b80cd1042028c10780f101d6039c081821700b600240258253043e09643b784850e7909662428ee88013033441080e7001205141a1421781ce37846ee82590ad6106c3df843b00a648043e441039816169c66b88210146083c07880eb01ce154c1398103042e012c129821f018e10540108fb704b63f02010c0350041085e139882104ae034c1278fad11063eda081c27319ae2084051820f01ce085c0258e2104a61b9c0c18e1d005e106c02981030ffd094e1f6836f0681085e139882104ae034c10b8e1d04a638622b1cc0b0a62033466b8257095215666f580d2899f00d40b540d395ba2af45668ae301a62ba2254c23709524a520b5c24902d509d61a081f710a509ae1b191a50909098e4fd8aef065a2b420a8c251103903ce41183490f56051438e926b07b5034e8a49061074100861279098803717e4079801b209a0a6400c80210c9230f406984a30e4e06bc1b18eea81a7006c82680210c9230f407982971042029400c82990b32165c2f580e71132128c36c8727035e10641b187dd1dbd008607986b3003603cc2cc8597209a36140108cad0bf2006406980a50ed9034e826801b00423bf42fc80f30bd6039c781873b10fa3b02010c5f90036413407980210c9230f40a840218bf2006c0798297209a17ac07380eb01e20064069804b23ae02ec059802110fa1c6c31a425981ce376c6ee83150ac5034e079870f003203bc14c801b052e41342f580e7187a034c12c8727035e0d8c3b842598602064c8498ead0012051484e8ed51da60c5475140d381e203ac0778d85052e17ac0738dd91bb6377420d83150c1a2e4c6e78031017602cc010401b8bf2039c2f580f304c60a5c00d925304b2192407780d30832224c410888c81a7006441080a524a616642cb83e30db2192c06982bd04da34f212cc0f30d66006e13180f3052e16642cb870f1b0a09ac07785f90036029400c86d90602424c069826d1a7a03cc2fc801b02a3165c0528d850b32226a069ccf31c0a09d40c982cb1ea9006e07885f901d6098c13580ef01e60a5c38785eb01ce0064267804b23ae02ec05980210fa6034c4438241157a0964565852502a2006a010c5970e1e0082267c26304d603bc2f580e70ab209b426745599ed63d9c7028f6f0ab21f62010d09322262004010830084d703cc14b80a3255621f200dc5b90035098e079829701ce09bc323889f0c922084077826b0c9209bc41080ef1bf609cc2f580e704c610647ab860d8c1a0f0a44fc64701e61ace2cb883d2611098e38785f904c603c414c859707c6192c84a920724a609cc1378005057a00840d091c31bf21acc78c46478c8e192413780ef01ce0a5c410889f04d7310c60a888f04d5227e0798d850c8e02942cc85970bf2226e00c876d8db2128a323c26f01de09cc07985990e1e17ac07382970bf203c444d8647041a424c889864d0602004c2af85250042335c05d83cd0ed9226e62191d519ca0c5467446478bf209bc6c2827301e641342f580e7113619b433b887d0c8e09bc7f082d31ed1226e2fc8299052e09bc0778d8501e617ac073803d10fa0f0c3d687cb087610f444d889f0a1a1aca44fcf1b08363c7244dcdff083637f2449c8931c4d2236446826d0eee4d3c7d7488d9ece4d3c79048879e7a3cfc39dc41b08761cec8f144cf899e3eba43dc26d1c451f6620d87d88fa737cc71483151c551df6197832915051dc66eb8edf0e7a1f723b6c0e71bf23d5c7ac88831eb51c6e13888951dc6227c77046358c6a3a7a323c4611e323d6418a8f5a8c6b3aec18a8eb88ac703bc6e743b184de09cc6fc43159aae106c0814253862a0f0a079d04d0bd6191c443829704a6012c8eb84d90aba1f4c20885a1217e15dc14c856301e63b047578efd113e3c0a079c6350166039c06987710eda035401780f30762361c79f86e70482060c55e825915950ec601a820325de0ec404d871b0e5e1f2403e843b0482106c79e47718a7a2afc7978f9f113e3e82069c0351e423dac7b7824101a518d64488df31c52227c71545638c8e094c2ae82990b4215dc85f8039238613646c291d7082202cc05d87d30096221c14b904d0bd6039c31a90070ee21db406a802f030a1df443d8c431936158c64b487b8aee1b9c084830506751df66408eb91d761b9c20d818316e62ea45438ba5174629e437f90f08ee314f455f8eb31d463b4c2b18ed48edb02cc1b78501068118d613785530c6a00d43598f1b1e3a16a420d80d316e62ea4543889b13422e92359c26f048221ea31acdfd1c0237fc2d4825b88362a1c44d84c91749094e14b933f209a17ac073825b187a1acc88d90bf2126494c88985451b0a014c00e806b0532094c77a8de31dfa1b9c3ec862908363b6c78182f70c6918a68fb88a11085) (ReplayFast.packedGroup 6 0x8e400e86d889532ba457184c914b911e679482431f2511ce0c484b888773b9c70f824f1f8110b600c842d03510fae574837d15990ec61a9810905690d661ae81830bc20d621a4c39507da00bc08b8109060905ae7088fa3049e3b5a036c6f720f500ae4fe8ad306262b12011c323063a0c945164021a1fa126a00dc225005500261c981168003006c000870f0bfa176442c93090011000610e8021028a006c06980ef052e002492982990bd6039c00c8001009605ac0118f2d00da1e3c058836f0ac61b9a036cf2d1dd6388c7e38f370a9a0d22011c021028a006c07782970012494c2f580e700da085c12d82750a8e008a13ac63504e618d41378f5e82d71c242fe86df1be1000600c8021028a006c07880eb01de0a5c00492530bd6039c57d8001016202dc1b7821f19ae05ac10b825b04ea008e12483488003006c57d8021028a03bc14b800924a60a642f580e7004600041d88f2d0f1e388c7e383491e6d0ec6011800100362bec010814501de0a5c0049253053217ac073806d042e096c1d8882725f90ec63c783490c6a223c7d643498ada21ba000c01b15f600840a280d301de03cc14b800924a60a642f580e70d361c240e785fd18161b7c35c86b506760b8c239800102d73cb439e83150ada21bc2304001842e096c02c816b00021cbc3998fff20421e548c7402380362bec01080eb01de03cc14b800924a60a642f580e7223a37ac1a483b10f1e0fac55f802287d71cf418a8eeb099e388a1a4c7090bfa1b7c95f425788ce1ad20b5c34925ee37bc13780331d4e05ac779402395f61b140118fe10c524c4a069c6db0dd617f2036c021003603ac07780f3052e0024929829904ae47540518c0b19ae459c29881cf02961c5403686e701a6158c97e406d80da04dc1f543b1981614c405191671111008614c834300410c563bb8eae84d709242b687691965085e44a826f04e63c62010c021003603bc07982970012494c2f580e7042e082c586904b0092149c2a2826b0f060c541d8426ba4d20c0c29e806d014a20f41f542178042006c07780f3052e002492982990bd6039c21d821704d511863598de284d71b1476d826b004510ee00d82970012494c07982990876085e00c8a17042e0c0a21dc01b01de0a5c0049253004217ac07386c52626151c011816b006a225a1d8cf2f1f5238543148f9c862b0c541d883db04e23c5c3148f4a87b73ca43148f8a87633d4c1388f92862b37dc1388e0884d73ea42a684ce82073d24767826f1f29008600d8297181603cc66b814b0e2a47540e7853101d6028c8b380cd04ae03bc004925305320f9c036802106821562021c065008503ce36a921280430d0c181400980360a5c00485fd01e60084323928d0951008610e801b01de03cc00485fd052e4a342eb8d850bd6039c010864b04d61c6c18a81030ef509ae0738ec11122040c7bb4021803603bc07980090bfa0a5c94685d71b0a17ac0738afb004209ac02d83b1020615ac77a8d670e76210c3d587ad1e06051438e8721161e0f6c2c691c308f226aa1d8d28d15f6008418ac7271e2109ae9468afb0e3600860738ec1112200847bb40f3843a006c00485fd052e4a342dc801b01de00242fe8297251a36142f580e70762039c2f5801b01de00242fe8297251a09ac14c8d850bae0c54981801d0dd603c42af85470ad6096c081843b161e417466a91c30176062c53c8edf1ace1eb4390882b01e510ee3c281030d7909ae2f5801b052e00242fe80ef251a039c41a826b0c690c5694680e707620c5494680e70876040c2308249103a2272230c0e70206225221dd28d04b50c5694680e7106a4bac230864b087609bc18a8f6c887710ec780464b88224172230d28d25d620d4073827584ea09bc31a42759d7e223c7b24151807a15b412187348013361400d8299052e17ac37886d50db61c24387871501de00240a8846104ea191e10e8efc84eb38a47eb80f101d6039c01a854d049e05ac79e82750952335c10f878f1f6511860a88e291fae3e7c12887711c523f5c07880eb01ce00d42a6816b1e7a1184254cf6b04da3eca230cc0b19ae14c4254415181ce191c3258151161a1db40818ec108c21dee39d8f028ee32b345718ae903da1dbe1be877a8edb2c3439e415181ce054410e80e70e7a040c77a881d1e5a09d437385631dd51cf67888f770e4f09b47e34151843a2bec3938f111db6054477a472780423ea4125832195ce0c84566471b90f6378a325c6470c961ace43d8e048c9708746f1464781e203ac32380cd19ae095c0698f2d04ea087c24282151dd5191e6058531019a335c12b84a91e5a034a081c54d0041002600d80ef0e2a1c3c38486db0daa361414c82970bd6040c10e8008805300a424d4629806e05aa004c0090b7316e413782731eb116e675c82711dc1040e2f5801b052e0a646c286d50db61c24387871501de00240738103161a0ec6230825b04d610ec35e426b84de154c1d84103843a17ac00d82970532361436987090e1e1c5407786d50db60024081826b01ce2bec2dc843b0d7a029431486350ac603ce02d80f31dbd18d69918ebe8c53006407386e706ba09d412983631d4a00c40b58ee884eb072417a82748b7309bc1d8c27300423d7a135c21d04b70ec443141038012039c081826b04b62c3421d84610d7910ee39d841b0ede)) (q (ReplayFast.packedGroup 6 0x3012189c02b158e10bc18948018a4e435a3eec9df17fa10c45f74727a45a0c5c5824105820a1c9a3eccaad164a162c5914187860a061c5294109a5761844004c109020a002415747d38b2610323e4c30b14411c1e191830d159119e638386788b5f289c515842f14511636386858c8b2716bc41841b18362164a011c02310ee0c7c1938ad68f0b16d42d886648c4b0d3c8fc82b48b9317244ff878515a9172631285c88dcb14c4294859e8c3b1b9436f861d09fd1efe96b8b9880ab14cc02a431393f62b0c1898ad08f6f46bc546479589fe10aa3c7cadb173a162c5cd4785865a2be23c1cff5038d0afe3c182d7057e398a3c1cf83058a3a02292cec71c7e0b0476f44858e1e1492057d1e7015d0e6e242839a83a7074c432427d8aa609f23bdc6fb10d507860f088548c07180c12a40d7872e035a27dc33309f50ed620983b4876318641d841c78446071a3bbc24919e11dc616b82d91ce91db600a90088ed3193c58a474d81ca045a397c0150e9917d639785f48e7b288c0898a7e8e770cb452d473386560ca4524472f90fe0ca41978b8a8beb2b4c57a832d13f914f6947853c863717d418d47278212045a375c4c9173d05d632081748d7b2e745b48b9f05d62d52359c5390b6a09940a34647959a2d041128b4a8c6b1c2435c846710e518369408a13063e2c52231c649082611da1cdc39b14ce2c5a224d27105590f6e2ee857e86c3157c11c4299816202dc01742978936116c646401b87b6281a000c2970002006c14c8aab08c60ddc52b430186f22aea14bc297092a0a640008b110036000414c86350c8e161c2fd831d06021834346836108921aca1b0c3611615183618e86b909822fac27b860c8d6707b45f584c10d79191e00d800106020c7423186470c190c0600d800107360a5c00d829900020c7408f86b317d60c02359c4c10f8a05fc583464f94de0dfc59f4635892e0a5e000829916220a5c872801b00020e6c95182978532000458882970bf6161c00d800100320a64327831d08c627ac35986bd09822fac31a8a7b0c3e1b0e34688728d7b1ae435d868d0c3e197c53e46b3835e19b4439464f80360004231839a8c6b2fac50888df167516363458146852f000414c8b11052e4394000801b07364a8c14bc29900020a5c31a864f0532118c4f580010b1a006a327cb210c8f191c5f54297852e006c00080190532193c23189eb0b1b0f6c194858d04621e943fe8b2710aa29a2327c70f01e619e4315863109c217f2323c4c10e12067436f86b88c1b0ddc536458da4f22cf2231c001089302ec58c429785320a5c1a143f1825a44ba14bc2970002124c59043db942a0dfc4f142978532000458880010532143418386710b1a006c14b8beb163202ec35d8a790b4a0bb21cdc37906ee29c2180c379167901ee0da86b480370004556829900020c0499d801b01de0f6c03d904d0d6607dc14b80010bd638247ca8ecf07360904794846d07e101ee1ed81f701de0c0400d80010532182403d86bd21be4cca03dc01b01de182458683db028a0a5c0738e091f263e2c12480371e52494c7c6805b00f61ce43da8d6687b703bc180801b05320a5c00085eb0c6a38241ed8f9507362c342ae8ecf048242fc794439b9c123e2c01b855107861ebc8108c3720560e6a1edc0ef07b50e6e7a488211f1d0c0600d8019052e1c3c22485f901de0e6c82686b30602133c84991130c9a432c00f852508c50e6e07784490b2e16642fc870f0036006414b839b161a0c04267909322261934327801f0a4a1b0a267c60d04960914752430181de11242cb85990bf21c3c00d8019052e17ac0738ecf1c120904794909324a60c044428d851f1a133c7a4873b1f1d0e6e07784490036000414c82970bd6039c8268647073518366eb823f1bd90e6e7678f8b1c123e5401e860d04820e6a224c449092e0f6a323cb11065228221edc01b053200042f580e716220f6c50483290dd51126387801b052e1124323839c8c1318243938ee904963882393c24d04a2375a304cf931d9e093c70443db9bd62c341ed847988f238841228f3488f309441238dec87b73e4c7c58e090a960f6a224c70f0f6e1b121cec39d1d9e3a941238ee8873b11e4126823f1e69006e00d830705320a5c000839d00361cbc3938733092a123409a83950bf617e414c80010c121b7422486e68c130e542fd82c7095621cc304473380360a6419d472f80360c1c14c829700020e7407786f0873b088c9298d8507391c9e14c801b06851c6e6e18e51048238f21cecb2516222bf458d86ff094241841ce401b85320a5c000871b066a126433b816f0036494c378401b9b0a006a38dc6770e35006e5888afd16062c8400d8b1a8e370c1c07786eb0de3087497e46eb85320a5c000822324a6361458d839b94122c441cd8afc8db728245938b21019629a236cc5fd0bae17640d846b398861acc122823f18190e6e0f284a120c20e6a362c5930bf9140628083028d7b2c0458a831116091ace6218c1904823222334cf2b1c15192e24d865324fd191e72985fc8c6b18d458a8329142518d6195832f140d181695986048c53088c11b81c79886071a2c6c4c10b19181688f84e08b731ab49298c8c829714c429c8655029516365888beb1641158e2fe885919a9156638785f90cd21492176c2ed0c0a2a4c2628bbc899f) (ReplayFast.packedGroup 6 0xd4c3e446158f0608e22f4d29f04ed172e0c084b88b3347ac2cc414f80f2053a2ccc23710a60ec40e343599bca3c4c1248eb0855f0d6415785e90a0d0d661ae8359039617a445645979dc6478c75a458f857e391a2bbd03d0585002600482b08a9f468c37185e68a77047c851451f865627b218ec733170e0cbc18e43d383461bba1cbc1a5034213ba180c237038e1a341118c43046e08d442981c7003a007c2a741c58496094478540e381560f4a069c0d3092e038a03dc70900f5034e06981c513360c020e2c0d301c6047c07180d3215a165c07180d303de069c9998abf0b2e07142f5821d072d14565468431150d114602c856d0b1d0c0614d8709038a4452069c0e30602071406980470002201c8ba809f10190c0618080e3038a03cc88e85bf157d0c060e280e30b7e42c400085eb036a114453c835d014649144418deb033a0c02228cb1308a1076601d80371b85074e1b78070838b038c24a81c4814f029c28f41c583a6000406280e3023e000407185f9038a074c0b890b10b9621b409b853a83a7071407180190a2a038c0e281d30bf200042bb800103b115de0b890b10b9621b409b885b1149074e07181c50032145407185f9209a165c00081d303b2172c44b41d9a2ea02943d441d3838a165c2fd85f901c600048ea90b302e24ccc09b81d30d66300c2bb87d5157e09941548598838b165c04e81c5267e17e40e1859705360a44601857701c607bc0008093002e283c82687d503b217ec2c38fe705620d44934911d058e21cc992863b07d210ac354886f10fe2174995924d232d1666437848d17be4c94120932b1d9d15de2fd85f90956219c2bb82a88b2f16fc071453b90b610ac9a44515823e04c40b8448582ae11f6220917483af11f40eb89e488fb0dec41643198bfa175c2ec81b082eb0c6491040e381c611f4071817507d722ac38c829a82eb05d424980e282eb038c23e83eb02ea038c38a84e70a2a070c24485f9267e0a6c1488c0300024c948a782a882eb05d4071847d8002442c062417587d6008c071904d0cd24c3c38a84e70a2a07148ad84890b0e1434000847d111a0f0c3d687cb02ea10f66e08dd505ae38220bac0010bd642d421e807913ce28d40ba8a2287d7420407141c18e1e20aa071c0e303821c3c36280e303821c3c00c86d8872f37ac14d830104f20e5a180c3eb06022aaa17fcfa71f561a8c7d241498df205220ebc37d13dd04fe09f86148383038c33385f90e1e006414e81470b2e0a6c24282ff0a7e0a0c0e481c103a214ec2da81d6890b038c00c85f90e1e199c14e84850cda41342838fe68b2f038c38787430616038c2fc829d0032199c82685990b2e064443e899d02061b6a3d4c469082d107620e8ab48c2b03849634581a3aa22046014455800221649a4440f8b5646ca071c21d01c50c3e30a8b7881c7038c24d9269061d038e0718deb155a06d42f5863502062ba405188830bfa1c5c14d8acd04f20df41cb40e39122126c93480e3155a2b344fb8ae315ce1ea456040e391220a6c2fc8001081e038c08186a8881f224414d849b24d20a7499f85fb0bf200040518c03050e103c62880c5269217840bf901108aa181a207c49b267e160420791a320220fcc9238481082612ac0ea8476881f1aa4207886f082e13d4279889900f220e2448d33f052a302c4488103155922469878669116a16ac08180010bd620dc44891b2918310140174245a62209441228f1e872f3e4c7c5854b072d22fe08e819f000a00ba228cf931c123e2c7948037107d0f1e22884ba872f3e4c70487771e510d7e1e3835f0e690c3e1cb830e917b131c5fb447d83860704234847d03a922864508aae912300f46ea441d88622ac21adc4c90839040e1ad8891020522ee2a891fb078522e67cd8e0b049e3b422c7d09b0b1d22de317863706d90c8670a8f2f04923ea218ec733144d027618e832080d301a404e48b59d663c5c1208df691632b942e08ae886c3071c1b048ad820a0ac2455c715222916fe0fc85be9153083c02380a323aa0dbc0ea485b8af2216a452c42b0d51228e8d191c8863b0c741928b7c91432cb41978a0a8e4f10ac070911286331c9c50983191409227e2f9851691370b1c1b645e78bce038e07182908ce726d43398ae29133269c51b84311465225e148829a912b11f48ba446184b611823a5c2850e9519560a385090ca9224e33f829a912309c41398eb2911b00dc01d8dc091131094808857e86b70d6c76d48879472170451e47fb820a0ad2383c34f03191b1e05180c68cb717045e1447d814a105a07fc29524a501de07580fe80db17040f386fd099201dc1c3847d00da1fec32d86c7259d0c3e3838a01061e27ca383c3270e0d2216051888385124aaa43fd0c31db921ee2af911290ef10bc50d430b90ee0c2c1918a18853b0e4414e459f8af2167a43bc9f7061a2b02437cdd51c1209cc70a47598eb23b3a3e4c10505650e5e19183250f910a761cb829b853a0a6a435c2c51ef9219696886cb2499218e5cf8b7106fe2a1242acb7d0b162dea421cb9917d62dc2420c37906ee2a4a41ac83507d11f7694e81130f6d061e0c383488b371f742cd89dd08662fb22cdc42f086a276a14ec0010539061e0128187022d0b0e161859a907b0afc77448359fea1422418d20b202120ae00091150535209e21381bb0bbe))) (q (q (ReplayFast.packedGroup 6 0x20c409983e30a661a4a043c0ef010d046e94c834881f71b5436e8257229d021e24b80010b46006407d81f702e2046c09080870b3a04d41ca844109fa0874000849503060cc40c4806f07521b5c3e58305055e1822182c00101ce16220c4c331223a1b541d44183892a05cc088829b045a1fac04e837502ce37aa0b8c0fb026a0e5413f86e705361d5c07d81f7043a04d424a9333066a123413f839508820004373829b060a05c41529107051a468c3bd800101ce00bc0c4818314f20b0c41e846710be4b2c522858882e30c1407d827f053604d41ca86e701d607dc24a848d088200040b8873307d21a1c29891bd069e09a20b8c0d701f604d40fb827f092a087414d8305072a1b9c0758441017200bc0c48105228605c41cd8860860b03ec13f829b026a03ac0fb821d092a4ccc183848d01ae08b495280d50d0e05c41cd92fd109d05c627981350d76453c20b8459060a16541fc817081f703bc07d4375959a2b8c52e870522ad07361ba8a6906ee2c420cac6330d29055e4358ede81f703ec86f801901f6048408d808708de11a40ab8167092a07dc000829d022e065484f86250eb2062c1764195892e2afc14d846f02ce12343128fe7032a0d3c343419582e611bc23481670222125c24a80190c4a1d640c5841f05da36bc3bc40fb843a125c24a801901ae07dc0008c4b01f621a48588195213e0a4c28e885110a64c3a0cac5a310520a6a07dc61b02ba035c6258497092a12340fb800101d60a4c37383a701f616942cc82c281f705cc2d18c4b032a073408283930aee130407d86c906b217b41c087d881f7168c97e8ae314ba36bc2d880fa832b168c161846707de1b2457685ed070206543ec858e8bdb2a245398a91151e29dc335858b0bd91b26556838114b90fbe16185a3003220f497e885f0d922b6c57284a9118a0fbc21788b70c6e18bc3458add0a121e521bac375070229fa430c2ed10be119c161485195b6231c43448298f7e2b6c8d186e31bd5107e20f8b8925951dee05c87be8e67468c3df4707853a056a364cae311922f0215fc2bf10a220f2343d1070522179c4a445a5846e0c0440041cd839a072c08292ba855f1edc1c08446826708b48de85a481af04cc05880bb016e047c06b81f7203a03bc523413381de04ca0b8c3950b3a04141574137918a2b8a099c1f701ae05c409b813303a20004697849508da20a400c88690f7d05c623681708c9f193c1be837b1549182e14e811681af035c08f81f70176182c108868708ca407429580eb0d2713440d481cd0f91182e06b80bb023e11ac02882c28b4b0f8c06a44738a9a15242a38f1488774a9423940d782ce035a20fd2d522ae1eda157c0ab0e0d08ce837908b04d21a4c25b40d782de057424a846508d607dc00081ad161a0abc06b839106620a4c1d3804b10c21aec16185990b4a0bb457640d7961a0abc00081ad08ae05bc0ae849508ca186c00c846b0536035c050804b1a5e031c35d83c907364bf421d823305d90abe000845702ba1254246846508d607dc20f839106620a4c1d38019009603ac6978861055e20a495c83c907c21b2435d860b070b0e1445a8a568c171aec176882c883f1254232830708d6232a114c229083d0d66399877b06b116962d2918a855f045c161860b07620aba465c6bb109d23262c58bbe8c17045c082860a904f0364413488994d622220c3c395030d231657084c514b920be0be8fed105e1f4a461c26f1ead225644a80c4917f3cb41a3827125f922f659e8b331379178602c8226821f0064017810f017d0e4e1c985e087a7031402383d288a7114c23b48b5870a0e0c53248ad95522aec55382eb157122961c0836914b1226697a8a26912f177498148819b863a041278e3c897b1b7c25e486d943a4c5a0e2c1c51c5e09346ef475990da1d6416782cb1e1d217e73f8ee7058a3e02087c541021d0b9617287888d83220436046c5864e217a312d19f05a9182e055862486c70d8c58345b18a1a1b121e3c4df078d16361c8858c851f16c414740ad815a182a374c2110dd11fce10687f2912315e4984442d83e210b2444cb3d166e131c536474d8e9a2a8455284c3153d220619692e48a0726e428189ba90fb0cbc4f44385870a0e0455d436b86d62aa2439c123023a00ba42ec4cd25211d363a684c9098a2fea229c1a902f6060422948319062179a147c28f25051d6677382d31f890b563ac885d10e60b5471e4873859e0b3472547598eb21dc63b88edd05b638ea437c1eb135921b67f48f9090bb0b4442dc2cb05a63a1241cc105055920b673f8ee705ba3f12414c76b084e178c1f441dd80c60772406c6e311111d0e80892530e8513fe34e84ff0ed508ce36484b9046606223bcc7790855202600b92668217042c01747cb8d3a10aa1c9c39305590ff6017869d07f91ea60d188be83a7074c017474d917a2ffa01dc037007636f23a1c427084a038498143538abe0bd43a642e985e20bcc1a982e9022d1cce39987428f071e0c9608a928f070e141b58b6e86ff2dec5e3837f151d1dee16d8e468e870b6471a82411e891cce16c824f048637d236dcbc7178610bc5d546d9936a2b9421a8ae28aef15dc23b45d18ba22022362c77b0dee1c04600469d81ba1a72359cfe317351a8e5b88377150919a637d88290cc1199e8c38b530c3318648d24353822e) (ReplayFast.packedGroup 6 0x3a7401c8e8901123a6c04b844488eb4b6404bc2410496395404b8e7487a7016401b85511ace09242b687ab107e47dc29a85e51ffe17c40f1901919650816396882281133a7401c8e89049e0f4c96c826f0ade397a01cc0890aba015c102808900ae11d4748841b00723a7474c84571d2a489c3e087b91aae156223ac41108e915663278e5488eb475c04442058b3e3a32044c0891b9a011474d8e9d0be608142908e9100ae01943708223a3ca3a32102ce9b1d3a17cc02b84111735022674d820501122c3472582231d39022674d872900ae093c55b40579d3a015c72f85ab0cea3a242a880891b9a00dc2f5861c80af3a740448dcd0bd611d474d85591c960f4c1a58e8d0446015a2acc6751d1202246e684751d363a742a885eb019e39543bb8279019911d62ac80891b9a19d474480371d3a0f0c3da87670aa211d4111821a8ceb1ca400086751cbe012c8f08e9d08ea104474885a9011237342f5822311d51ca65868e4a8ceb11d474e85ab011237342f58b0d1c9609bc475447588ea3a6c0448dcd0cea39d412585588ceb11d474d80891b9a025c72a82410ab34134725447581123734127821d1c950226000858f10ae3a6c725855900ca018c7468e5508ea090c04445598ab2000433a80891d1119d62ac803f10ae392c01e858f1d3617ac39a81510ace39544a691168ab3163c74d88571c9609343cf8e7488eb215c7258e890b1e3a6c2a685eb08ea1ca48ff44758b1e3a6c42b8e4b000209348888e74812f163c6e6820d0cea0a1404b8e5f0bd63a742d5904d1c9600d411191b308ea3a242ac87338aba42fa33ac57b046e0bbc82682c288eb0a3463b8475209a200c725447585de486c8b5801f08ea19d42fd90b6812f41347258677216e025c401444584464b621d7ce9d075e043472a43af8b1e3a6c2f988571c96090c0a88e8901de02262c78e9b10ae392c2a682030f1a111474683af0ad6104474e8e910b5241d420d808910211ca640b87b3236d18961118e4a8c3b3024301c2711d0902060408a0e8b1f163c8708e4a8b1f03bc888856584260b5222dc0ef0c05112601f83d487a73954124856d1d3a443440c8767103e088e1398e84840b17cc74e40c18446310c060806700d61ec20eac4d30935050e336886681eb402c38e805b083603d41ec40c388da11a444a8143053a068c0cf8019018602d4439855f008e1ea42349151040a047c236845b03aa034c20b858f0e1e19dc42c85fd0dbe12ec66a41d5818611b4234841702860a740d18019016a21cc02387a922a211bc22d821d07a647248d187cb0e52208436f81d5234a04f4224861d0aca18921e9c0c308d2050c14e81a3033e006405a88730abe4544102811f093604fc8e44143853a068c0cf8019018602d4439855f008e1ea42349151040a11b422d821d092612240ff90ff09e245b436986d709761f2c0a1857319b5050e99692fd2649030e02380c3014a11a414e83d303a2050c8b680752691050e0a184890d65050e2378047053a0f4c0e891e10f1211a40d1811f033e08740a1873b0d66124c1a187328e77121c0ff849a8c2b1c5c14a86148e671dfc4fc82ff02062cba394c019053a070c0e8809f01c221cc23e42eb85d62c9238fc73b14c506468a7906903211bfe151829b0bba0a4217fc2ff1f2e3e4434f8f948d5f02140008887141116be143829a851f10941478426850702141a1400985060022296c5f31db1121652982d484bf021400085ae800f445c13c80070e45014e005805304be09e411c41c78dba1b540e3852c87631bfc195913683271e241cb80c482d3171c373808505de424c1d8828d0526064c1a041638b4642fc0694161834e07fa045c06501150566077924a822f00fc925410f82c21212085c063041a00fc1e280ef02c605640b486af021e042c08b40578a9a093c02b881e8d7b01dc42e4485810a1212358c21d05851abe394876c8c07111430145198aa217cc28c46938daa22ca343c6b10d5e102444d463f839605ec31f435386a6214a335c001217e0244069464f8aba18b2174c391010a011c282400985d2002204bc52b0a4e025a30dcae90c4e2b9a2f6c1e50c820cb469145b1977e2fac5bd45a581d607ec1c880fd024a2b6a2cac42d028d163e14b833e824b011c04280bb024915de107836f010309a4133808109a115565cd89cd08662e4a298cb23136e10d4590408d802e007c046452d85ee08da284cba501a22d1a03bc08500ed10b62da8266883f021400087dc838b20e4004817f0d2207141ae43ef87de3c1416d8e4287df0b6416b8e9087c7028c8b3437596f20dec546436b8c9e2e441c38a82819315f4064413382663f6a1a7c2ef00110d261788087022d003e101856b001d0bae5938b0305d62c22182c3af00b61c7a157c50907d1095e5dd858b177107de2a385f3102641d20e2cc0b101614e400441838aaa3bda0b8c20d00de00ba0b5cf511dae09bc7d2415b914a0dac52b41339e1609bc7b940ed8cda168a06bc1c502d503561468846810f02ac1a792190f91021606a829d01da021c0ad80190109035610e8087016202dc08f80d5003214b206ac087023e123424b80bb01ae312c075815d0f6211fc0c0842d01aa0cc41d3882f09a2000424a87bf0ed61b7c83e86bc81ab05740758497010e02ec0fb811f091a0cec14d822d01aa)) (q (ReplayFast.packedGroup 6 0x73e14e81ce81fb0a7407e4147853a051a125c29d0e121a2c163424381762b6a115c29d14a621340044223875219c435d421f810a0a7a0fbc22f0535076642a8acc83230a7425141698f7e00049a44117874a057c1a140af853a07bc376408b808a056203dd1a310420a3a006c5db23461c9a005c29d00323a0c0b480371cee045c71e800b1d02157403d857b011600340868e7f1b8642fc3a181910926184c339869f049600e43378e66811700dc73b804b02d201f203dc0371cee012c0b4807b00fb10441ea407b9cf6045c0058e81006e39dc22d871b0096157471e81691d06003403d826f1cb2028c049888318721f0c3b5807d221619ca03ed1c90c8607d42b9821e80f700dc73b800b1d0215740068e7f1d06116c6e181171c7a00d438d855304361d9481090150d3e11ac01c400b80f639fc08b8e3d0116370c01a858711023a0c2a980371cee05a42f9804b03b2207c1378e59015e024c73d818f0b5207dc4088817102a402c39b87f12042170c34f803908be39f43fa922707ea002c90b807c83ef045c71e808b1b86076440f858711023a0c1378e590146220c01b8e7700f602bc025816901261f0c3b585f30aa641d425f8e79268239420ecc1170b0e022c4408e831c7a17cc2a987650ec64084390851b20ea12fc1a5407b80f600dc20a8e76811700dc73b807b082a045c71e80371cee05a40ec807b1d06045c01b8e771cfe104473d85a9044600e434f816903ee39e4045816f05a9088e01b846b1ced076612181dd1ca101ee01b8e770b0e3a0c2f9846b08ca00e473f869f00f5045e1118037806e370c08680371b86215c72881171cf238f48db87ab0e3a3ffc6da8419006e370c0b4879f1cce08fc90f822b0ce609e417183092102191a0a8c5f302a1045e01b8dc302d2045a01bc037043a38f201bc1d91d02359c3d68721042601cc4408e83055209bc72c803702d20b7c728828507ee0a7c2f5835f0a2e1a6c32b862715fe00e216fcd670f5a1c843d582030aa20eb40a8856d07a60b7c2de862285530764109807311024b620ecc213006e01cc741855107861ebc81081d90bd617e42fd82a904961c6c73382fb1cb2146e1378c3685f70a746818285003a071c2ca42a9877a17ec2fc8e8325b209bc72c80a305f619dc15480390c360c3636187e885530a740a180fb0552160217dc29d0bf617e41098e6701a60b5415c874b07ee050c73082fb039d0766741803707861eac28d92d904de39643da87391ffe05a414f900d04f2394402c805d044e0c340ec451b849607660d68e6682d303bc0b4800103b206b47338b0d0b4638f4336885a83b305a40008e831d0217cc586888115c905a673b81d9053a03bc6e1800101ce413471e934f1ca218b42ad803905a6399c0b482c283b339dc0738e831d0217cc0778dc303b21d7c11c84191ca24d0473c881d043a22021a5ce511cf20d2c72c4445888a0a7a053c29d014d0ade16582b7059a38e2284c36707f24852193c32724910e3e1c785d089431a3c61043918d822264524438da3be21ea1b2c70324c909b61b2827304da39721b2ce4904e238da180c65325e5092602486c680f72e7c03d8b9a843f087c6014239849220fa112c617135d088e5868e7681a3016412491f681130e9c04490fd044608740448365074e0a4c0fd8001072206b411c8085000203bc94e80bb0c4a1edc0ed800310a60c040b986db01a20e1c4718224847300040d68223043a02241b28293010a0ccc07780bb083e1edc312838124a60a5c44042258a122d645a3838d1fee04ac3a240d1974e2d245ad838f01a2089409587450941088e04480010cba111a044cb1900020224111851a81130d9400c829303f602141c88089002a007401292350532110405085cd04721dd443c838115090226044821d06ca0a4c0fd83910b9b000407786e7047206b4796423985ea214a044c6b90d7a1ae41b28293000203bc952808904ce483c3728f2c81131ae495285cd01de0d9414981fb00021efc0d688bf046a08e4177833301120b0a35ec049018d1ae61d380010342439c3df4675870e238a32ec3a721f9194e44e827311850d9632981fb010a00044fb8ae515b6197405d84ed06ca29744588ae915c2076c1c386f50fb5197600092f88ca70e9c0008e0721fa2aba312c7b7088e4be41c092fc84af095c570461d8162067c1f686e6872b0e5432981ce8c07113c35c45f185de4aea010c0850041043e14e810e831307e40c445e5810a22a2291c42d2249022e022808a81bb019c3e6408381ba020a0d1c047017e068c14e85228b3f0a7435e41ed83da14344f5808510dd0d7e2a3835e8a87011c3d4447d83e2150a0ebc29d08f901a62bc80688037075c00d458f93e202144d940a7814e099a2acc6fb0dea2f2229ac0850671133e267931488eb10bc5a64445a60e0a6a1d7c7bb173d088e8b287be812f17cc47540898a66149c871863880af13d43e140399d3a025c74d85f301123a4401c8e8900ae0ebc6e683d31caa19743a18222812f3a7404b904d0c49025e74e80891d2216a401c8e89088a154439180971d35111601c8e89007a00dc72588571b99025e01c8e890b1e373482684751c9502260448e4b012e413474e80571d3617cc59140978112392c74e80391d120ebc6e6904d1d360f4c72a856f0c06397a044c3af1b9a) (ReplayFast.packedGroup 6 0x307422c83dd045616e20eec3a7074a0bd416f83d506a60e3442c829e81170cc417783330936307414b86b0808b1e7c07785d501de45340778091008a022c07781dd08ca11ac35d8255239203cc88e8613157e0bfa045c0ef008a420404885bf23910116586804507920142022c045079a022c2c886d70bb6086c24a90fd0121086e22d80450a42018c10d80ef0db1086e3cf839c842311b4005406180c203b2107c00b13520b4415d8ec4840f0214451821e84071e0c83782ec83eb46845e2415983da023c54040f7810a28c2063c2cf059a00e2035c06b0b8e15ec11d82f9209a12ac7f3403b807a00ea054c2a90b4102562068825096608cc0544051812a0144888800e812f0ab430c82b0812b2c34235846d05a90146077800e8013002416a400f8416119480e84570a52003c02885cb0976029420586df037601a203ecaed2466035a028d01d0a52414c105846b08da119400786bb02b2012c3e18c39084e0144000851c80a3157c0fa8168801f082c00780c51a5e4ae410d400f9a5e4074297845708ca012c21d804b02b240742a2845708ca11b4235805123ae082c108807d1c5a003c71882dd1bbd01f63638211018e025401c8e931d1601f47228e8f0c020ecc2b5881f04061d8204ac2110d8e081c04a8f71012e3f62063c1331631025607b8033042202541078fd4812b093c10180c7012a1174182420780663c1c7878f0b1dfe3af48038ef9076603dc300856b0136081c35f400f807236f46e48dc71b96003c6e2421ba2ca05a20acc46d08d601440ac4211972e2a142638b9e841711ac028820b08da0566108815905b20b6c72442119e2a00e416b8fca82b30564005420f85b20b74005420b8416119423586bb0a39082e000901d0a5e149c025878918a201a41f3869d00e906e61b5876880fb396c722826f1d2d01a6025807c808719242ae81b9008601a424584d882b30b7477540cf899a024c2b8407b85da30ba021c1b90849001e0038e69008638ec23585648087001c5868e68800f39cc02180070be639c42f5807b209a38ea03dc5511b82208c3da87671cce09cc16c821b0072393c2ad82108087001c2f98e710bd603bc870829f054638ec8db87ab0e3a402c01f81591cd6468c0218e6d1aae106c72791e3050a395a021c5eb08920294209919103fe266c28185c10b35001e73980071cae01ec1de80431ce2413471d803d019e37048d992d90b4e09041fb8e4e819f001c72b83bd008639c48268e3b007a01ec051820f007e03bc8c891b30b4e4304601874907a101ee0038e57077a39cc0218e71209a18ac71d4007800e38ec2d680071c7600f42078e72800f033c6e08e730aa216ac10585c510361dcc73985ab0aa20ef4825904d0a4e39c4003807a819f033c105ce7304e2399a067d04d1ce2152c6b387af204230dc739407b9cd2393c0a88e3b008643cc72b85610072399c35082710a31010e739862d0092082c73485f30a8e028c0678e4f047203bc8259029232214a42b0818f2182300c01c817f0e920f4c0218e67034a01ec3508e6f082e48fc1df849d0fd908e66e0888d047118b673485f30a8e38ec0a891b71c9e1ebc810851b1cae15bc73690550c5709cc73345ad84de39ca04bc5ad049e09bc04b40cb81962aea1fac58500de0fd2311c04701fa05c21c8c431072114565f98a03065a2b62015c86d0055142e34986788a0f1e4c28341a1834202dc05883ed07a9141e183899b004512be0f8915100320a620d7c1af032112b62f7862286c31d0c25684af06c10ff600c83fc80c319b43ea855b0c7211ac3cf855b0cda19ac255933f00021c24154878700c20a6a27cc6310c5613e442544e18692042210bc0e709c1034610b80d104e91386180846123ee016418ac2170629120e3f3849a8607120c28542b38a2a26ba108c66d216d07de23580d2813318dc270870909ee452c8e884f709c21c248a580990f8630e43088211229e180c15986330a0e07bc1a181f70605138627b82a3056718440f9878b22a20aca1c7c01909c1000e001838e8717000c1c5462580061b42311c00310091026204823a888f3e942f98fa281031aa4000844680c300fc2b4872f011a0244030808101bd18761be830e80130024161436d8ab60b1c1b642458af212aa10dc0350482086a066c0cd04e2091230dc08500022d44042800106520c4450f46178dbe20943b545d18d9619822e6c3810847044c005424d88461c1a123c247047e09347a142479e22091c757429d853a18722e1c29d0e4916f614e87fa8b2b0a7493b4143853a050a0c9c29d0325164e14e868686a70a741a9410b853a042a03bc29d00ed0abe14e82ae86930a741a44009853a00220e2c29d0389021e14e808681ab0a7406a4581853a20e22b9c29d105d150e14e8542872f0a741cb456d853a1ec22afc29d0ddd0d8614e83608a2f0a7441a450b853a1952283c29d0f91141614e87d2820b0a74082447d853a11f2277c29d0f0912fe14e859287cb0a741f244a3853a219a23fc29d108911ee14e865088bf0a744244441853a1992204c29d0abd0b9614e82e487eb0a743f943d5853a1b9a083c29d020d001614e800487a70a7428543ad853a141a1afc29d0a090d2e14e84ee86130a7423f42fb853a11ea16fc29d08810b1e14e8408857b0a7465c42a9853a0b1a147c29d0579)))) (q (q (q (ReplayFast.packedGroup 6 0x119c07b814b20ce0e14254885e81ef072c00b8015031a43743394097843a0a5438b834b0776176c0ad82c308ce11641ff82c710be18e4809813681131254090848d06621c5c19b8089010a031423383730f8603dc03a8168811302140628683092a012c0fc8121091a0a541988013002e005438b833702ba088c04b893f0112114c27b83970a2e30ac20681390ac50226299853907d2414c044422385f6052c05341d3823e00641b987c302f6074a0fac1f513ad085e4f2851f13c1082e2cf800a83bb1c3c18c41d795ca124c4ce86770e1e17f400081d58bb619ca0e4c185216506fe0f285e919ed038e2da80e2836f1a9c00081b38e3203120d3d081033307cc0c081850351044608881b6830f3e243f2910482bf136c88c4155810a057c0aa81d6830b030c0d3819f017612bc172813d001e14d20b7d1ab21724c7a0a7c6110b7904fe17e911c827314e413284be825f176c1fe412b8aa6146a04ac1c90129049e0779024818f031c3b840878396021a091c00f24b901c60008070823b0cac1d541198a96488a07bc1810ae50386123878081b7156c2c9409582fa18fa043c1bf010d01364d18391063501061fc8742800b00648e483f9009a001429380410dbe138c25b8a0f0eb901061fc8ff3265e072c08c400587f2061413d84ff0796105a001c041000a03dc0418b71063e01040028003150a020c5b880f700022e6c1b287a50eaa1e843a786a32451020e0079306804314b476d400580061bac54240038a1a05a402080030376130401081810dbe0f1c00c8b190b2a0a6409e84bb087e339c36b808516aa2e5409787e30f4e00145cf83a116e2003c5fa400589ca141c1188b708007130428681690042010406c80050a1e253c00140058ed61b7c884400380022e6c0f88181000a0f3c0b48595080a100c21080830532441c5ca83c7027219ec5aa8095225219145a187e10005020e06c847c80830084286816909821acc020868b0bb645f481a8403003222dc125813e808314340b486b30bb60064010850f0a2213045cf84c9150a06040208b95023a020c1e780e103e6036a070c3070a1a2dc41d187a10e9e1f7c8948b5501c20cd420340e1860e28c43de910e810705a400c86b30bb610ac04180e110e61f0a08ec16900321acc02085db00a2047409181270255048e0b480190d660104028811d0bb6048c095c7c30855048e2938019008201440c0910707c2034c0918185049a2022091c18120a200fc46084fe823b176c08e81230d3a1f2c03a812707c210144394127a3b2441c06940418302176c140844b19ce12e436e86d3080a010443983dd04ba0ffc10586ce81b706a466c83d680430ebc5cb84c10a1a144428784c5150a049c3598adb02d2176c4e6894f00a200845b880db038607bc21585071462053c8638111025604b45aa8b9509020e541f988b70479036e56d870910b22dc438485db129e161c0d78b9d05360ec480888310c76141403580da80432b6c384894f03e6266c3c5907d1632088c3bf8b690d120da4237821b0041049e0b480d901ee05bc0938b71001e266a093c08503e2049c15e8fed0aae1a2424183df095d049e0428507024e12840888c3882df253c3b584270dae1b7c2be85df116e1ada0a6c7f90fee1d3c3a9814d036606620a0c70d14aa458435a413f8c0a0672092c16903761aca082c0a3255903f627b811f0f85034604f80a10b8500de16882cb006d032e2fc836c8193444c98185fc8117193429e40898d6630ac9a440718bba176c4264021842a0874775821513360cfc0b7821d00421bc41ed819c804307cc4cd833f02ba0b7c005816f1bae00cc14a87090bd61a6c2fc80211d6a42342d583ad058611ac45d852480431c241dc92bd0619003e10e800f155a07ec1d382930112022c0ff84290192000403885a301b2050404283d100320cfc0d080208193071c3a1836108261412010c42901b2006497e80210c2e4a94244808503aa0abc0de40218852036405d80b9004213b4209813f01d200bc9668782811701c4042808901b2022c0ee833e8117003c0388aad0002168c04481fb010a00043ec83d101b2006419f82bf05de0bc417992fd09362c641ac813f0172061a038c4930112036414983330456050420c83a7001e07ec00081ad0ce201c407e8125163101c604283d100320004183800905862c6436f8581038a041405980b91b5e0d141ae8a69005e072403880c901162ad406589f081171bc41a3826107dd003e0078293011203641f1400f81de00040d6829301120364045822b117e090c00785a504da021492c400f8526022406c808b04560e9c10b92fd08c221d402c80d10466003c20a8c2f21ce41a4254423388c2039c11940d188c21b7c97e829301ce02ec8d2800f06022bec0688abd10e22b2a10bc29301120364045822b25fa16940fd80e908c221d402c82390176085c80e85291fda18f4829421795f6085a11cc46101ce34bc119c30115f647da115d2530afe10aa045c0ef0115077600c81fb008e0a74174414185260f8c044408b80320ccc00085a306620a4c044808b03fe11a40d0811b117e494c0ee87430826209a08dc6c924b2002a045c089052603ac19980010b4607ec198808b117e126c0a08a9d027e0b7c08d80b915b5022e929808a84370a541d2833106661c5c000849b116e) (ReplayFast.packedGroup 6 0x167a01ac00301760214000850d02be46bc94e80770845007e01a8165003d00d600f819f043a3ba400f8045006e3eb200fcfc7006a007c005821d027a3ba201ac46d003f087477485531c423eb441180670f561ebc08c92fd0ee61c74805902101363d7c2d5812b04fa1a6c029801f086603d200fc21d25fa18248f18fb7014a016c7d883d90ace00d415f80f105de36dc7e4801f257500d6052821d0c1200d40398185224e0ed47e080970e32124c037c4950685016e10e92fd0c1201cc00c904700de161415f80dd030a188c27e80a70926045a029c05b00a616147d840f580e626da04dc21d1f5a019c97e803500e6403201ac21d1dd2388401a85eb1f8e154c04d8fad1046019c3d7811925fa40848d98c370b4e0fdc7af409b8136087423682be813708747e380730136046413a8885014601a42fe81210e2a0a6c8088672813701cc04d80691f6d026e10e8ee91f8e154c2f58e210b5240ac475881b0c124bf409f90471ebe3ec404d80f4833f1e7c7c940f1843a002c16e8ee880e703c403982111dd201cc09ec46b05ba3f22078cb0d00e704f47d68073010a039c7e3821d1dd2223c79a80670c1203c4007833881e303ac078808505de0bd415f83d5008e067c1af40679dd2019c96c413d81de3882033c27501463ba40d2804701963e4c15c82d31f063f2437480871fde04f41ea90b303460264860806701162bfa0d2cee900160afc16882dd010e3e4c7e4861100b2473c1ea405985a23e4c16e8fc9042a016209fc2ef0e95016602c90c10b6e13bc57f8099018a04144534059910a028c27083a500b20ee413382a10882086a02cc4e1074a2214051855304f20a1479a813f08e206947d684cd23224aec5298e21040a016209fc4e1027e11ac7d6413f81460ef48db87ab1ffe04fc20b908b06a2110402c92bb067a07bc2664059a43e3ec417182ab044e273c02c8e20827f31448dd92bb1c420b8c2f041198c124bf47e38275021b0a140e3814282133ba408c8ede80bf000402f85db007e4c9a02fc00100be083c35440bf890a072a046c2690dfd017e000808d0e5e04241018019007e04342b480bf06de16fc02f84d1027e125c55f4109843a000401f820300321cbc3cb856906de02fc2df810300be13442b682230e0e0424115816f008908ae10e915d0205088e000808d0aed086e0ce8afe842f1354200420f892a080e0008090840300644199109141d077604f870683ab085c3be871e83671a6c1cc8b23070e06cc4ea8085121228e4249851d03b607543ed41b3831e039c0d941d58ab207543798b7d036e2f120eacb7f036e2f1a0dfc1bf1785074e309861d0d51073e2448bb48237182408d41cb841e0adc00382d705823b0a0e2c01903b902268d18088837f2de44e98bc113822eba0cdc23f1be9061e0018b6682df0e6c0bf836282c7196c590415b893a29841ad84c514c905561db8dea8287028c0a1414b882201420a1c885053610b41d3814682730bbc1d283a70b31048638b88830bf902a682686770152040603082d481db3aac43f40db830a4a42054d05700c202a433b84430202198c94840a98cee3f9a038c071007302a401c82d91b7902a616b82db1bc901c600584a505ba375a030c0190cda0184299853900e20152030c0610ab619b431c406188ce03b42358417014a0184076866d0ab64cfc2d1857502c6036c054829a81db048400080ec82430314255866d024220042788168824312ac29b853308ce09142ad879508de1f0a084d14f039d036e1d28013003213b431a86950d1a086c19f40a9803206bc99f87090ab601c406d82450152092c20b91a30bfd03ee0df910f00b61be41c4933d04ee17b4320854923fe15ac31088110e421c743ad84370ffe174c31240f7830e129c24f913881a3283c82080d12321032e0c281550b3d029e1d28200812f0014176409594f21a341cd40718bf6032a01dc31f2451005e8268677002e1182018cadd136a10cc572402585161674204401382ce004601280110062004c14a8717066207e4042911102ba11ac2c387c70bd6051457d85fd0bae0f6c0538315117e1184180803b08a1009601880130f8e0a5438b8331066e07e4042911102ba01c415f92bb0212009405f80570abd01c60428019267e424c2fc84a321da036c2bc82df03a602fa008c49500621c5c198833703f2025440090ed00224aec08480710bf900460fc8031066e025457f82950662004c3e3808502ba029c40090ed046e187c1838145222212342338459012e2b9c55a858f156622b455d86fd03d605bc49f801106b5025e97e8aed05d624fc101409582ba00c4009808503f218bc31b838f08ce444400c82df0abe02fc3eb8373089e02540ce4089846a019c115403180260a5419881f9010a057416f855f017e015c04282df017e1f1c0e282c2802702148888012802f302c946933f0bf9004e198833703f20214090848d092a02240ae80970e2e005c0098295046a087411180f7072602f4025803101f610640af85fd239a10ac0e583bb02720854180831507821eac38e8db51c823b841608ec8827329a45928b21163e2c240cd8b1c81f702f410e8013052a1c5c1a580fb0bfa050c16140fb802e005485080fb0b1a063207bc5f90bb622fc3544097802e1c5c04b81d50725025e14a8717017a087400980970586)) (q (ReplayFast.packedGroup 6 0x2e12010c0ef0dc6029a00dc0ef0042006c00f8251004d006e029820d00420124000801b0cfe008c326839b012a19e427c84448047021401586e30112019c04d401b8042014c011801b03f60ea436b829324a606ec024808500020c8c94e4023810a008a029c021010a014c0368023a60e008a036c053004203bc23c8019010a006c0fd83a90daa01b40ba8501114101b601080ef1bd611e4029801b05260334719401b80920214000860d037217d42e481d5003601b428a4053804203bc6f5847900a619fc1cd4021812e02bc01080530cfe0e6c7f24021815e026404b80ef010a00841278fa9019629a40688f530b56036c45c81290d36167c00381130d5d036e05780970196224c0248d2f20220202068c0ef000219fc0aa40cb813200841278fa904e6007a057c0010009025e04b80ef014f08746f54097843a025a04cc0ef1c2617cc70a409781de025c9298293039a182204bc09703761b5c33e8b84812f0124000800501024b2c2c582151db1019e1948311010a21dc30d404980ce02640008005012e42040fe8fe5009213c4996404980920e6c53c84ed0d1a09248df4099a09a025a033d08100cd025e24981fd010a025c840802321c6000428e932d1f29025e05d80b9226a03ac24981fd010a0d7c48480010b4603bc042839b023501a618e8262809b37ac030804d1c2e066c6f2404da18603b2022c5df0bc606c201ed2690a7e126a013c259004e00f470480611c4a0b74065800a807b009c1698096804f013401e8045004e072400582dd0e81013600f8e230be6084c3048ae5008a009c0798e09007a012c0518885020a01a423281210e5645b414d85af01320a1480885e50a7a013201ec01f1c4617cc0008b230002007c71185f3042600f405392fd15c900f600082130c122b92013ce231c3200f4022801f042617cc0a883c31bda1eb43d782850e4240840578c0b0b4e009c34d80a70c12382444f82d30cae2bfc71240af9c3200f400f81511bda17cc02285bb2365011600f82131bf2011470c803d1c4611842f9840e814f043412d4045808a1d0416e821081330b44005409780c23892048c019035d01ce0398001215101ce83480730d75020e19f8013067501ce030819c80b304d402f853a807715342a38eea800b001401d8073010602445478a251646025c00783811f86032c10e84cd01a2002c42f8ee7105a30bc70f8113022a086410a80610be201642288f32812f024404180970f0e28e45918a8f0702044c1054097964602445478bc7070e00ec5df86f7000a43c45dc40919736020c0398019164602ec4ea8097178e1e4c3c585a316da1f5c36683690d12026445b8567014e28e4048846f0016300c10e86ab08c20b1403c846b0211029e3448131043e03f460180df017a02ba04bc03b177e02ec4ea81eb1646020c0398097023e26545b6837100762efc0028bb909861a0424b92510e15025e51c803b177e00145dc84c3010607cc03983830d8a2f14389809716da26545fa915101b5025e01d8bbf147200145dc84c307061b145e28345010607cc0399151090e46145ad408385462dec01d8bbf000a020c5128b230f322d9a041c03b177e00145dc80bb02d206f405b80b11646020c0bd817f02e22db441886851691020e01d8019017602c40028169037a150c3e28073807601cc5e38083010a28e404b8b7b01e213d408c837d1645025e041803b000a2ee4007809702e605dc0bc8a8f16da13d45fa81690c0e1b5c0744097807601cc591809709ea2e6a04bcbc7151e0e1c04b408380761acc0028bb909ea2a3c0bb803b177e01cc5e38675164501ce27984f7151e130401d8bbf0d6601cc0418b7a80e7021451c870502a500ee2498bc500e62a3c01d8b7b092a28e424481ab176101ce03989d501762e6a039c493178a00ec5bd8495147202742788bc712be258c05381e519ee1e8441d87df0e9e1e9c887807901f500ee353800517722a3c0d982e1178d0016002849302222dec002803b178e13c454780731472122407a8bb08223001401d84d7178d00ee039800509122ec4269803b092604440d38b7a822328e45e286f3025a0cb408884a0807701cc51c803b01e22dea039c495000900ee08b8005807600145df403b93aa01cc5bd812b178e459401d407380e62f1c09e8117027a01cc09f817303161e0c04b413f80e604f40b284db178e061c5d38a8f05262d240598b230a461cfc09f8b6c830f0fe425e836682cb2f1c5478bbf09921bdc0428a3903b60a4c0b480d90a3a0f8c891922516d904fe34b835c827b01cc0078085003202ec0c084df03fe14745df81690006165405b80b11f4a0fb4185412b93aa021451c80f101761be41bc91a90f4220ec08c848909262ec41938bc48233061c5df403b977e1374345807316f600ec3f3809d0b62000c05d8377151d00ee0398b7b177e061c05d803b151d01ce007899b00e500ee0428a3903ce1c147f887a50eaa1e843a7803a80e72a3c0428a39001e2b942cf8072800b039c66584db0009045e54781b31772134c0ff40f183ca1be434d839906fe3fc43d287fd151e03c454784891762124c07ac1ab178903c60f08bbe814f12245d8409b810a00ac000831304be186c18b8474812f2efc54788e3178d01ce0898323000d019e249809c80b7132c8754053a2c6142a01bc085053a) (ReplayFast.packedGroup 6 0x168a058d04d05a902460ca8091021e02c2048c6331b5e0242087c63304110246048819c81131b8c0444109823e043a082c89109b103f618181468043107401040cf80e61852035c0370023000427a801080774bf404a401182ba12540b48001023e0044016856c8003047c008806b06e601cc0678335007605f40c080730f864cfc3ea8699051e0bdc00040cf819e19dc039803a819f047c008833a80d7047c0f78fdc8077047c008803b02de0dca01dc11f043a007c01d87c3002207bc0c7814510560a6c36b870f0676033c161846b00d5033e1a482ef052101ae00581570586088422c8ee5058a3dfa001c06b03da000c06740fb828a0f4207cc54f009d03de51e807995d201e400d400383d2000a046c0d508bd0006000808c81eb000485440f180020722077c001037d03b600082b281d700040e940e980020802073c0011179039600081f481bf00043094031800200c206dc001232d0366000874681a3000408240cf80020562066c001019d032e0008530818f000418740198032180a062c0010aa9030e00082248183000406040bb8002030a05cc0010dfd02de00092ac816700040c940b180021aca057c0190d3902b600086d8814f0004266409b803204c204cc019116d025e0008788812b0004339409380021ef2047c001141d022e00089a4810b0004397407f800211fa03bc001100d01b6000900c80d700040474067800220da02dc0190a8101560008c5080a70004992404f80024722024c0010125011e00c83ec808b0004062403780020a8a01ac001053d00be00080e4804700640174021800226ca00dc00113b1003e00089b6800726c4000c0af000600d4273801b001e000c01a80bb0e2200040108bc9060e2a4c5bf83650f4220ec3818ae90b164cf40e74001806e000c249803500360c1c011804525b61e943cd8001164a2eec05d85c106fa03dc548400180360c1c0118035008a4b6c3d0883b0f3a0e2401b800309121bd40008b1f163a1a0432084ad2679011604280bb25c100061be85c100360c1c432801b060e0df491787a70b820e2401b800309261bd42f780010d02052432c86248003000412b4023806e000c01a84e70926006c007800116222ddc05d85c114fe168c2638022806f000c01a84890926006c00783070002304c01b804516fa2dd45b986410b9e07643344045806a000c05d801b001e00841cd8493060e021491787a10f4a1d3c3aa8045147648a45484045803600d400180bb001e00841cd8037182612240228ba10b9e077c56f404580360c1c01a80030176003c010839b245e1e8441d879d010a4b8400c80b921fa1b4c10b84930dea1904330811d0bde0e2c1298acb03160f5201bc0350176000c24484930042006c0078307010a17cc2e08b1110822c7459292e125c500d6001801b060e021401a8703006e17cc5188493069a2e743d0883b09124cf45ca4037800600d4249801b173a0c1c0428a31069a1e8441d81e5006e17449864037892600043c740358036003c5b8402383b23f6a010d1650007006c0078307010a00040018169253a4b540f2870325b61e943fe8021085e008c36d80bb150e00d45d0888b00fe2e8c17392ca806b05a400080230db602ec543801b001e4b54183848b236a2fac11484c108964844000801b001e4b54040837b1a5e00d2011c0010036003c96a8169060e02ec8278a868043000c040800302d2008400d800f01760dd400087b7060e4b54042929d03ca4b6c3d2875506ae02e4059802302760f540b9841f032d008e0b4800101761edc00d800f25aa021494e8baf032a06ac5e0402180062e942e7801b060e000400792d5010a4a740f292db0f46203c38181630bee000400d800f25aa1b6c1be8085253a0794077876f004e093c57140038036003c1838021004602ec001402380421c0400d800f00462dc453f8045098a00dc5bb40458036003c0428a2314fe27ac18385130e7a0532011c0210036003c18380230007000c421402380360084183802317d600de1fc84c10a12115c20b402380360c1c0108beb05da006c007802309160a0a011c085032a126a010c01b001e0c1c0428b99146e2de405d80b303ca0d345908a8d06ea1e943ce87550f2200845db8177009e065a010c41901ce10e43e787ef1642006c0078b9901762a345bc8085146e079406c849d07f2440407c8b470042130487c8b6b2282016a010d2250c1d006e00d904d0036018416a80210036018423487588043008400d904d0032018400080c71ef601dc0238037230e2d4c333869100aa22140c840218042008a015c15b15e60d6c57840238092006c56d80bb0982018435d84a88043006c82684c101de133c00d80010c9e006c00085a30092224c146819100d61f441ea91a3024a02b420b401b8092006c571804900360004572802114ba008c042870125f200ac02290f115c2122c93684db0a11011600d8aad004229741c3930b260e2ba2015c01b00022b94463804925f2008401180b301720214073849b008a16240748367220e104c09b808b088e19fc84e402380362b6a010c243003703bc00d81f10042008c6f5926900322c3405b829d0342412c8b1852b08a5008e00d8049004603640154023803607c405b80b107ea008a015c0bb02d10086010801b004707c40248001017605a409286d70752))) (q (q (ReplayFast.packedGroup 6 0x2643a6887d005500f61838006804b0c1c0264021860e022a00ec56f00160034146828b004a0e9c0528045012e160c00e80210a0900960058007008900864128198800f07cc05d8003043a0b5405f846722a1000e05d821d001a000c0bf899509ea001c80884df0c0d001e001899509ea0092001c041008a001c8808003007600f4808841303fe0bb40148aed004230ba020c045000e4044013c41303fe008a003c02f000e023c9a09095000637ac1d283a708f6009c45f8000804f01041aa83e4800f000c01e91a3005e000400d800f000a001c06c838708662a1a003c0270026124c008800680830a1c006403d8d1a03d483e401989e61a5431b8018807702a4008403989d207fc0054037882607fa01ac00b00a210540ff801308224044006401b801e1704002400f801e2f0c00d84951479006e00d8ae9065e2f2400784931785006e00d8b6f001e2f0c01a803702c213ac4ca403780f203ec0138a9307022c9a00dc037006a01e400d81e300762d743a880388077003c5e1801b000a0ccc5748bc9115e073a01cc00f17862d7415391810e622ed42478bc8806b01e400d81e3001e2f0c01a8004806f01e407d8110806b2dfc38183f1039d003e00d843500090006000800e8067000407c400580020012018c00101c900be0008030805b000410340298002032a012c0010189008e00080ac804300040364017800206b2009c001009d004600085a2801b000401a400b800200da003c00b1dd50006000808521b200041e8801100bd000e09390d901420772000c0070002161c18380730cee003402191d7020a115c0418c8d00260d0c035849501be036c063800307361bcc7bc839e8027004c92d400d800202ec0038061209a17e42fd800d002e007e1d28008802f00040038677002e05b41a14017801a02ec00085f90bf601848268008801b003400080070cee070c00b810f00de027c0e88295005e044c05940178002003404f80bb000e19dc039816901be036c00b805706860a54047802e802f161c183801300d6000c06386270cbd003600b8007001a05b4000801f0bf617e405d806100ea3fcc246810708c5005e003800d002600b2006c01f0832001c0008061209a060c33b933f017601cc00684f508261d0c03a90c1002e019c1808315077e03dc06187ab0f6a0e1c80587390b2e173402e40178072009a006c021000e000433b849b0502007c0af85f919b217ec82680bb267e01840398477089a1204011800d0856468c05e90c1004a005c0388aac804b01ec0334021892a007c00080070cee1c641a1401f8002001c33b801f0686000400382950bf6024c00b8b18803f001c009806b0089007604682908003007456d801d00e6001c000821d00421c542fe80f31156050c00f8025117e2c62012c0c1112d007e8b681ff10c6007a010c4550e1e009200fc093004d00761f58021036a007c000800700661c5c14a813901fe21642fe80c90c5213ec9398029003a4b0a019c007000200f2010c0070002008401980948043001c00080210067176c42c872b004b1c5c1a14021843a01cc0408021014622fa010c08125fa22fc09080ea803f0004003807300962c3401980410042011c0288415082202d4012803b00460a6c116801e808f456c028402180a203cc003829502861c5c2fe8859036a00cc0f98185161a012c0008073082a02d48ad87c31872011c01083db07ea192a010c021117e0252010c0210d4a039a023c2950e2e17ac19981d70c521a9445f80e6808306140bd803d03e6015420a81a8807b07041a1403b815e01d2019c04b008a01240da84151a5e001c5868001016e023c03b80e9014e027c0978033105602e4387871500fd00ce04781b5000e01cc38b83a503fe17f416f85d906ba033c019802b117e2222019c07d185e0082012c1c10681007e04a86a501bd002e127801e8003001c0088007002601cc1cd80070026009419d82e3043a059c00085eb0016009c00f847304d600cc79c82dd1d4900ce0b382a50585009610e8007002601cc387833509321cac42c83db00220e6c01d4001807a01cc0198801000e458c0b68467092a12340008007002601cc1cd805301de0a6c04792fd07d20374012842b02e6037c47180ec807b001c00986d7105500ce3388007800e018405d80b0800f0714003910b000e010402c80330536087404e804b0296014480880b500d2011c01e828501110276019829b01a60a14003804100b2087404e80898222040c0334041800e0334020853b01360144069808902d103368858006808300cc50b804081170184026c0bb05a9010608880330536087403380bb02060b5414281f680672674003c04d053602ec10e8007020222aa003c04d0536033406982850176022c022821d00e6035c209800705da01040684007800e044401985eb1f3205ac7d2840f1ea1035e80880d182060202066c04d05361774053808f008a0874039804b02960454066812f0e6622ac0da809501d20bb406b404d81160114053808f043a01cc38b8295036e0324069804b01a2045409780df012a0204026930f0d3e05aa045c045014e023c04e8717052a06dc06480d3009604bc06d8325012901a604585f5086201a208ac4150089044e8ad808e801f2c8c58d8433001d044605d80070222385c16d80268223458c21e410fa27a) (ReplayFast.packedGroup 4 0x412c00a8529000609a200cc0a3050e007407882890012195c003800b074a000c00c826909c2007c3568aff0072126a00fc0090cae0cfa00ec0090cae001c0059081093649a405d80031806072c16a814f0a7207cc05382b48013008400f8493003a00e400d801100122b9a010c01f003a124c01c801b000e215c00880e115cd007600f8039001e006c2498ae7002f005c42b801c802f005c00383832631007e0188091001e006c006800b0026008c8d1801f00420076003904d00390086003803b1e59007e005800710ae0f44091806509224734070401d870621e2004c0071c660c82003c007003a002400f880d0ce20cfc24a8012803f0074003800b074a003414583a7051a0b1c1a7821d006a04340858461001208b419882f501aa0b7c3058093003e02f402d401f8006029c0c684b1082d001e00e800b017608740e5800314a6001c053401d843a002c00680bb051a0a2c00cc2d5074e007a004c21d003a0294004806321b200fc1e2800d03de026c02d828b0c150026004856f08c10026006828b051a002c001801d082607fc05d856f0042040c1d383a500120b1c01982f501aa08bc30585b3096a006434c402180420944005802700390086010801d0016003420981ff0ade00f409980bb004a004c1fc83fb0a9e468c13f822f0fa2)) (q (ReplayFast.packedGroup 2 0x5c0074005800a00242c586570022001c00a85e7002600e400d8fa9048e215c7194015802a001c00581890016005414482870012195c00c8309074e059c05580e3010e007416182c7092a03f4016401d8016458c0a0801b001e0e0c1644019802a002c0fc8287043a042400185810395005600c800b0f8e) (ReplayFast.packedGroup 1 0x6800b00062c640008029006e4042001c003000e00bc00a85e68007002c00280090072001c00985e72022000c84540098036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27740 : (runProg 6 (evenMask 217) (s27740,get4 s27740 0) p27740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R Z4935 u84 84),Z810,Z810⟩,⟨Z1906,Z5872,Z1906,Z1906⟩,⟨(R u49 Z2920 49),Z6789,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z166 u36 36),Z4072,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1153 u24 24),Z5144,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2217 108),Z6174,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3127 63),(R Z7125 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4300 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5341 u86 86),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7269,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),(R Z5720 u38 38),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2634 113),Z6616,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R Z7584 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4989,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨Z2966,(R Z6836 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4148,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5188,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2301,Z6211,Z2301,Z2301⟩,⟨Z3195,Z7175,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z500 106),Z4466,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1407 26),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2517 49),(R Z6488 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z7305 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z706 70),Z4728,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1630 u24 24),(R (R Z5762 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6691,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3616,(R Z7665 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5024 u38 38),Z973,Z973⟩,⟨Z2095,Z6104,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z7044,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4204 u84 84),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u26 Z1294 26),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2348,Z6248,Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z7200 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4534,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u84 84),(R (R Z5454 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2538 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3401,Z7392,Z3401,Z3401⟩⟩,⟨⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5784 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2768,Z6736,Z2768,Z2768⟩,⟨Z3663,(R Z7727 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R Z5069 u84 84),Z1048,Z1048⟩,⟨(R u106 Z2171 106),Z6132,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3096 u44 44),(R Z7096 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4262 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1314 26),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2382,(R Z6308 u94 94),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R Z7239 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4578 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u26 Z1501 26),Z5648,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2576 113),Z6567,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3488,(R (R Z7442 u94 94) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),(R Z4904 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R Z5811 u38 38),Z1810,Z1810⟩,⟨(R u127 Z2847 127),Z6761,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3771,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u49 Z2932 49),(R Z6818 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4098,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5151 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6186,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4308 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7280,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5747,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2656,(R Z6623 u118 118),Z2656,Z2656⟩,⟨Z3566,Z7631,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5008,Z940,Z940⟩,⟨(R Z2027 u104 104),Z6008,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6854 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R (R Z5196 u84 84) u86 86),Z1261,Z1261⟩,⟨Z2319,Z6223,Z2319,Z2319⟩,⟨Z3200,Z7179,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z513 15),(R Z4478 u38 38),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,(R (R Z5385 u38 38) u86 86),Z1411,Z1411⟩,⟨(R u113 Z2526 113),(R Z6494 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7332 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),Z4749,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5766 u36 36) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2706 49),Z6699,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7685 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z5034,Z980,Z980⟩,⟨(R Z2108 u42 42),Z6112,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7051 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R u26 Z1298 26),(R Z5245 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z7218,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z576,Z4548,Z576,Z576⟩,⟨Z1465,(R (R Z5470 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7423 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1755 106),(R (R Z5788 u36 36) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2778 u38 38),Z6744,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3689,(R Z7731 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6140,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3106,Z7108,Z3106,Z3106⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4270 u86 86),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1356,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1356,Z1356⟩,⟨(R u106 Z2386 106),Z6318,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3260 127),(R Z7245 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z608,(R (R Z4586 u36 36) u100 100),Z608,Z608⟩,⟨(R u26 Z1505 26),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2596 49),Z6579,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,Z7452,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z766 15),Z4916,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5828,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,Z6766,Z2855,Z2855⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4948 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u70 Z1957 70),Z5964,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2947 113),Z6825,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4116,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1181,(R (R Z5155 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u108 Z2278 108),Z6194,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),Z7151,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,Z4364,Z459,Z459⟩,⟨Z1399,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨(R u40 Z2469 40),Z6448,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3296 127),(R Z7290 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z678,Z4708,Z678,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5752,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u36 36),Z6659,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z7639 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z962,(R (R (R Z5012 u36 36) u38 38) u100 100),Z962,Z962⟩,⟨(R u40 Z2039 40),Z6020,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3002,Z6880,Z3002,Z3002⟩⟩,⟨⟨(R u70 Z275 70),Z4178,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1285 u90 90),(R (R Z5200 u84 84) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2331,(R Z6228 u118 118),Z2331,Z2331⟩,⟨Z3215,Z7187,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z539 79),Z4498,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,(R Z5393 u86 86),Z1426,Z1426⟩,⟨(R u113 Z2530 113),(R Z6504 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7342,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),Z4764,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5776 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6706,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7702 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,Z5052,Z990,Z990⟩,⟨(R u106 Z2116 106),Z6122,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),(R Z7057 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4234 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1302 26),(R Z5260 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6284,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),Z7228,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4556 u36 36) u38 38) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,Z5605,Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6555,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,Z7430,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4863 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,(R Z5794 u38 38),Z1782,Z1782⟩,⟨(R u63 Z2815 63),Z6749,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3694,(R Z7766 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,⟨Z1085,(R Z5087 u86 86),Z1085,Z1085⟩,⟨(R u106 Z2179 106),Z6160,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3113 108),Z7115,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4278 u38 38) u86 86),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1370,(R Z5303 u84 84),Z1370,Z1370⟩,⟨Z2390,Z6340,Z2390,Z2390⟩,⟨Z3264,Z7249,Z3264,Z3264⟩⟩,⟨⟨Z612,(R Z4608 u38 38),Z612,Z612⟩,⟨Z1509,(R (R (R Z5708 u36 36) u38 38) u100 100),Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z6592,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3512,Z7475,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4921 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),Z5853,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,Z6776,Z2870,Z2870⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),(R (R Z4981 u36 36) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6829 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4128 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1228 88),(R Z5162 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2287 108),Z6200,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3175,Z7169,Z3175,Z3175⟩⟩,⟨⟨Z486,Z4450,Z486,Z486⟩,⟨Z1403,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100),Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6464,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7296 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4718,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1606,(R (R (R Z5757 u36 36) u38 38) u100 100),Z1606,Z1606⟩,⟨Z2684,(R Z6667 u118 118),Z2684,Z2684⟩,⟨Z3595,Z7648,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5018 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z6027,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z3013 u90 90),Z7040,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 Z286 70),Z4186,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u26 Z1290 26),(R (R Z5206 u84 84) u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2343,Z6236,Z2343,Z2343⟩,⟨(R (R Z3227 u94 94) u118 118),Z7193,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4516 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5411 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6523 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z7352 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z737 15),(R Z4791 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5780 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6711 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,(R (R Z7710 u94 94) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5061 u84 84),Z1025,Z1025⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6127 u94 94),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3073,(R Z7071 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),(R Z4242 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1306 26),(R Z5267 u84 84),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2378,Z6291,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z7235,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z599,(R (R Z4572 u36 36) u100 100),Z599,Z599⟩,⟨(R Z1495 u94 94),(R (R Z5613 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6562 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7435 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z758,(R (R Z4867 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1788 u36 36),(R Z5806 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),Z6754,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,Z7804,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4046,Z158,Z158⟩,⟨Z1129,(R (R Z5128 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2189,Z6167,Z2189,Z2189⟩,⟨Z3119,(R Z7119 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5310 u84 84),Z1381,Z1381⟩,⟨Z2394,Z6347,Z2394,Z2394⟩,⟨(R u63 Z3268 63),Z7261,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4617 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),(R (R Z5713 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3528,(R Z7567 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4928 u38 38) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1899,Z5867,Z1899,Z1899⟩,⟨(R u88 Z2892 88),(R Z6782 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4936 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z5890,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6790,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z167 u36 36),Z4074,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2223 108),Z6176,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R (R Z7126 u94 94) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7270 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4646,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R Z5721 u38 38),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2635 113),Z6619,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7585 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5002 u36 36) u100 100),Z917,Z917⟩,⟨Z2016,Z5999,Z2016,Z2016⟩,⟨(R u26 Z2969 26),(R (R Z6837 u94 94) u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4152 u36 36) u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5191,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2302,Z6212,Z2302,Z2302⟩,⟨Z3196,Z7176,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z503 106),Z4470,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u26 Z1408 26),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2518 49),Z6490,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,Z7320,Z3322,Z3322⟩⟩,⟨⟨(R u70 Z708 70),Z4738,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1631 u24 24),(R (R Z5763 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6692,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3617,Z7682,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R Z5025 u38 38),Z974,Z974⟩,⟨(R Z2104 u42 42),Z6106,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),Z7045,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4206 u84 84),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u26 Z1295 26),(R Z5239 u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2351,(R Z6250 u94 94),Z2351,Z2351⟩,⟨(R u63 Z3235 63),Z7215,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z562,Z4538,Z562,Z562⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5464 u36 36) u38 38) u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6531 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3405,(R Z7395 u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4828 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5785 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6737 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,(R (R Z7728 u94 94) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z5071 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2172 106),Z6135,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3097 u44 44),Z7104,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4264 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1341,Z1341⟩,⟨Z2383,Z6310,Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R Z7240 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z605,(R (R Z4579 u36 36) u100 100),Z605,Z605⟩,⟨Z1502,(R (R Z5653 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2577 113),Z6568,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3489,(R Z7443 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z763 15),(R Z4905 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),(R Z5812 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6762 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4943 u38 38) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,Z5960,Z1920,Z1920⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4100,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1161 88),(R (R Z5152 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6188,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),Z7141,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4310 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),(R Z5359 u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7287,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5748,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R Z6624 u118 118),Z2665,Z2665⟩,⟨Z3572,(R Z7633 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5009,Z941,Z941⟩,⟨(R Z2028 u104 104),Z6016,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,(R Z6861 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4172,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5197 u84 84) u86 86),Z1273,Z1273⟩,⟨Z2326,Z6224,Z2326,Z2326⟩,⟨Z3201,Z7184,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),Z4482,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,(R (R Z5386 u38 38) u86 86),Z1412,Z1412⟩,⟨(R u113 Z2527 113),(R Z6495 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z7333,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),Z4750,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,(R (R Z5767 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7687 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z5035,Z984,Z984⟩,⟨(R u106 Z2110 106),Z6118,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z7052,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4218 u38 38) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1299 26),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6264,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),Z7224,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,Z4550,Z579,Z579⟩,⟨Z1470,(R (R Z5598 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6539,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7424,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),Z4857,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1756 106),(R Z5790 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2779 u38 38),Z6745,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3690,(R (R Z7732 u94 94) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z5083 u86 86),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6147,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3110,Z7109,Z3110,Z3110⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4272 u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1364,(R (R Z5281 u38 38) u84 84),Z1364,Z1364⟩,⟨(R u106 Z2387 106),Z6319,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3261 127),(R (R Z7246 u94 94) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4588 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u26 Z1506 26),(R (R Z5668 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R Z7459 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z767 15),Z4917,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5829,Z1817,Z1817⟩,⟨Z2859,Z6767,Z2859,Z2859⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z4950 u86 86),Z864,Z864⟩,⟨(R u70 Z1959 70),Z5968,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2952 113),Z6826,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4122 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1216 88),(R (R Z5156 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6195,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3164 127),Z7159,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4422,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1400,(R Z5369 u86 86),Z1400,Z1400⟩,⟨(R Z2477 u44 44),(R Z6452 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3297 127),Z7291,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z684,Z4710,Z684,Z684⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5753 u36 36) u38 38) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u36 36),Z6660,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3591,(R Z7640 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z963,(R (R Z5013 u36 36) u100 100),Z963,Z963⟩,⟨(R u40 Z2040 40),(R Z6023 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),(R Z6881 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u70 Z277 70),Z4180,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1286 u90 90),(R (R Z5202 u84 84) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,Z6230,Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z7190,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z543 79),Z4502,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,(R Z5396 u86 86),Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z6512 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7349 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4768 u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5777 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6707,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7703 u94 94) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z992 u24 24),Z5053,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2135,Z6123,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7058,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4236 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1303 26),(R Z5264 u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 Z2375 106),(R Z6287 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),Z7229,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4558 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1492,Z5606,Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7431,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4864 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1785,(R Z5795 u38 38),Z1785,Z1785⟩,⟨(R u63 Z2820 63),Z6751,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3696,(R Z7768 u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨Z1094,(R (R Z5092 u36 36) u100 100),Z1094,Z1094⟩,⟨(R u106 Z2181 106),(R Z6163 u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3114 108),(R Z7116 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z406,(R (R Z4280 u38 38) u86 86),Z406,Z406⟩,⟨Z1371,(R Z5306 u84 84),Z1371,Z1371⟩,⟨(R u106 Z2391 106),(R Z6342 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3265 63),Z7254,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,(R Z4610 u38 38),Z618,Z618⟩,⟨Z1510,(R (R Z5709 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2619,(R Z6595 u118 118),Z2619,Z2619⟩,⟨Z3517,Z7483,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),(R Z4924 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),Z5859,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2871 40),(R Z6777 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z4983,Z887,Z887⟩,⟨(R u40 Z1978 40),Z5984,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2958 113),(R Z6830 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5167,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6202,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z489 106),Z4454,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1404,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1404,Z1404⟩,⟨(R u49 Z2514 49),Z6472,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨Z694,Z4720,Z694,Z694⟩,⟨(R Z1627 u24 24),(R (R (R Z5758 u36 36) u38 38) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2694 u100 100),(R Z6668 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3613,Z7649,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5019 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6028,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3018,Z7041,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z288 70),Z4188,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u26 Z1291 26),(R (R Z5207 u84 84) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,Z6242,Z2344,Z2344⟩,⟨(R (R Z3228 u94 94) u118 118),Z7194,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4520 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5413 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6524 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3365,(R Z7360 u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u15 Z739 15),(R Z4795 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5781 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R Z6712 u118 118),Z2755,Z2755⟩,⟨Z3645,(R Z7711 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R Z5062 u84 84),Z1026,Z1026⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6128 u94 94),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,Z7078,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),(R Z4248 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u106 Z2379 106),Z6292,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),(R Z7236 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4574 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1496 u94 94),(R (R Z5614 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6563 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R Z7436 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z759 15),Z4882,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R Z5807 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z6755,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7849 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4050,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1141,Z5134,Z1141,Z1141⟩,⟨Z2203,Z6168,Z2203,Z2203⟩,⟨Z3124,(R Z7120 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z429,(R Z4294 u86 86),Z429,Z429⟩,⟨Z1382,(R Z5315 u86 86),Z1382,Z1382⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z7262,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4630,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R (R Z5714 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2624 113),Z6607,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3531,Z7577,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z792 79),(R Z4929 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,Z5868,Z1900,Z1900⟩,⟨(R u88 Z2903 88),Z6783,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4939 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z5918,Z1912,Z1912⟩,⟨(R u49 Z2926 49),(R Z6791 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z172,Z4080,Z172,Z172⟩,⟨(R u88 Z1156 88),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2224 108),Z6182,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R Z7127 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4304 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5350 u86 86),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7271,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4680,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z5723 u38 38),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z7586 u94 94) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5003 u38 38),Z922,Z922⟩,⟨(R Z2024 u104 104),Z6000,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u26 Z2972 26),(R Z6838 u94 94),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4158,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2313,Z6219,Z2313,Z2313⟩,⟨Z3197,(R Z7177 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4474 u36 36) u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1409 26),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2524 49),Z6491,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7321 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u70 Z712 70),Z4740,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u88 Z1649 88),(R (R Z5764 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6695 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3618,(R Z7683 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R Z5027 u38 38),Z978,Z978⟩,⟨(R Z2105 u42 42),Z6107,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),Z7049,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4210 u84 84),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R u26 Z1296 26),(R Z5243 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2352,(R Z6252 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7216 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,Z4542,Z565,Z565⟩,⟨Z1447,(R (R Z5465 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2541,(R Z6532 u94 94),Z2541,Z2541⟩,⟨Z3408,Z7396,Z3408,Z3408⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5786 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2776 u38 38),Z6739,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3666,(R Z7729 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4010 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R Z5072 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6136,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨Z349,(R Z4266 u86 86),Z349,Z349⟩,⟨Z1343,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨Z2384,Z6314,Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7242 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4580 u36 36) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,Z5659,Z1503,Z1503⟩,⟨(R Z2593 u118 118),Z6571,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3491,Z7450,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z764 15),Z4910,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),(R Z5813 u38 38),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),Z6763,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4944 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,Z5962,Z1922,Z1922⟩,⟨(R u113 Z2943 113),Z6820,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4106,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R (R Z5153 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6190 u94 94),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),Z7144,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4330 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),(R Z5361 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z7288 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),Z6627,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,(R Z7634 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,Z5010,Z960,Z960⟩,⟨Z2029,Z6018,Z2029,Z2029⟩,⟨(R u106 Z2994 106),Z6870,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4174,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,(R Z6226 u118 118),Z2329,Z2329⟩,⟨Z3203,Z7185,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z519 15),Z4490,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R (R Z5388 u38 38) u86 86),Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z6496 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z7340,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4757,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5774 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6703 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7694 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z5047,Z985,Z985⟩,⟨(R u106 Z2113 106),Z6119,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),Z7055,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4222 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1300 26),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6272,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),Z7226,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4552,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,Z5600,Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6547,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,Z7425,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1761 u100 100),(R Z5791 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2806,Z6747,Z2806,Z2806⟩,⟨Z3691,(R Z7739 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1081,(R Z5084 u86 86),Z1081,Z1081⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6148,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3111 108),Z7110,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1366,(R (R Z5283 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2388,Z6336,Z2388,Z2388⟩,⟨(R u127 Z3262 127),(R Z7247 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4590 u38 38),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1507 26),(R (R Z5669 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2598 49),Z6587,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3508,Z7465,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z768 15),Z4919,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨(R u40 Z2862 40),(R Z6768 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z875 26),(R Z4951 u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u70 Z1968 70),Z5970,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2953 113),(R Z6827 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨(R u88 Z1217 88),(R Z5157 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6196,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3165 127),Z7162,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4426,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1401,(R Z5371 u86 86),Z1401,Z1401⟩,⟨(R Z2504 u104 104),Z6456,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7292 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z690,Z4712,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5755 u36 36) u38 38) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u36 36),Z6663,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3593,(R (R Z7641 u94 94) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5015 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2050 40),(R Z6024 u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3005 106),Z6882,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u70 Z282 70),Z4182,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1287,(R (R Z5204 u84 84) u86 86),Z1287,Z1287⟩,⟨Z2341,Z6231,Z2341,Z2341⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7191 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z544 79),Z4506,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,(R Z5404 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R Z6519 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,(R Z7350 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5778 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6708,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7708 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),Z5054,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6124,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3068,Z7067,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R Z4238 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1304 26),(R Z5265 u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2376,(R Z6288 u118 118),Z2376,Z2376⟩,⟨(R u127 Z3249 127),Z7230,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z594,(R (R Z4560 u36 36) u100 100),Z594,Z594⟩,⟨Z1493,(R (R (R Z5608 u36 36) u38 38) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2549 49),Z6559,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7432 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4865 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z5802 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z6752,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,Z7793,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z147,Z4040,Z147,Z147⟩,⟨(R (R Z1100 u6 6) u24 24),Z5116,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u106 Z2182 106),(R Z6164 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3115,Z7117,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z5308 u84 84),Z1375,Z1375⟩,⟨(R u106 Z2392 106),(R Z6343 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3266 63),(R Z7255 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4612 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1511 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2621 113),(R Z6596 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7484 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z788 79),(R Z4926 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z5863,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2873 40),Z6778,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4987,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u40 Z1980 40),(R Z5988 u94 94),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2961,(R Z6831 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z218 u6 6),Z4142,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5179,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2295,Z6203,Z2295,Z2295⟩,⟨Z3191,(R Z7172 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u106 Z492 106),Z4456,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u26 Z1405 26),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2515 49),Z6480,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7299,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u6 6),Z4724,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1628 u24 24),(R (R (R Z5759 u36 36) u38 38) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2695 u84 84),Z6671,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3614,(R Z7650 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5020 u36 36) u100 100),Z969,Z969⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6102,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3019 63),(R Z7042 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4190 u84 84) u86 86),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u26 Z1292 26),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨(R (R Z3229 u94 94) u118 118),Z7198,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4522,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1443 u90 90),(R Z5414 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2536 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R Z7368 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z741 15),(R Z4798 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z5782 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2757,Z6731,Z2757,Z2757⟩,⟨Z3647,(R Z7719 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1045,Z1045⟩,⟨(R u106 Z2169 106),Z6130,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3094 u44 44),(R Z7080 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4250 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u106 Z2380 106),Z6300,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),Z7237,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4576 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1497 u94 94),(R (R Z5616 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6564 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z7440 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z4900,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5808 u38 38),Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z6756,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3704⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4058 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z6170,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),(R Z7122 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6406 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7263 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R (R Z5715 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7578 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z793 79),(R Z4933 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,Z5870,Z1901,Z1901⟩,⟨(R (R Z2906 u104 104) u118 118),Z6784,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4941 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z5942,Z1918,Z1918⟩,⟨(R u49 Z2929 49),Z6817,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z178,(R (R Z4084 u36 36) u100 100),Z178,Z178⟩,⟨(R u88 Z1158 88),(R (R Z5149 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z7134,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5352 u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6420,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7279,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4688,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,Z5730,Z1520,Z1520⟩,⟨Z2647,(R Z6622 u118 118),Z2647,Z2647⟩,⟨Z3559,(R Z7587 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5004,Z938,Z938⟩,⟨(R Z2025 u104 104),Z6007,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2978 26),(R Z6846 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R (R Z5195 u84 84) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨Z3199,Z7178,Z3199,Z3199⟩⟩,⟨⟨Z512,(R (R Z4476 u36 36) u100 100),Z512,Z512⟩,⟨(R u26 Z1410 26),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2525 113),Z6492,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7331,Z3325,Z3325⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4741 u36 36) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u88 Z1650 88),(R (R Z5765 u36 36) u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2700,(R Z6696 u118 118),Z2700,Z2700⟩,⟨Z3619,Z7684,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,(R Z5028 u38 38),Z979,Z979⟩,⟨(R Z2107 u42 42),Z6108,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),Z7050,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R (R Z4214 u36 36) u84 84) u100 100),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R u26 Z1297 26),(R Z5244 u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7217,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,Z4544,Z567,Z567⟩,⟨Z1452,(R (R Z5469 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6535,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7412 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4849 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5787 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2777 u38 38),Z6740,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3668,(R (R Z7730 u94 94) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4012 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R Z5077 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6139,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7107 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z353,(R Z4268 u86 86),Z353,Z353⟩,⟨Z1355,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1355,Z1355⟩,⟨(R u106 Z2385 106),Z6316,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3258 127),(R Z7244 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4584 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3496,(R Z7451 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4911 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),(R Z5815 u38 38),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),Z6764,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4947 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5963,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6821,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4112,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1171,(R (R Z5154 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u108 Z2274 108),(R Z6192 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3162 127),Z7148,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R (R Z4332 u36 36) u100 100),Z455,Z455⟩,⟨(R u26 Z1398 26),(R Z5362 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u40 Z2468 40),(R Z6444 u118 118),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3295 127),Z7289,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5751,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u36 36),Z6628,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7635 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z5011,Z961,Z961⟩,⟨(R u40 Z2038 40),Z6019,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),Z6878,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4176,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5199 u38 38) u84 84) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,(R Z6227 u118 118),Z2330,Z2330⟩,⟨Z3209,(R Z7186 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),Z4494,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R (R Z5389 u38 38) u86 86),Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R Z6500 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R Z7341 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4758 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6704 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R (R Z7695 u94 94) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z5050,Z986,Z986⟩,⟨(R u106 Z2115 106),Z6120,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),Z7056,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4232 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1301 26),(R (R Z5259 u38 38) u84 84),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2372 u38 38),Z6280,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),(R Z7227 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4554 u36 36) u38 38) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,Z5604,Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7426,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4860 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z5792 u38 38),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6748,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3692,(R Z7746 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,(R Z5086 u86 86),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6156,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3112,Z7114,Z3112,Z3112⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1369,(R Z5290 u84 84),Z1369,Z1369⟩,⟨Z2389,Z6339,Z2389,Z2389⟩,⟨(R u127 Z3263 127),Z7248,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4606 u38 38),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1508,(R (R Z5671 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u49 Z2606 49),Z6588,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3510,(R Z7466 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z785 79),Z4920,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),Z5836,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2865 40),Z6775,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4980,Z876,Z876⟩,⟨(R (R Z1971 u104 104) u118 118),Z5980,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4126 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R Z5161 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6198,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7168 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4432 u36 36) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1402,(R Z5372 u86 86),Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7295,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4716,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5756 u36 36) u38 38) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6664,Z2678,Z2678⟩,⟨Z3594,(R Z7642 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R (R Z5017 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z6026,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z3008 106),Z7038,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u70 Z284 70),Z4184,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 Z1289 26),(R (R Z5205 u84 84) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨(R Z3226 u94 94),Z7192,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4510,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1439,(R Z5408 u86 86),Z1439,Z1439⟩,⟨(R u113 Z2533 113),(R Z6520 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R Z7351 u94 94) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5779 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6710 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7709 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R (R Z5057 u84 84) u86 86),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6126 u94 94),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3071,Z7070,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R Z4240 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1305 26),(R Z5266 u84 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2377,Z6290,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4568 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1494 u94 94),(R (R Z5609 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2550 49),Z6560,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7434 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4866 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R Z5803 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6753 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R Z7794 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z155,Z4044,Z155,Z155⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5117 u36 36) u100 100),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u106 Z2187 106),Z6166,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3117 108),(R Z7118 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z5309 u84 84),Z1376,Z1376⟩,⟨(R u106 Z2393 106),Z6346,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3267 63),Z7256,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4616 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3527,(R Z7486 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z789 79),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6781,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4988,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1983 40),Z5992,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,(R Z6835 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4146,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5185,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2300,Z6204,Z2300,Z2300⟩,⟨Z3194,Z7173,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z498 106),Z4458,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u26 Z1406 26),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2516 49),Z6484,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,Z7304,Z3319,Z3319⟩⟩,⟨⟨(R u70 Z702 70),Z4726,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1629,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1629,Z1629⟩,⟨(R (R Z2696 u84 84) u100 100),Z6672,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3615,(R Z7658 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,(R Z5021 u38 38),Z972,Z972⟩,⟨Z2083,Z6103,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z7043,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4202 u84 84),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u26 Z1293 26),(R Z5236 u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7199,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4524,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5417 u86 86),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7375 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4803 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5783 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2762,Z6735,Z2762,Z2762⟩,⟨Z3661,(R Z7722 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨(R u106 Z2170 106),Z6131,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3095 u44 44),Z7081,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4252 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1311 26),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 Z2381 106),(R Z6306 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z7238 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z603,(R (R Z4577 u36 36) u100 100),Z603,Z603⟩,⟨Z1499,Z5630,Z1499,Z1499⟩,⟨(R u113 Z2571 113),Z6566,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3467,(R Z7441 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5810 u38 38),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6760,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4060 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z5138 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2214 u44 44),Z6172,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),(R Z7124 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4298 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z5340 u86 86),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6408 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7268,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4637,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R (R Z5716 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6615,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,(R Z7582 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z794 79),(R Z4934 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,Z5871,Z1905,Z1905⟩,⟨Z2912,Z6785,Z2912,Z2912⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27740 ok27740)
