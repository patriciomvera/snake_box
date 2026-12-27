import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 846766895805202468) (lf 57349)) (node (lf 417827) (lf 9150422809263519252496) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 136351925076026) (lf 15772377291) (lf 15772377291)) (node (lf 7986896947) (lf 129757338239064) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 9002857878166480322602) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 100065759117336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254343) (lf 105013292728328) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 1062947375842476040) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516339626131) (lf 837759151358033948) (lf 8707809062073997606972) (lf 99516339626131)) (node (lf 134702322573477) (lf 1134992876326354972) (lf 134702322573477) (lf 134702322573477)) (node (lf 778319) (lf 105013293285396) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8560054939110678544396) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 14630469699) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 1116988373153087534) (lf 35738222026797) (lf 35738222026797)) (node (lf 136355549880550) (lf 1062954526829281322) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277077) (lf 81369766494228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 89070240874630) (lf 3162451) (lf 8707908128071660404772) (lf 89070240874630)) (node (lf 10846928735012479320070) (lf 8265069165716397735952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129757137682572) (lf 1117005965339246656) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867061) (lf 801717702841434120) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 3416479) (lf 1044932977064607794) (lf 9731956871)) (node (lf 32439284441139) (lf 1116976278525181976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549291054346977304) (lf 122609640030216) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980599027) (lf 1062952873400696840) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 117658683621420) (lf 1062964968028831826) (lf 12282159251)) (node (lf 31339772698647) (lf 95661806960684) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 909832139095752740) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 846753701665669132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1135026963804553306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129722712109) (lf 122609103093816) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195173) (lf 8560199058696801173524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 1044926379994841126) (lf 11208417415)) (node (lf 32438747504683) (lf 8043483061248158040088) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583948817) (lf 123159664394326) (lf 7583948817) (lf 7583948817)) (node (lf 16980549813) (lf 990873288056143880) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 684626310546522128) (lf 909830483788398648) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 9150593950447406153752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 860280996711710732) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 6567707499954620760076) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 1135006073083625524) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813337) (lf 1135009369000722476) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852630117) (lf 860285396503117862) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 9003056020057410568204) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 9150269686876188377104) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 9298086853637220974644) (lf 516143) (lf 516143)) (node (lf 7584211051) (lf 1099000917242314812) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 8707610890496253411364) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476770955) (lf 3342691) (lf 801734198066298922) (lf 11476770955)) (node (lf 59927477723179) (lf 6715398552731947221016) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698569875) (lf 9150593980134220103758) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 846767993437601800) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 1044950569250865208) (lf 14161436819)) (node (lf 33538930286629) (lf 810733699129049116) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853149) (lf 1044957718492545036) (lf 14832853149) (lf 14832853149)) (node (lf 141304224522429) (lf 8707601870102859120652) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 1117005965339246636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781927) (lf 1062972118746890278) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 4362346521) (lf 1116971880478507024) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 119858981978166) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 1044957722653294666) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3326265) (lf 801730899531415588) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 9002857874867945439268) (lf 548869)) (node (lf 1466531) (lf 1080943082922835984) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 9298167921729048674362) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 1062972122370768988) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 3228021) (lf 990885382684606506) (lf 10537246859)) (node (lf 11745419407) (lf 8855256894083166552088) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038389123694614) (lf 91263693275144) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284712) (lf 111055640920072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537345173) (lf 981874339434151964) (lf 1098981670956761148) (lf 10537345173)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827023) (lf 1062954525352886292) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 6936777489418304241676) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 16107462768) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 131953073193006) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 1004418177570586674) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 1098959680723943444) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 765703199876530214) (lf 1409392645)) (node (lf 11745419399) (lf 8855401004873196158992) (lf 11745419399) (lf 11745419399)) (node (lf 5302214671) (lf 1117015860944044096) (lf 5302214671) (lf 5302214671)) (node (lf 13724918087124272316468) (lf 990868890009567240) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 3359103) (lf 8560136024794692288562) (lf 13892706443)) (node (lf 92484965266054652776169490) (lf 119856968712216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133398278171) (lf 122610311200776) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1062964968028782600) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 136350381572140) (lf 1062977062656868440) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 98960341893164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942187) (lf 105014367027236) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 9002857861673805905932) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 1135039058432458864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021045) (lf 1080962874132135988) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429788193594314408036) (lf 120959097602104) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 1044916484390453268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3342685) (lf 8560136018197622521894) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 9297861658262689251352) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470298128) (lf 123159932829786) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147495) (lf 765702099425329160) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 89619861700624) (lf 1044938474622779448) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 810733698323677212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 105012756152332) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 8559955859918876213260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87971199107220) (lf 12215148598) (lf 87971199107220) (lf 87971199107220)) (node (lf 66524279136281) (lf 131948912050220) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 860290894061338662) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 738671706507608084) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 11806208975238779568160) (lf 9150422830154240180278) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960527) (lf 122608834773062) (lf 7449960527) (lf 7449960527)) (node (lf 3277107) (lf 7305676355290286866468) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3260777) (lf 891806189405798442) (lf 13624369291)) (node (lf 59926403915789) (lf 6715425574329711493144) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482323) (lf 8855446079352376918102) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 1062940778772611080) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 89620398571544) (lf 129749620555832) (lf 29138736029715)) (node (lf 64325255864357) (lf 819740898383806492) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304989) (lf 860277698713649172) (lf 15101304989) (lf 15101304989)) (node (lf 139104127525053) (lf 747674507715854348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111123) (lf 1335360) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 1135026961187029036) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642343) (lf 105014769418282) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 9002776801278559600660) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 810727102059282448) (lf 6510092321) (lf 6510092321)) (node (lf 117661570228358) (lf 138550679928886) (lf 117661570228358) (lf 117661570228358)) (node (lf 8657969257) (lf 115461539430482) (lf 8657969257) (lf 8657969257)) (node (lf 3473723) (lf 9002812838871671652388) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 8707809048879858073636) (lf 155659)) (node (lf 10773348923200854310916) (lf 117657408552976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663117) (lf 14362001472) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 1099005865245966440) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3252619) (lf 8560280135584721895466) (lf 3154255887)) (node (lf 131403384971407) (lf 102264782405656) (lf 131403384971407) (lf 131403384971407)) (node (lf 999917328870719638) (lf 122607492284424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461544) (lf 127550328602632) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 8707908141265799938108) (lf 1237015)) (node (lf 1098981675319574676) (lf 8043708243428550230044) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332555800609) (lf 860278799299035172) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056431) (lf 846753699786588172) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 981897979403911246) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 8043744282121173909550) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 1044957721042681906) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 846758099712180244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 9002776811174164250662) (lf 1006706695)) (node (lf 127005875364007) (lf 9150666003643397701648) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 1135043453861691456) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 738671705165299720) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 9002920932959310135346) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 138548666662936) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 129757338238984) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 1062970465587003400) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301653) (lf 11677491246) (lf 9003074085033454960744) (lf 31337759301653)) (node (lf 100617327796375) (lf 837769590141796396) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 1044940127917113380) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 990868890010189836) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 6641512492847125954576) (lf 221199) (lf 221199)) (node (lf 138551150198964) (lf 117659824472116) (lf 138551150198964) (lf 138551150198964)) (node (lf 13429788191944845590572) (lf 129755190755384) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162411) (lf 9003001981259928535060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188963496839159814) (lf 3440993) (lf 990883183661350950) (lf 1188963496839159814)) (node (lf 1053944579064422562) (lf 83567179038744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 131956428636256) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 891802890870751240) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 89619861864464) (lf 990900775847247928) (lf 3422773267)) (node (lf 31339638579221) (lf 10469343260) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101305051) (lf 1004411577950584844) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245757) (lf 6567779557548658819084) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10738671764) (lf 1116992774085738550) (lf 10738671764) (lf 10738671764)) (node (lf 66524816023577) (lf 14362001452) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 8707601874500905631764) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 963870381587300406) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194347) (lf 1062958376529264710) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 8560054952304818077732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 15944059559947) (lf 3195245) (lf 1062942977796014122) (lf 15944059559947)) (node (lf 11068532865973856059404) (lf 7896017195049270280216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443400341) (lf 9298167939321234718810) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 93464394285064) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 981874339165716504) (lf 1098999263142838328) (lf 10182728842672787832836)) (node (lf 64325524299797) (lf 9297978754052024352796) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072797) (lf 1004396185324437524) (lf 2072797) (lf 2072797)) (node (lf 9445872513899808129212) (lf 8707610877302113878028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 123156241842240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 1117024657037197356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1621357445551800420) (lf 891817740988891178) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293453) (lf 801722103438393364) (lf 3293453) (lf 3293453))) (node (node (lf 10805780625) (lf 8043591143241168617488) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 9298276005921082507318) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 1062964973599031378) (lf 16175194345) (lf 16175194345)) (node (lf 3375425) (lf 90165859516452) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1098968476817227812) (lf 1335431)) (node (lf 1368103) (lf 136349106503696) (lf 1368103) (lf 1368103)) (node (lf 1941725) (lf 16643981376) (lf 1941725) (lf 1941725)) (node (lf 9224480056519836713138) (lf 666609712007053320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 3187075) (lf 846774590507515954) (lf 3154239495)) (node (lf 16174669969) (lf 927825091357048856) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769431) (lf 122608163454984) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 945859281344233480) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 10939269164) (lf 945864779305205830) (lf 10268893331)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 105014366765092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 990868890009927692) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 1135020366734786638) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 8855256909476329340980) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250155) (lf 105015977410616) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 9002857866071852417044) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 846767993437749286) (lf 4765048839)) (node (lf 1908903) (lf 6715317487938654404632) (lf 1908903) (lf 1908903)) (node (lf 1071978770998018190) (lf 131955220676686) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662517) (lf 81367618715656) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957193) (lf 102265520676922) (lf 8707908135768241799218) (lf 1140957193)) (node (lf 102816619585683) (lf 9150548914451132366872) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 860277698176778252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 1099008059235991560) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 927840490224205876) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 1135007169977434156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 133056612319394) (lf 1098983323445657636) (lf 133056612319394) (lf 133056612319394)) (node (lf 17249050873) (lf 8560280119092047478796) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 83572547584016) (lf 1319067) (lf 1319067)) (node (lf 138551150149788) (lf 136351522422836) (lf 138551150149788) (lf 138551150149788)) (node (lf 16980484331) (lf 1004418178241675324) (lf 16980484331) (lf 16980484331)) (node (lf 3522861) (lf 6272640672762163413028) (lf 3522861) (lf 3522861)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 8707908129171172032550) (lf 5033271307)) (node (lf 33538124898341) (lf 1008889885857513496) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 138554572243056) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1098968476816801800) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 1044946171204288568) (lf 12013707411)) (node (lf 64325524299827) (lf 1134992876326191132) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810651) (lf 105012756414476) (lf 1810651) (lf 1810651)) (node (lf 141304224719085) (lf 7748371178268217606156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 927843788759089210) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 16643981356) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 1004423674323501094) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 747678907909849108) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 9664036880) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1116992771199598646) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 111063492919370) (lf 16040943791) (lf 16040943791)) (node (lf 3178809) (lf 6936777502612443775012) (lf 3178809) (lf 3178809)))) (node (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 846770194340085802) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 9150395792063801491480) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007189) (lf 9298276037806919712880) (lf 2007189) (lf 2007189)) (node (lf 113643749955258445950943288) (lf 846774590507466760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331460) (lf 1134996726496591896) (lf 8560181066288524214332) (lf 10182836931263069331460)) (node (lf 103915996995749) (lf 10469507100) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 6936741460621285212172) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 13825761358) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 819750793988456494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803303) (lf 122606955724842) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 846758097833099284) (lf 3457297) (lf 3457297))) (node (node (lf 1335331) (lf 819734301314039824) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 113262180548666) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837160) (lf 122610311200856) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3506497) (lf 1098968476816965668) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 8117414159328276348964) (lf 90117)) (node (lf 1351843) (lf 9664200720) (lf 1351843) (lf 1351843)) (node (lf 14698504331) (lf 138550948364346) (lf 14698504331) (lf 14698504331)) (node (lf 8255332403) (lf 134153237332056) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997286160605188) (lf 3482023) (lf 8707755008982864412714) (lf 9887652997286160605188)) (node (lf 11745452199) (lf 7600878297068635340824) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 122605478772744) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 1098976173398310920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 89620667170844) (lf 990895278289256508) (lf 10537312403)) (node (lf 134702322573461) (lf 113260167282716) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843423) (lf 122605479329812) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 8707628891700623392780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 113261375242286) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 1062972119015325738) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 990873288056438804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3227987) (lf 9003056033251550101540) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150512881256066826256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1008926169741606976) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 76969572139016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 3441021) (lf 1062947375842525234) (lf 11745239183)) (node (lf 32439284424723) (lf 1134990677303099416) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248956297240) (lf 12818513928) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599019) (lf 1098981670956531720) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 119857706909740) (lf 1044956066809086040) (lf 14429642899)) (node (lf 30239992635415) (lf 11677319212) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 1004413778584485924) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 8117414146134136815628) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 1080987066810892384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792478765) (lf 122609640030264) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227941) (lf 8707773011286746021908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 1062940778772758566) (lf 13355901063)) (node (lf 90067113590792198824411146) (lf 8264843990133075312664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096273) (lf 131955757547606) (lf 7584096273) (lf 7584096273)) (node (lf 1135043461982863540) (lf 1044916484389896200) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 87970662170764) (lf 734170311808974864) (lf 945859281344233528) (lf 87970662170764)) (node (lf 8929061901273753084066) (lf 9298167903037351002136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 765688908842614796) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 666609714423037964) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210772) (lf 1135006070465912884) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136309) (lf 524332) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693605) (lf 1004400584578973734) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 9003074034455920082956) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 9297843639466133225488) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 8855446060660679245876) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 909835989198389318) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 6567806592340562624548) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624254603) (lf 3178857) (lf 8707664936990316838954) (lf 13624254603)) (node (lf 59926403964941) (lf 783709902341521432) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 9150666037728258162766) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 909818389160312840) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116982327450206224) (lf 1062964968028782648) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 98966515908636) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766813) (lf 1062954524816015372) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 9002749775282748817420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 1116994973108994106) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 1008923970718318636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 765693306419363860) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 95667175669776) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 123157516910646) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 1062960575552520266) (lf 1974385) (lf 1974385)) (node (lf 3359035) (lf 8117369123332002562084) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 8707755005684329529380) (lf 90119)) (node (lf 1351717) (lf 1116971880478670864) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 9150666026733141884986) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443662547) (lf 1099000919389798492) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 3277173) (lf 1044928579018358826) (lf 10537279629)) (node (lf 16040452263) (lf 9150404799263056248856) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164807) (lf 105014500835336) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477940) (lf 115454224302088) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12147957909) (lf 1008895937198424092) (lf 8560280145480326545468) (lf 12147957909)) (node (lf 134702322458773) (lf 131951865233436) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 1062972117538930708) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 8560090967907697573900) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 16107044931) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 136351119769646) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 105015306551346) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 7305757411287486660628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 6936741474914936373286) (lf 2483134469)) (node (lf 15503581351) (lf 9150548910053085855760) (lf 15503581351) (lf 15503581351)) (node (lf 61028197556295) (lf 1135030259721961536) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798452) (lf 1044912086343319560) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 3383707) (lf 8707709977384637136946) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 123155503644696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 127556167467016) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 120952453791752) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 138549404860460) (lf 1099008059235991640) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 12080021548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 122606553071652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 8707754992490189996044) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 1135043456478969976) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 1116991671687970868) (lf 139100906021021) (lf 139100906021021)) (node (lf 110016824881924623630630956) (lf 122610311200824) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162407) (lf 1062930883168370708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 8707709970787567370278) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 810731499300421656) (lf 129205167055019) (lf 129205167055019)) (node (lf 184725470445584) (lf 131956025983066) (lf 184725470445584) (lf 184725470445584)) (node (lf 8121147479) (lf 801730896981164040) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 1062952873400696888) (lf 3422724115)) (node (lf 1482805) (lf 819740897712635932) (lf 1482805) (lf 1482805)) (node (lf 1567320846489067610) (lf 122604942196748) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852565098911132447113276) (lf 8707529812508821061644) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971199107220) (lf 927841589735833654) (lf 87971199107220) (lf 87971199107220)) (node (lf 35737953542169) (lf 136347495432236) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986815079) (lf 1004411579695415334) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 7600761199080276983824) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 9297996782744185028662) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960495) (lf 1004423676470984774) (lf 7449960495) (lf 7449960495)) (node (lf 3309875) (lf 7748398213060121411620) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624500363) (lf 3309929) (lf 93464394399786) (lf 13624500363)) (node (lf 59927477723149) (lf 810731500105793560) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832787605) (lf 9298167937122211463254) (lf 14832787605) (lf 14832787605)) (node (lf 66528440393833) (lf 1098969576328445960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496389) (lf 837759151089598488) (lf 134148203937848) (lf 15944596496389)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980386013) (lf 1004392886789505044) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 6936723446222775697420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 548928) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 1080987063388209196) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642341) (lf 93464864161834) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 801722101290909716) (lf 3178765) (lf 3178765))) (node (node (lf 10805813401) (lf 98965710602256) (lf 10805813401) (lf 10805813401)) (node (lf 126457663250566) (lf 9150512902146787754038) (lf 126457663250566) (lf 126457663250566)) (node (lf 13577380161132323242088) (lf 122609640079442) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506491) (lf 846766893926121508) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 9002956954059747770404) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 119856431841296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906611403) (lf 14630469696) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3424633) (lf 8707854088174666743850) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 9150422813661565763608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 12818251784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 129749620293640) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 98966985670700) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 1098977826827436180) (lf 8265069172313467502620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 106390194929471084095537184) (lf 1004393987374891044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 891789696731381772) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977645) (lf 9150666020136072118318) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 8117414150532183326740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 801731996895559718) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 9298275985030361579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 117661569302606) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 747678904554258440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 3539327) (lf 9002956961756329164850) (lf 1187857)) (node (lf 133602945179827) (lf 7896134288639582126104) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 134155384815624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1098999263142838280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945346069) (lf 837768497676632116) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 100059853537324) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1044957720103157796) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1044912086343942156) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 6715299469142098378768) (lf 188431) (lf 188431)) (node (lf 1135011022429913244) (lf 119858847760436) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13429788193594314358828) (lf 129757338239032) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375405) (lf 8707908119275567382548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188963496839159812) (lf 3473761) (lf 1062940778773020710) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 10200907800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026183699) (lf 136354475212896) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 90165859352584) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 9663963152) (lf 1062958370958917688) (lf 5570453523)) (node (lf 64325255864371) (lf 981870486713892892) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101305051) (lf 909832137485139980) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180253) (lf 738667308461096972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616408) (lf 14630469676) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16040927463) (lf 1004418176765280294) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 9002749779680795328532) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 810727101253910544) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 981884780365217846) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 1062972120894373958) (lf 16175194343) (lf 16175194343)) (node (lf 3473719) (lf 8707628904894762926116) (lf 3473719) (lf 3473719)))) (node (node (node (lf 24740957888523) (lf 3244397) (lf 1098971775351849002) (lf 24740957888523)) (node (lf 11068532865973856010252) (lf 8043591147639215128600) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 2007261) (lf 9298276025712291807322) (lf 2007261) (lf 2007261)) (node (lf 66528306077753) (lf 1062942977795899400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331474) (lf 1008895936929988632) (lf 1062977062656868408) (lf 10182836931263069331474)) (node (lf 64324987297813) (lf 102265050841116) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810589) (lf 1004400583371014164) (lf 1810589) (lf 1810589)) (node (lf 9335178535360133824700) (lf 9002758782482003574796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 131952334995520) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1135043453861691436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621361843598311524) (lf 1004411579963850794) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326221) (lf 8560090972305744085012) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 8264952072126085890064) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 12482773050) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177961) (lf 1062972121699680338) (lf 16175177961) (lf 16175177961)) (node (lf 3408193) (lf 990882084149461028) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 8560280132286187012132) (lf 1204363)) (node (lf 30239724199943) (lf 138548129792016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810573) (lf 16912449600) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 738667307118723080) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 3219847) (lf 891810587452309554) (lf 5301723143)) (node (lf 1974417) (lf 981868287690801176) (lf 1974417) (lf 1974417)) (node (lf 53332287348761) (lf 108864469516296) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 103359999082504) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 4496818220) (lf 990900775847395398) (lf 10268893319)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 122606552809508) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 1044912086343680012) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 1080981569252753494) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 9150404814656219037748) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772246187) (lf 122608163455032) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 891794095985967124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3359067) (lf 945847186716295206) (lf 79187223900077411688054791)) (node (lf 1908901) (lf 702645109048705048) (lf 1908901) (lf 1908901)) (node (lf 8781650092016033906830) (lf 136353267253326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 846758097832804360) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731785) (lf 119857706909763) (lf 9003056040948131495986) (lf 2214731785)) (node (lf 133603213631667) (lf 8265123213309972791320) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1004392886252634124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 6051198665889813790732) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48932092846101) (lf 981883685752750132) (lf 48932092846101) (lf 48932092846101)) (node (lf 1107989974220062870) (lf 102258876825644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 1099000915631702052) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 8707854071681992327180) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 8043465042451602014224) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 138550545711156) (lf 532543) (lf 532543)) (node (lf 16980517101) (lf 105015977639996) (lf 16980517101) (lf 16980517101)) (node (lf 3359023) (lf 6567788577942053109796) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 9003074048749571244070) (lf 5033517067)) (node (lf 24741897609229) (lf 1080947480969183256) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 138555109113976) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 765703198936973320) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 1062960569982206008) (lf 14161191059)) (node (lf 29140480991253) (lf 95667980976156) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 122604942458892) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719037) (lf 738667310608580620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959644171) (lf 963872585778118714) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487979) (lf 16912449580) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 1044940128051331110) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8707610881700160389140) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 927820693310373904) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 1135007169977516086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 122609103208522) (lf 16040911055) (lf 16040911055)) (node (lf 3211577) (lf 7305712384087305895972) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9887580933094851559428) (lf 3285391) (lf 8117414162626811232298) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 9297969744653746339864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134155184259220) (lf 122606687084582) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950812216) (lf 945853783786012680) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657363) (lf 89620667007004) (lf 8707755018878469062716) (lf 86321931657363)) (node (lf 103915996995733) (lf 981870486714056732) (lf 103915996995733) (lf 103915996995733)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 7305676342096147333132) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 13825065027) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145191) (lf 990896932791222314) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 891794094777892884) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 119859250413626) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 127556167467096) (lf 1990771) (lf 1990771)) (node (lf 3522881) (lf 7305757420083579682852) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8560136017098110894116) (lf 155653)) (node (lf 1368227) (lf 927820693310537744) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 9150512904345811009594) (lf 15772246155) (lf 15772246155)) (node (lf 7718199347) (lf 134155384815704) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 3539313) (lf 9002902914162754109482) (lf 86321394720907)) (node (lf 11745452175) (lf 8043600154838469885976) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 105014366601224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283625) (lf 103358120001544) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925139) (lf 10940022812) (lf 1044938474623008828) (lf 12147925139)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827035) (lf 1004423673115541524) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 9002776796880513089548) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 15033172035) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 119858445107246) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 122607492333618) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 1044916484390191124) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 9003074047650059616292) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 9298086833846011674640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 1135026961187029056) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389300) (lf 846753699786227720) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 3473789) (lf 1098976173398360114) (lf 13892722831)) (node (lf 63225878470707) (lf 113259898847256) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 14965997576) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 108857557303304) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 123156241842220) (lf 1062970465587003480) (lf 12282159239)) (node (lf 65424633258023) (lf 819754091852234796) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 945860936114782244) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8560136003903971360780) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 1117015863829921888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 12080119860) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930605) (lf 12818513976) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260709) (lf 9002920916466635718676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 1098969576328593446) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 8855139800492854706200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470445646) (lf 136353804124246) (lf 184725470445646) (lf 184725470445646)) (node (lf 2023543) (lf 1062930883167813640) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 684626312694005776) (lf 103359999082552) (lf 1204243)) (node (lf 8929043885775664726162) (lf 9150666008041444212760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 1004396184787566604) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 6936642381429482881036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210760) (lf 837769597188259894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558553) (lf 113254932676652) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 105014500982822) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344281824) (lf 6272631656766815633428) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1269903) (lf 6641530507245635469328) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 9298167918430513791028) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 765702100364902436) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 33538124849165) (lf 95667712540696) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954113170) (lf 9298276019115222040654) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577650871) (lf 91265370996744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 120952453791800) (lf 1220629)) (node (lf 64325524332597) (lf 9297969746852769595420) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843421) (lf 1062972117002059788) (lf 1843421) (lf 1843421)) (node (lf 139104664527037) (lf 6272640659568023879692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 1117010363385823276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260681) (lf 8117333085738890510356) (lf 3260681) (lf 3260681))) (node (node (lf 4362346513) (lf 9150368766067990708240) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 131953610063926) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211049) (lf 1062972121162809418) (lf 7584211049) (lf 7584211049)) (node (lf 3391803) (lf 8560090981101837107236) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 9002920925262728740900) (lf 155655)) (node (lf 10773132750418740527108) (lf 1134986279256588304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1810635) (lf 9298276008120105762874) (lf 1810635) (lf 1810635)) (node (lf 16443662515) (lf 1062977068226936936) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571798154) (lf 3309941) (lf 1062942977796276266) (lf 85771571798154)) (node (lf 96218744414351) (lf 9297978751853001097240) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 122606686879752) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437736) (lf 5906038792) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12147990677) (lf 1080953531236483100) (lf 8707854098070271393852) (lf 12147990677)) (node (lf 846776247694688404) (lf 136349911810076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321753) (lf 1098983322371915796) (lf 6510321753) (lf 6510321753)) (node (lf 2105535) (lf 8707664920497642422284) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 16644333688) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 138550143057966) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846266603) (lf 122607492595762) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 7453331363877431509012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 765703202024013862) (lf 2483200005)) (node (lf 12282290311) (lf 9150566924451595370512) (lf 12282290311) (lf 12282290311)) (node (lf 43435743043599) (lf 1117024657037197376) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 1062926485121237000) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 3408255) (lf 9002857882564526833714) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 131951596797976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398212635) (lf 127558314950664) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 127550328864776) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 11677319203) (lf 8707908158857985982556) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 1008905279020367916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 990896932388569124) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 945832893468000268) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 684626311150501904) (lf 270351) (lf 270351)) (node (lf 139100905971869) (lf 1135006070465888308) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429734148749317144620) (lf 127556167467064) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211559) (lf 1098959680724205588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3375457) (lf 9002857875967457067046) (lf 1188959098322862084)) (node (lf 129204361715851) (lf 819738698689380376) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 90163711868936) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 1098981670956531768) (lf 5570207763)) (node (lf 33538930286643) (lf 837755296490553372) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567305453124927516) (lf 1004406080392364044) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792886373586534460) (lf 9002677717688710758412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268885140) (lf 981884785264377910) (lf 10268885140) (lf 10268885140)) (node (lf 66524816023605) (lf 138546787123244) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 909832139229970470) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 738671708655091732) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 8264843985735028801552) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 12214337590) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927727) (lf 1044943978019749958) (lf 7449927727) (lf 7449927727)) (node (lf 3424565) (lf 765702102512386084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7453250302387237781643) (lf 3342697) (lf 990885382684344362) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 98966247473176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 2007251) (lf 8855446081551400173658) (lf 2007251) (lf 2007251)) (node (lf 66528440295513) (lf 93462246801416) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29139004497941) (lf 89620398735384) (lf 1044956066809086008) (lf 29139004497941)) (node (lf 33538661720085) (lf 8264961085922410414108) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101304989) (lf 860278798225293332) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131196) (lf 747674509863337996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 113260637044800) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 1117015860944044076) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860044900) (lf 122606955462698) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195149) (lf 6936777493816350752788) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 7600869285471334072336) (lf 10805813393) (lf 10805813393)) (node (lf 126458200121478) (lf 9150593966940080570422) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192107241) (lf 1004423677276291154) (lf 132507192107241) (lf 132507192107241)) (node (lf 3522875) (lf 891802890870915108) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 990882084149723172) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 123154966773776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832722061) (lf 15033172032) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 3449251) (lf 8707908131370195288106) (lf 3154239499)) (node (lf 1433745) (lf 9297996766251510611992) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 14965735432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615731) (lf 134148203675656) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 100066497314860) (lf 9003074060844199149628) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 8855364982673246896156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589668572) (lf 860280998322323492) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056383) (lf 909804095509299212) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 1080977171206242382) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 819754092523339828) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943787) (lf 1098976173398679602) (lf 16040943787) (lf 16040943787)) (node (lf 3408159) (lf 8560136008302017871892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 8707664934791293583398) (lf 2617319431)) (node (lf 1368229) (lf 702645107706527768) (lf 1368229) (lf 1368229)) (node (lf 999912930287337614) (lf 119860592590926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 765693303332175880) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 89619861889040) (lf 1098976173398622258) (lf 1140973581)) (node (lf 102816485367955) (lf 9150512885654113337368) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357895706) (lf 860268902083624972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1062977062656868360) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 98966985769012) (lf 48929945346057) (lf 48929945346057)) (node (lf 855784546461073558) (lf 12214255660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925283) (lf 1062954526426628132) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 1062926485121859596) (lf 8657969217) (lf 8657969217))) (node (node (lf 516111) (lf 6862873421732043227152) (lf 516111) (lf 516111)) (node (lf 138551150198940) (lf 123157382692916) (lf 138551150198940) (lf 138551150198940)) (node (lf 139104396091627) (lf 134153237332024) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391789) (lf 9003056024455457079316) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3490145) (lf 1098969576328855590) (lf 1138699)) (node (lf 1053944578863022218) (lf 927825091356885016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 138553498501216) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 990882084149297160) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 10939924496) (lf 111056580591672) (lf 10134659219)) (node (lf 33538661834789) (lf 1008892084880769052) (lf 33538661834789) (lf 33538661834789)) (node (lf 139103322218715) (lf 1004413776973873164) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 6936714439023520940044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959660571) (lf 102265520652346) (lf 3959660571) (lf 3959660571)) (node (lf 11511308765289750364184) (lf 15033172012) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577798375) (lf 122606687289382) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 747678905762365460) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 819734300642869264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 1008906378532094006) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 1099000917913403462) (lf 16175194319) (lf 16175194319)) (node (lf 3506487) (lf 9002776810074652622884) (lf 3506487) (lf 3506487)))) (node (node (node (lf 24740957921293) (lf 3260781) (lf 7453331375972059414570) (lf 24740957921293)) (node (lf 1433647) (lf 8264952076524132401176) (lf 1433647) (lf 1433647)) (node (lf 1810581) (lf 9150666047623862812768) (lf 1810581) (lf 1810581)) (node (lf 66528305946681) (lf 1098971775351734280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836929063844724740) (lf 1080953530968047640) (lf 1099005860212703288) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 9150422815860589019164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980353181) (lf 105013293023252) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 6567806579146423091212) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 33537050976269) (lf 136350381572160) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 98967723868206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1621361844068098150) (lf 909832139498405930) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375377) (lf 8707664924895688933396) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 8855247882485865283600) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 981886979388473402) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17248952557) (lf 1099000918718709842) (lf 17248952557) (lf 17248952557)) (node (lf 3440961) (lf 1044925280483213348) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 8707854084876131860516) (lf 1335435)) (node (lf 56628540203047) (lf 7896134284241535614992) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941645) (lf 1008919572671742016) (lf 1941645) (lf 1941645)) (node (lf 68727597867123) (lf 747674506507681800) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 3375485) (lf 97862440910898) (lf 5301985295)) (node (lf 16107552912) (lf 1008889885857677336) (lf 16107552912) (lf 16107552912)) (node (lf 66526426882073) (lf 122608834625544) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255266875) (lf 990895278289027080) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282175639) (lf 1335340) (lf 990902974870650954) (lf 12282175639)) (node (lf 31339772796951) (lf 9150666010240467468316) (lf 31339772796951) (lf 31339772796951)) (node (lf 140752589668512) (lf 891817740586237988) (lf 140752589668512) (lf 140752589668512)) (node (lf 1958111) (lf 1062926485121597452) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 1008926174237950042) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 9297978767246163886132) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224444023324234301610) (lf 122608834625592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 9002902902068126203924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 91265371144230) (lf 11208351879)) (node (lf 15570616484) (lf 85772107743256) (lf 15570616484) (lf 15570616484)) (node (lf 7584096335) (lf 138552290541646) (lf 7584096335) (lf 7584096335)) (node (lf 139104933028021) (lf 891794094777597960) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 123156241842243) (lf 9003074055346641010738) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 9150566928849641881624) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 860278797688422412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 6124985642184786214924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338296188937) (lf 1008905283517022260) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653868811560468630) (lf 12482723884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 860280998456541222) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 9003001976861882023948) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 8264825971336519286800) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 8265069185507607035956) (lf 516155) (lf 516155)) (node (lf 138554573168874) (lf 1004423675799896124) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408175) (lf 747687701855387684) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3195235) (lf 801734195918815274) (lf 9597722763)) (node (lf 59926403964965) (lf 1116976278525018136) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 8265105228598277226574) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 801731996492808200) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 115454627168312) (lf 12013723795)) (node (lf 64324987412517) (lf 9297942725255005323292) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832853149) (lf 1004423672578670604) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 8117306059743079727116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107389979) (lf 981886984287633466) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 1008919572671741996) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015)) (node (lf 3522823) (lf 9002758786880050085908) (lf 3522823) (lf 3522823))) (node (node (lf 6509830173) (lf 1008885487811002384) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 113261912113206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023)) (node (lf 3277113) (lf 7453286336677250744356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9887652990688889487364) (lf 3375473) (lf 8560136020396645777450) (lf 9887652990688889487364)) (node (lf 11142328850567594852390) (lf 6863008534118911098904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 105012755791880) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 990889780730806280) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 8560199080687033729084) (lf 99516071190675)) (node (lf 134702859460787) (lf 1008892084880932892) (lf 134702859460787) (lf 134702859460787)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 765688908372852748) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 14362632278) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 16712016103) (lf 1004423674591936554) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 909808493555810324) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 123157785346106) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 127558314950744) (lf 7852679251) (lf 7852679251)) (node (lf 3547567) (lf 7453331372673524531236) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8707709969688055742500) (lf 286725)) (node (lf 1400995) (lf 1008885487811166224) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9298140900131284402234) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 3178869) (lf 9002920928561263624234) (lf 9731940491)) (node (lf 16040452267) (lf 8264961083723387158552) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 122606552645640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 108856349229064) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99516339658901) (lf 927831143905607708) (lf 1062952873400926268) (lf 99516339658901)) (node (lf 134702859460773) (lf 119857237147676) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827031) (lf 1044957719029415956) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 801717703244398604) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 16107044899) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 123156980039726) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315742763) (lf 1004411580500721714) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 1062930883168108564) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 6567806593440074252326) (lf 2483101701)) (node (lf 12282355879) (lf 8265105194513416765456) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 1080987063388209216) (lf 7449731147) (lf 7449731147)) (node (lf 13724936103172250681396) (lf 76971719622664) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 3539325) (lf 8117414167024857743410) (lf 11745222795)) (node (lf 63225610002451) (lf 117657945423896) (lf 63225610002451) (lf 63225610002451)) (node (lf 51133398278219) (lf 120959097602056) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1098989367538040840) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 131952334995500) (lf 1098999263142838360) (lf 14429642887)) (node (lf 65424633159703) (lf 837768490630152236) (lf 65424633159703) (lf 65424633159703)) (node (lf 942183) (lf 1004418176631062564) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8707709956493916209164) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399665309) (lf 1008905279020466228) (lf 103916399665309) (lf 103916399665309)) (node (lf 68726792429613) (lf 14965997624) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309861) (lf 990873288056700948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751956615) (lf 3293533) (lf 8117414160427787976742) (lf 891803995751956615)) (node (lf 90068884532266470469812234) (lf 9150287705672744402968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 184724396556304) (lf 138552827412566) (lf 184724396556304) (lf 184724396556304)) (node (lf 8121147507) (lf 1098959680723648520) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 734172510832263184) (lf 990895278289027128) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 9298275989428408090648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 1004400582834143244) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 666609716570521612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87971199107220) (lf 100066497396790) (lf 87971199107220) (lf 87971199107220)) (node (lf 66524816023607) (lf 123151745286188) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892455) (lf 122606687027238) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 6567779561946705330196) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 702640711002193936) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 837769590544482358) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 6936741473815424745508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476885643) (lf 3228009) (lf 846770192461004842) (lf 11476885643)) (node (lf 59927477723173) (lf 9150368770466037219352) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810643) (lf 9150566962934502342742) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 1044926379994693640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944596496403) (lf 734172511369134104) (lf 127550328864824) (lf 15944596496403)) (node (lf 31339638464533) (lf 6863008536317934354460) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980386013) (lf 1099000914021089292) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 6567788564747913576460) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 524323) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 1008926169741606956) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 801734198536060970) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 8707628896098669903892) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 6715425569931664982032) (lf 6509830161) (lf 6509830161)) (node (lf 126458200178887) (lf 136351656640566) (lf 126458200178887) (lf 126458200178887)) (node (lf 7584194665) (lf 1099000918181838922) (lf 7584194665) (lf 7584194665)) (node (lf 3440955) (lf 8707664933691781955620) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 945846087607533604) (lf 548871)) (node (lf 10773348927599370608674) (lf 113259361976336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1941707) (lf 13825065024) (lf 1941707) (lf 1941707)) (node (lf 16577880275) (lf 1062977070374420584) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3342709) (lf 1098971775352111146) (lf 1171471)) (node (lf 131403384971431) (lf 837753097870065688) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 105014769303560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477928) (lf 120952453529608) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 810733705035423890) (lf 1116982328255512604) (lf 9003002003250161090620) (lf 810733705035423890)) (node (lf 1098981675319574692) (lf 138548935098396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 70925010313305) (lf 1099000914557960212) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056439) (lf 9002812825677532119052) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860077) (lf 9150512897748741242926) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726091) (lf 1004423675128807474) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 7748479269057321205780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3539287) (lf 8707628905994274553894) (lf 1105927)) (node (lf 15503646887) (lf 9150593946049359642640) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644899552838074382) (lf 1135039055815114816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 1098955282677071880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 3441023) (lf 9002902918560800620594) (lf 13892968591)) (node (lf 102816619602099) (lf 136349643374616) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961290) (lf 129755190755336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 129749620555784) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 11678277678) (lf 9003074078436385194076) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 1135006070465789996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990887) (lf 1004423674189283364) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 8560235083095773691916) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 6420151563962208682000) (lf 221207) (lf 221207)) (node (lf 103916332548252) (lf 113261777895476) (lf 103916332548252) (lf 103916332548252)) (node (lf 13429788193594314407980) (lf 127558314950712) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309863) (lf 8707854076080038838292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3408225) (lf 891803991590617126) (lf 1188963496369373188)) (node (lf 837765199679471754) (lf 837753097467297816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 138553095848026) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 846766893925957640) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 108857557303352) (lf 3422740499)) (node (lf 31339638579237) (lf 85766202294300) (lf 31339638579237) (lf 31339638579237)) (node (lf 1567320846489067548) (lf 891817738975625228) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067245805) (lf 6272631652368769122316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10738671766) (lf 1008906383028650038) (lf 10738671766) (lf 10738671766)) (node (lf 66524279119897) (lf 13825065004) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8117306064141126238228) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 8855139796094808195088) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 927841584031465526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449731119) (lf 1044957722384859206) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 8117333094534983532580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3178861) (lf 1044928579018096682) (lf 1155085)) (node (lf 11068532865973856059428) (lf 7600869289869380583448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728661) (lf 9150593986731289870426) (lf 1728661) (lf 1728661)) (node (lf 66528440295481) (lf 846770192460890120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83417800140907063963435012) (lf 10939990040) (lf 1062970465587003448) (lf 83417800140907063963435012)) (node (lf 64325524299813) (lf 9150404801462079504412) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218653) (lf 1004393986301149204) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8560036924712169029644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 119857706909760) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 1135030259721961516) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196226605860044900) (lf 846770194809847850) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 7896017190651223769104) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 9150666024534118629430) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194349) (lf 1044957723190165586) (lf 16175194349) (lf 16175194349)) (node (lf 3350935) (lf 909817289648832548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1062939679261392932) (lf 1204359)) (node (lf 12080947362) (lf 131951059927056) (lf 12080947362) (lf 12080947362)) (node (lf 15906463885) (lf 16107044928) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 1099008066416705644) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 3539321) (lf 9003074050948594499626) (lf 5301723147)) (node (lf 1974447) (lf 10201071640) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 105015977410568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 909830483788398600) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 102265520603180) (lf 909835982286176326) (lf 5838921751)) (node (lf 1098981675319459988) (lf 9298140883638609985564) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709958095008) (lf 1004396186398179364) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023663) (lf 76971719983116) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 1117005968225271886) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 100067638165556) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 8707709960891962720276) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 9002812839971183280166) (lf 4764803079)) (node (lf 15637733541) (lf 6641530511643681980440) (lf 15637733541) (lf 15637733541)) (node (lf 1071978770998050958) (lf 123159127523406) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 801722100888010760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973577) (lf 89620667195420) (lf 9003001997752602951730) (lf 1140973577)) (node (lf 133603213615283) (lf 9298086838244058185752) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 1004384090159480844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1099005860212703240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 1116992771199516716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990819) (lf 1062972118612672548) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 1098955282677694476) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 684626312492679184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429913244) (lf 131953475846196) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16175177963) (lf 134155384815672) (lf 16175177963) (lf 16175177963)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 8707854085975643488294) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 963853888912719896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 136355548954736) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 1062939679260966920) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 9664225296) (lf 990902974870536248) (lf 10403094675)) (node (lf 33538661834773) (lf 1116978477548273692) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890977949) (lf 1004418175020449804) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 7305649320498383061004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 11511308769138242387992) (lf 16107044908) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15638257863) (lf 990896932522786854) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 6936723450620822208532) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 79169132527632) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 1080963973643763766) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823)) (node (lf 3522871) (lf 801730897383931940) (lf 3522871) (lf 3522871)))) (node (node (node (lf 24740957888517) (lf 3309933) (lf 7748479281151949111338) (lf 24740957888517)) (node (lf 25841409253391) (lf 8855247886883911794712) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482261) (lf 9298276029010826690656) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 97860293378056) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931262867980292) (lf 1116982327987077144) (lf 1099008059235991608) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 9297996768450533867548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353181) (lf 122605479067668) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 765688906225369100) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 138549404860480) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 9297969756748374245422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621361844068098148) (lf 105014769680426) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408145) (lf 9002812830075578630164) (lf 3408145) (lf 3408145))) (node (node (lf 1008894837687255184) (lf 9297969740255699828752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12175328519691862294538) (lf 1116994970222854202) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952553) (lf 120959097602136) (lf 17248952553) (lf 17248952553)) (node (lf 3473729) (lf 1062939679261130788) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 9003001990056021557284) (lf 1335443)) (node (lf 56628540137479) (lf 8043708236831480463376) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611341) (lf 1080977167783411776) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867109) (lf 765688905285599240) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 3391869) (lf 990889780730855474) (lf 9731956875)) (node (lf 1466419) (lf 1080947480969347096) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 111063492804616) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 1044938474622779400) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 113260637044780) (lf 990907372917162066) (lf 14429659287)) (node (lf 65424767508531) (lf 9298275991627431346204) (lf 65424767508531) (lf 65424767508531)) (node (lf 843877) (lf 1004411579561197604) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1098955282677432332) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 1080983768276009050) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 837768491032854580) (lf 33538661785629) (lf 33538661785629)) (node (lf 1941613) (lf 111063492804664) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 909808494495481876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 990883183661088806) (lf 13355835527)) (node (lf 1400875) (lf 7600761203478323494936) (lf 1400875) (lf 1400875)) (node (lf 6510206993) (lf 119861129461846) (lf 6510206993) (lf 6510206993)) (node (lf 16712114357) (lf 81369766199304) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 138549404860483) (lf 891816085010481208) (lf 9731956877)) (node (lf 133603213598867) (lf 9298140881439586730008) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1004393985764278284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 6272559594774731063308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48930482233353) (lf 1080962877555081268) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558581) (lf 1116994970222805036) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258149) (lf 765703202493775910) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 8707908114877520871436) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 8855121781696298680336) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 8855364995867386429492) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 1062972120223285308) (lf 1957999) (lf 1957999)) (node (lf 3440943) (lf 6936723459416915230756) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 6936777505910978658346) (lf 10403029131)) (node (lf 33538124898317) (lf 1134990677302935576) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 8855401038958056620110) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 91263223513096) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 990907372917112888) (lf 12013756563)) (node (lf 64324987412501) (lf 6862999529118679597084) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353243) (lf 1044940126306500620) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 8560027917512914272268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 1080977167783411756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577781959) (lf 1062954526560845862) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 765693304271880212) (lf 3178761) (lf 3178761))) (node (node (lf 2214797329) (lf 1080943082922672144) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 1044946177043005514) (lf 16040714415) (lf 16040714415)) (node (lf 3309881) (lf 7748434241857140441124) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9887652997286160605194) (lf 3441009) (lf 8707709972986590625834) (lf 9887652997286160605194)) (node (lf 11142328850567594852366) (lf 819738699360550936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 122604941836296) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 1044932977064558600) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 819744752848519196) (lf 8560235109484052758588) (lf 10268876947)) (node (lf 99517816152213) (lf 1116978477548437532) (lf 99517816152213) (lf 99517816152213)) (node (lf 778327) (lf 1004418175557320724) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 8117333081340843999244) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 14631067738) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 11677466670) (lf 35738222026805) (lf 35738222026805)) (node (lf 16712081641) (lf 1044940128319766570) (lf 16712081641) (lf 16712081641)) (node (lf 3195157) (lf 945837291111645204) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 131953878499386) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 129755190755416) (lf 7852679219) (lf 7852679219)) (node (lf 3162439) (lf 7748479277853414228004) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f62c491fca3c3185c8f051a98a8646a28e3c1ef238d47361de91cca37f0f4c8df4293878e0a4a127c207049d094e103825284a3081c12844b78a0a12da21ac509086910ce28484328873142421c4337878a0cda19dc3c506750cf61e2833c86f70f0c1bd437587860dd21b9c3c306e508ce102823284ab081c12a42c184120b02162c2090589125e2838496892b141c24a44938a0e124a19ac3c506690ce61e283388593082416442c384120b0a163c209058d095e1038256891f141c24744918a0e1242920c5d5229d12fe28284be8977141425d44b98a0a12e225ec5050979145e28185168a2b140c28a451b8a06146a905c207241546462839190835308240d45197878a465a8f4c0cb055647a407b4787912a1e1a91fc1d900ea2f640d8817ca47b04240a447958f2a06da416c85710591f4644a87d0a4770a140328252a4731e0c4465237808a158c1f740ab8156029c010523589f61cdc289451989ce1462919cb71087a2d82271c6a509c61bba3c8c7fd0f21489e0f49226a4631a9c1ba522f8ba6174429c522d878a047419a4893912a224a720ce9f1c5605d47214e29a45a38a40bc817b1c3138a672081751c5148b671d8e2502ee3a72915c28304a12cfe383870f0dd52bd659f8aff15ea0e0456b522995422a4c1c08a5ca44f13ec39b851323a6452a90ec59b0a712cfe90e8b4b07062cfa1bbc3c306ed48967308e3302ea3872911c1c1039e051a910d1a103d6070c0d1521f8ac2157439042ab84020aaa90ec38d07322fda90dc6a706ed472639d91c8a433153401b8573242f013c90ac86b0ecf212c3b3521381220a02908c1ed075613dc906437987860de2907c3c30d4e0de2906c1630349482e2cd806b04a9482639286210d8d085e1018301042d29ae5358246a40f07fc02b8242975717742ec8538848f07fc02b82468a3b1d0c28e4b9b893a126c6294b95972a050409c8ec2972b3c5c09b8ec694d745943b54a6994fe29a45358b9506a22e6a535c34506922eaa534ca7f14f229a41a38a6aa40b1c3c382868ea407047c2495201837247fe0e18148a3fb07fc02d8246a3f706e40e1814ea3f3033401682f32326462c07a478390961e0a8fbc5f70be21c828fac6e50c851e163f78784a38b07bc389870523891ace296852f0d6547ce2e383c1012209fa1e7c729077607a41cd83cea3e31cac1e651ef80ae46c28f6c5410d7e16c28f5c5ff019603d415591e98f8e1df28f3d1d50e721c828f2c13901e9478e02d82448f8f22643e34151814a030a0a6c14d037605428f0c0e108c90cae1df832aa3a30eec8e842bd8042454c15e8338a3bf141c8aa802102be07528eec7f10f7722ac3dd51db837e074406151d9909e1e36450878ca3af047c0a751d58d461a8429c44378a1202bc21b51d38ff2215642b8854a3a307a41e851cf81aa00828e6c69f02ba0d8a8e5c3c30d5e47262e88720a38f140c8e2c4e90a31470e31d86ee8353185c07082c4834f069c0dc81a8a35b14ac8d685b0a38314fc10951bf8aa200e41ef51bd842246ee02687618f421a4644d87608d1b1a44383868ca3731cec37551b790e61e8a8dac2110ea31e8c3a8876f236146ce35e85b0a363008c8d7c0b900f946b6437889910b546ae35e862aa35307ec01582690429469e2c285aca34b161c13185aca3471afc2d751a183d6052a8cfc08d030e063c0ea4873912221ca8cec6bf0c55466e0f8814ea3331e9c10847558eaa222c31551978cca04a419c480b901622643cf5195819a03da8c9c54505e608528c8c6650252124a8c7c1dd036e144c3c988ab1099463607b918b8f4a1e0643d8780a31301f422085aca30f1a0c3428720a30b1a9425d518380c202322d9c5030a3916be2d985210b5d46062c285b0a2ff10442078ecaa2fb050433a89c0a2f73de41838f88a2f30c1c17c8f76a2eb14942b84007800e00148ba517780c20a0c129516b821e006c06a80c10119035606b80d503a9459e3e38899110d45862a7916b0ae61eae8b387aa886f177c21b443b8a12177c21d46f584c23f3a379c6f30e0a1bd28a4c20906064522004c009000645828bac5ff055545ce08e8146a2e3142421b515d8f5e201e42588068f6345743d8516f9132202a3ffc30b22b11d263a487fea2db08d4775516b800e00042a78222a2d31ffc8b3c89910c5459644c87b08fc32004406475b8eb61f82412c7551049458e004800110cb15341ee474d8e9a21923e4c7550f9120063a68800a2c316141fa515f9016457644c886e8f5b226c3d6515b91321eaa8acc203042d455e2a785728ef3220c3bc51558246049c0105153824a0484010515182360464010514f8a0a0fec21b41b5836a06c434d83650d9245363f188ab1139452e1dd83ce97b301d405e4a7fa2962f641a7834314fd2f668a58bd906822a828a5c34d067e0d2c545514981b2183416251478376070c0d25145837a07140d25141a1e20bbc7f9421183f6084289fc2050a5e0aec119513da27e450489e51439e123b5416e8f28a283450480482cf215944fe89f82e5059a0b847f4514185a60ba47ec513da27a44fe89f82d905de3f5a89fcff905aa429289ecfeb21320b74866513ba192179c86551398e1a1c2c89bc03d0082075289ad135226e008c0138ebaa26f44d4718802b1c3144d60128029005a386a899c1e90799) (ReplayFast.packedGroup 6 0xde2987c1550d3e13141b2930f03011f563ea832a81ff03fc010533188b2124a997c03504494cb62cc8254a6571a64364532982420cd20afc15f02060682993c2a123994c9606c82c0a64704a424a5321823e125298fc7d70e0547ce0498091171d06d612081b4a38309048f9411989e6070c08d8119238249da98ec40302da12f298dd151029d4c6600b810ea62f0fec3828709262b12f4989c1c522e14c4694d8180a61f1e3c3f5530d8fca1ef2985c3bd0fc61d641b18111053e0ce2984c1c509794c1e3a6852aa60b11648c85303a28a030a980cf2301723a7297fc1ef25914bf60f78516a5f747bc28952f983ea145a97bc39925d14bd62cd9170a5e7157c1f652f18af64752977c73d0a2949fe352927ea5db1d0c28a52eb87f6145c28a81b90e0a12f294fc253049e166c94f52e9a2960604973c78f0ff11f2630886668ea71f243a952cb82aa4b2a972c15f02c20082965c39125954b8e383833aa5c31c1c38786f0a5bf02042d892dd8ee621e296dc65d0e414b663088720a5af173c13f52d58ae64b4e3a687a0a5a31abc1bc52cf8d4a135437845198e7a1462945c39d251517361c885cca59b0554965c69b06c94b263a1851aa58f164412852c58e86471a961c72b2583452c95fc6c9257b222c3f952bb81f6008295cc24106c94ade92083fb015a02a425c846100414ad6415848689df1cf427752b382120532958c6a5255f059493f52ad83da022c0a852ab8dd21452954c73d09d61452953c74d10e14a9639e924aa5470f343c48144909b454c19d46518d6212fa2e6c69b02aa0ef4264872903ba13ec426884f0fc61e34445836506c605fc0c086c90d8e45e402b85870bfe032c2d6886f22ca1f1c3ce8245055619442e6885aa543047419c42bf8d56059c15f837aa53f05bc25e529d8f1a1e5294dc791114d4a660ae869f06c94a5e77e8269211949963dd87e324ca09fa94ac6350dd54a4e0de81cb02914a4608e833aa51f0944127920b0b6e0224210528d822a0512945c72b22954a262ab8432a50f158c1f65285838a030a941c157098e1a6425a528183de13a428b527f87f612f293ec54324f709a48d49279a36e16c293bc1eb0212068293ac3ff00d949ce1fd8436a48f21f43dd87e3248e09fa0dac69b0d9206d444e87bb04fd49c61fd926f82de1ac425e526d8e2e1252935c1db24d31cd48a5526783ea16ca932c6ff06c9498e2df827ea4c31dec3fc44ef89de492292fd14b04e649763db87f6a4b71cdc8a55259a3b2060292bc157030149560529240a4a705540c052518d4a12f2927c6f7229522163fd8884a49b07d428d524b83ea1462924c1ef0a351e263c487f8a48f06c41b2524589d20682921c1f30a3548ae2e78280a4271a6425951f98396053a8f8c5130d9247be445884ea3d7222c36451e580ca01ac8b851e3820600828e4c7570f31217e0db885ea38707ac91e51c1811200828d9c5d50bf146ae39491938992144a8c7c0e10c2e0b1a8bcc6c70a821b2215ec3c5057945de27d918ea26708048f54bd9804e46f2459c02523c922c62a091aa915f15048d948ad83b22f6228cc5030a3122ae35191c89153081491548a18782484a44fc3bb23e1226e0fd91f8913316248f1489584c647ba432c3d310c922460169192910707ec8e048578e72470a425c30522f120fe103917685530804154420d83f608321e8c3bb07a109fe1e0827e848b07fc12243f987aa0fe21efc3d307bd0cb61df832c844b07f4112422383fa088a110c1fd04410a061e0828084f70f0413d43f587aa0fd2197c3bf065d0ca61df832886c30ef41b0427d878209f2109c1fb0425083e0fd820e848707fc121421583f60852156c20105591ff61dd9132879b0eec1e643cb87760f2a1e4c3bb079111561eb845487b70f4c1ed43dd87a60f72258c4fd096112d627e84b4895f13f425747938ffa1e4a01dc7fd00751fee3fe87fa8fdb1ff43f647d78ffa1f5a3e2c7fd0f891ee63fe87b8836f215c0db478f90ae1e3a40ac85710291fbe42b883e8ef7215c3bd478990ae1e22009c7ef00251ea63f787a88ee71fbc3b947698fde1da23abc84b0ead211e4258846906f212c41b481f9096207a3b8c84b0ee1209e42588269103220c44047c191061f023dbc8830f6d1f3644a87cc90572254415488b9142227a41ec8a110791f9645087e48f6b22843da485b9156216a3acc8ab0eb120ee455883a8fc722ac3f147cf91561f3a43dc87b1115211643d8844906b21ec41a47dd90f61f72421c8911085206e448881a901f2244407476f91221dba419c89b1065206644d88188fb7226c3ed479d91321e723a3c8990e8d208644c88208e0722cc3814861915a1c0a42fc8b10e052176457870290b722a4381452b90ba14aa3cec85b0a551e6e430852a8f33217c29541b78f3606da3cbc799036d1e4e3ce81b68ebb1e5c0db47598f2606da01dc75d0075004e3ac80128eaf1d5c00947538ea6004a3a7c74f00251d2e3a580128e8f1d1c009435f877a0d7a1b1c3bd06c50d961de8364896713f4259448589fe1212244c4ff0911121e27f8486885f140421743f787aa0fda1f9c3d507e5115e1eb84568a2713ec289523b840e48ea91ac1e9246948c61e19230a30b14148c2451d8a061472901c50724054876103921ca4370f0c90d5211811648428e8c73723a1)) (q (ReplayFast.packedGroup 6 0x1af46a453eda76e2a54688854327d6355c6458ced27520b2c13491a90f4621cc2d888af1a931b0c6a44d638f52084a6a4cd490612358a9f5cc8b08ea33b28c4c79f0f4e1e8c8b7877110e646241fa53e9a5ce05fa9f3c141009d351602c87a70ee202026a0c05b0b120fda645cd41152a344401693a90596322c9f387a70f0603d409b8d44a7cf2a54688802d27520b2c9f3939b152a34442a18d5f275634f412d841d19794f9e54a8d1127520b2c10953e58ce218a29f1c17307692de63d2887b0c49298e5bc834914c54eae54a8d11159a4f749d54d41819a032c6a88d4127bf0f0c1e293db81c2185c16453d184261d543d253b78b0e4f4469e5229841a356e9db807c985b30b41a48bd695971f143814a9584762b2c5668d3d1a8a4ea41e1870d078a1c6c6ad8a9519da0c2c17f83051ac61a246a08d490ce62bd41ad8bc9020e2fdc1a29228952b2b2c5668d3d1a8a4ea40e683c3037e0f1407293db27be0c041838d411a920d6c6458147026e29f45278347073648a431e8a94a7bf03946ad8acb159a34f46a281cd07861c340df871b078e358c34486731916051c09b8a6714ba090454953db81ca2b2c5668d3d1a8a07341e181bf078e322c0a38137151e298c1208a50959b0f0c1e393ca959735149d481cd0e1a06fc38d8acb060a0c1c6768d63159a08ec6ad86890ce6322c0a3813715412b36566823b1ab52b3665e93a915960c146768029060e358c17c8d411a8a0b2c29e93da959732f46a293a9078606fc0e383c51a924f7c9f1830b19da067c0ba8acb159a2b3c1a3838515ea18f456c53e3997a35249ef8d4507861c340df81c7078a1c6c9f18ced033e05d45658acf068e2bd411d8688a7c7358c65e93df1a8a4ea4386871b0476356c344867307862bd49f1810714b94f7e135825f27bd4f8e1e293e196960d1459b53df9abe34f49eec3c3078e4b1a9edc5ff01964f6c15587cb0f8e1e0c44380f506a218a29edc347068a4f6607a92390c514f5e30682c2a7ab4b7404053d380ae02029d4d3a922b234429e8c3c3078e160c2c2825700d635329dbc76f0f454ea69d48d41276e0b6c67682dd27814f3e0cf817515c22b7c1c28ae4a79b0f0c1d853cb80c2093a9e4c0f52316220a9e3c54d006e0f7a9e2c02d01ea4f0e8c58212a78311e46b153bd88f21a2a9dbd3bd276d4efe30280d308a94ef60e681bf029d4ede9db8d44a77704ec07a53b994ea29cc2618a7aa76f0f149dacb9714da0d145d253b38e1a1c6c34553b190f618a29d4c3c3078a0b0c16093250c1a03146768d6305e600b42a282130f4e1e943c1887b01ea4ea4096866914d235129d7c629275b21ec3d253ab9abe09a465e53a987860f1416185fb0c1a18a46b14485893a12129d3c397113d4e961de869b10b54e8e9d18ba5070a2e829d1c38b072e2fca3e7c7cf0fe14e7e9cf93a1a74230dc2208a14a743110c21e8a0ea73f285c61c843f18a14b6630a92d8a73b1a6c364539b805a08329ccc63517554e5e3838494a72b022c0f681a4a727009c2a282e92723013c9c7c76104254e3639c863b0d154e2e3a0868aa713027c0508020a49313a43a09248a70f07cc28c5261a4c20f421b1c1550d360d8a9c2c7410b65045e329811706594b361d2824125994e0e2648180890b04543258484a7030a7c9bfc61b06294df621e8a5490b31f5c42c537ba2a600841588338a39f018410391cea6f3315c21e8c3aa6ef10f4585525983ba055c26292590a254c3e0ee930ea6eb0d2408993738c9a0cb29b8d37121e619d489853718ce219dc87b536f95564db65cd8c40a6d705e40bd8ec6a6d34d9c5b484c515b14d9e26184c915a54d962618a48a6c7078c0a25361a6be311424f8aa6a6bf126424d8aaea6bb192c33d535b88b2123a9acc10d033d4d5e0b183a7033d4bd60f083970e560d2c1e652b58786058c0ea525b89ae146a91ec16306f148ce50c8c57088230ea632c165080212f2631ca33087e3192630cac709862af208cc1eb023248f20afc4f302be0082518c7330b4a1a6426186c893cb13bc4f28a3126a1302e1138292980b041c9104b93a56a1fd2518d2ad14612e3e12985d725e928c62778c53172613bc4f28a2303da48cc21e84f7011648440618295180a023c8a28b8f04820df461085c7146209fa5c9c4ef13ca288c0f68c7516e2318c27b808b24220a5460580c317260904047914525ae0df46168a318f7607a43f8925a9447288c63a8a31087e318a511ca23088611046304a23945e10f451153558bbe02bc21c535194324d4462b5275815249d29a9c38104824a629a8c44318a54d3e17f9158a69b160411e534b832203529a4c2cb264a44f29a3c365267e452a9a2c1e9268709041c0869f02ba496c9a0c365267f1f943f9533d80c24ce62c8825293cb0a6c4f24a2da3ba09fa500c1e924b5279699e9339267a4cfc50581e9052e27944f088e30e7617542dd85f90af6475427b92b10de228b41be83ab24b628043f882410d3e05743f18364a67f16ec14b873b16b22e2c60c933f18021a9c1d584f70de14cfe048933d03ce0e04120925b0fe21eec3f1827f0dfe0d940ae8c4d26724ac626f92b0a67b13bc62947b78b7617e23d9c241070209c43d987b70f761fdc13f86fb22954cee6299339943210fc61d533782c6486a99ac33f13f94cce98e816f253e) (q (ReplayFast.packedGroup 6 0xf72a15c58507e91d462a68750a8530bc469e8175111a1e0c8ca42478b0e098c12354278a9e4cba3d6c54d0ae51d2e3d6874a80d301a40358378a7ff1eb43d053fb8e620f349fcc8970cf54fde2a285ff04260aac3e3879ea5d34a2c3ac87f08f37076c974425781a6181422b421d801207f41e183c7043a086c3cd87470b06015412b53f587862c9c59483831591302609c804e980f0e1459448978ff6225a57bcc071812131457b53eb90f621d29f1c7310cf6225c3fd83d0a37b1cc41e8519d82e60eba706c5270555378e3a3877c9bbf1bb420f86ee9ba30f0c1e2860d06020b0a6e1d15b044536061e183c505fe4c926bdc6890ce62bd26bac035026e01226b8c3c70be60a726b1c5870b620e448fe4d3d8bfa4672698cd63111d338e1a3835114c1337e01a804e99a719cc3144ccf87860f1c2c893fe998309a41084a958b0e22ba510c4a707ed287e2a6803727ed200610787e1a36e16b23a8c0370fc1002640087510a7e002450f8a9504221e843a68c9b1442104420e8d31195d2a565108411083a287c00488010ea214fc54a8d3d1ba2370c653c5e70b0a323e2d693fb10f128865108a1f001220043a8853f04221e843a68c8f1937153464bc5e70ae1323e50f880100121d4429f8a9504221e9c3b887671a7a326c66791b10172002c0264a25878e0a72510ca25143e002440087510a7e2a5469e8ce31ba228846574a258832287c00488010ea214fc54a83c3078e476c6458a25053a178c2dd82110f4e1e843b8874d192e4f4c9f18c8e992f20043a8853f152a34f49538cce991f4ff49e980b9194e05ec64b4a25943e002440087510a7e2a5469e8cc11ae2323c510c037017246f250fc801152a34f438a871f03a21c340df81c7078e322c66f8ddf19a6096c1348d711b021064207851b097a35ec21c91db1aea0a7405c84250b76287c51084c31449334e54a8c8b0ea2200469e8ccf198250ac12e8ce3081e334c212805b284d377e3a8880119be2a5464580090a7e4fac69e871f0e1a0f1c20e84110bf20a740598d3104ba35c42a680370bce37360268d7fa42a15c2698c751100214fc54a8d3d1ba24fd46f1854d006e10943a483dc99bf200454a8cdf18fa107420893f9195d337e54a8c8b1002096c6474cab8cee15ca004c8010056009c63e841d1002009c0158751152a34f463e8c9b195e10440048c9e8fc310941ee4751a7d61d4466f93eb0fc21d446988a951a7a37346558801004e10446ef8425285e35fc02d825d07ea20049fd88129a6320049f5854319bf10747064751a7d632ac66f87511c1a34c429094289a634fac66f942d0ea23834698942f1afe16242078ddea85b20049f58a9504b6322c6bf5429a7d62a5469e8dcd006e147c2078ddf084a0164a1283dc9a634fac3a88e0d19be2004655802704224fac54a8d3d1b9a1e7c8b7840f1bbe109402c83f48ea34fac66f8801195609a46988ddf00b21d4440082690a86458e01382109a634fac4008cdf04d2150c655802727e635fc10880570ea134763b891b08fc3161c2c28d7f27e6377a004c42500121f848b1480190024fac54a8d3d191650b46988d1d1a2a321401b942890032a5411a8800a54f15342b84801900232e469a93eb1a622a5469e8d1d285e34541318587254d50be6458a94a54f14ec2a685e70ae24a9c2d64801952a2004a168c8b1a2950b611a8a9490032a5411a8800a85731f401b8cce90034fac54a8d3d1a62347465c840f00ae3484212858907ea20344008865006e3212a13c589284d50a6208841d1a4234d42c2842500b6509e43294258fc20fd29e4c02d27923202a11c0cd01e950860a09392a83f1b0c9f7541d979a0d2460c541b8a66095aa0cc2e904251e664038798a82f0d241a88b3299170f0c1e283c704a2322c12754158ece502aa09c7d10eb9504606c82c8a81f1c3438d940d8c7e1a22a05c037009d50263398bb8a80f00b409b9390a80b14cc32154038dca4f32a00c037026e013a9ffc06104ad4ff602b807ca7f71ea410853f98e2a0f0c38f83c5078e4fe4296859d0466005412753f987860f1c12e8251191d4fde432804d088215c29fac0270a9a00dc3af879f10c6013c4418573069e36c29f9c3c3078e4fc62cd806b04ad4fb69838572a7d708e454a53e58b120fd29e4c027004a33a29e0c79f04254ede06582df275735349d4d2391165353629e82df1a990f7e1ef852708a9201641288049c2314fc96a88829b6b126c6374a2f893a127c5134a2b9456270424d8a2e9b5b1d841084d5f8a7a19c490c4d578a0202740db4d5193660d1c4db4d4d8bfe4f926a4c7570f4d34f61e283c71a23158c022823299db33b46888e030ce637ea688c6770cea3842676cda51b5a19c46da4cbd805a0b9c09b93c8991714b400a8232952b2a546888d3d005632f420e8d5f0a864edc6a48c8b22de21bc9f885b099172a546888d3d005632f420e8d5f276e4fac2088d4d0006355c6458d5119d934f61e183c727da357c20e840f197a35349d493f30b0616241288d3ca75332f49d58c8b19da2a5468893a9059608542a293c0a7e701649f58d57191633b43cf916f1aa30fdc253846f1aa14eae54a8d112756096c69e53ed952a34449d482cb27da32f42088d4d1a924fbc9f8d3ab04ba34f29f7c543042a46dc8c04d49a7d6355c6458ced2752) (ReplayFast.packedGroup 6 0x19c4240c481095b2c342628c528903141462644518a0a14242128c34885b095c228842d095a11bc38587190d0e12042828deb09f3129c62644ad88a2095c216846f013612b43388deb094e01bc0e981c10a0a329406180b9142512b628185051c0a37d42538c490a0e141424c8c3e8907120c33986711b4d120e70286771b6d10b604d8de7090610b43388dda89071c2c38c8686885b10b46ed44818a06141c2828c4d18a631149af84c502122c32216c5030a1a314a215c5030a0e13e428285091876314c6268c45085a10ac288850f095a12ac241848110bd375628385091aaa48dc6e44db58a0e14246b292371ba9036e283850501b5114612b8ddd00b237f404d8e0b0a7a1c2c38c846f1bda1a1c6fc86711bde0f5428185070a0a1424703847f1b9648dc6ac8ca903fa00d42b9886310d61d1c3b384511b6a013a703c507188937f60118ca89bdf141c284854f0a9a2b4e6ac92371b9520962c885bc84af01bc0e081c908f2341467e81a1104a342c12b846d1a0a01bc0e081c9034233fc25385030a0a2b4c5b3817b26ce33e43728b689bc314fc015821484af11e46828cfd00de07040e481a1104a342c04d82570f3e37846f782cb060e33ac01588829bdf341403781c1039206844128d0b1bc21b941dc425784ae378667c825f04ca33c467591590b221c4c0e483010c820ddc670c5bd052e094212bc82100de07040e481a119fa341467082fd19e611b467f84a704ad3386372882122de0edc2368cff094e288412b858919e60d9c6784825904a32b62368cfe904b161404d84a7144220448b7882510de095c6798cad19e23384134826b19d633e4683c30722b1338629d91810d6a1b0c67c836705fa0eda656c60d013614ec385871904c6460435a86c319f20bf4347864298d7183406c8303058d28ae2818507188210f4621409b9456026c23c8dfd1a0e04e46564b9b807215441ee4a2b9bfa28ac70987130e16140c2838b9b083a106c6354b9b8e321c2c343809b0a062e6a635ce071c1e1bac28686bd18d52c462828509084a129c5884a2b8e161c646fe8687195a338404d812d03a6140c28381c1018602e45154dcf901e50ba04dcc5f013536be2c284a707e52a561318a949b2314142848abb80d6166c2054a738c1a0b1a50ec5f926c923c69bc8c528137026c6fe444f802a023204dc8f1143a141c284847508e6119c20d8419081a341c7098a731bde33847078de101360f5c228847f005201642c285411b9e48dc1f383e91aba151c01781fd2391026e2838505089e17fc6f791e11b21025e04b809b0e8d29ce28185051576287438587191bfa1a1c5394d33a57a1b12634c367076131869e180ee9587140c28293b894f7141c28291e094f31ffc3754a7389322af2522c6410ddd28fe91c862a91e3381c389870b0e3214146d78a790d1229cc37586ef14f60eb463088f1157a131452348f19c0e36bc385871914f21a2453987130dd629ec37783ad18c2073c2828a3f11e22a6c1a38ac3150928fe28484c5147e16ec21e8a4498c3073c281871911e62b0454e8347150e2b0e2dc8abf86720cec1598ab7845e14e253dca790e261c2c53986eb1c2636bc2818c6914ea142453785bb087a29da539c70b0e3229e43448e131c0e140c2828ab7157e318453d84c30c4229ca53dcdaf039e1c6453d834305d22a345168d32957f2b0c53a862115812ade70385030e161c6453c86891c2636bca368ab7157e2b0255bc5030a0a29040e081c90a12130c55b810d0342022c21f89c2a8db1414385871914f21a247098daf157a2afe33a8dfc94f3381c281850528da29e4a38864114832904a398abb09922afaa39c4c5098e2b0aa38d46d14f236bc70381c1039251c408681a2a8e3073c38c8505075a0bf419c9471150a2a6c1a3863f157951c6281850528e22a7454383470c7e2b02a38c4c315462a341a3863f18c129e67038a1d0a06141453a8a73098629ec31d8a79093237f2a36cdaf143a073c28387190a1251bc69982e7059e341c6c891491bfa11c4a36833aa8df0b2c8ac546da46e37bc23f8dcea5af027496b4c6985d245646994c5f839e07040a74c5d820e4562516c2350675287650e85030a12141c5088c41087e30ca50ec29b143928a604e85cf1459289e3b78762943b074c28381c10a1251b45138a1d18be10fc0618a28943b074c28381c10a1210f422180c31439289e0e985030a0e07042848c5d18d211040618a26a8db140c2838c4128da106c703546d8a1a37f2a35c735079551a60f487370d32130c1cb93a7257a1b1aa33cdad00a54db633485030a0e127c9b640db81b61192a32c87b10d1518e06c810ea8c30bcc1094cd199a248dc65f545f860a4562a2ec7290d994b06395869925814a1e0229286a6ef0ea490d5365a6ee2c0a520ca4126ca290aa2dc73f0d1d4a160dc9284945f1d049264a2b945e28aaa2cc1f52709515e1ac8254904f1e0c41380f5093a1152a2ac0390445514e14b825294430164510545184d22242a27c25b1ce551362948456a3331dc48cc518980b216148c4544b8a660952a24c3672415511e38884b6a88b1cfc34394438e2e17e2a20c2ef04ca0852a1fc2f102ea4652a1ec283267150ee29f8210a873016403e54378b0a50d62f385aca867153c01a8222a8630d9c163542f80b250aaa16c54d006e)))) (q (q (ReplayFast.packedGroup 6 0x160c2c28cc51a9d36866c385671b3711e42874d7b8a7e332c64b8d60999b03340658d7b196e185c6664d87991a31dc65ec53f05ce32f400694069af7141c28280c5019a119465b4d738dca16f26b6c1970119350e2c4883f1ae533f6016946099f303349dd4cf18f8e08043ce82ad0b06515a665c54f0a9a32346f7854d0a9e073c38581c10e32159c63b814f0d1e05046654ccd8a0e14246664ce78c760ee2670c6910efd335601680f499a321cc2d44ccd9b0e48dc6a14ccb8cee2aba65bc5070a12354c91b8dc6991b141c2848c9d246e3232656c2e918ef141c2848d9d246e351a639c5070a123342404c06104a511462288dc88adb1da44044511804e00d49c8450f84ae32dc287841d1a15143e12b8cb70a1e104467e450f853233ac0fd8c77013614fc65685111a1e31cc1ea852b0e9a179c287856c998b14142848063081532b62c2858719fa36446784c77995a167c12b8cb701361c7438585030a0a11cc682841119fa129c2fc85e718da14346814c738a0e14142fe85ff19fe47846794a2d8c5251942b74299945a106c14c4c678bce315a58bc8630ad929e62848df31bae371c2f38425187128b614c825708ea32da216ccc51b22335214cc7130e160a642168a79085a0a6412b8a2d162e337467286bd0ffe339a58bc7ff162e319c70b8e0b0d863702633cc670d7a1b046728b171b7d319e66e8e090d7e36f458bc305162d28b6216829901361c2c38c87ff0d1228b47058dab0ce608d46d581cf0e320cec6ac8bf106364d3c6c74a2da8be28b258bc197077128b638587190ffe1a2404d8a2d15ef04348ac4a2d8ffe141457b8a2d162e31cc612839918ce366a516caf70ffe28b46d98d9b04c235b46c88da1094e11bc6d14a2d8a0628b42628c2b18ee0e64633c6731b8128b60e7871916022c7c1a38a2d15e1318e0a1878907992da66f284a71be510b668282991a1610b468786bd0e261c2c3758257196e026c38c850916d2319c2628ccb011633dc344867318c5332e687809b0e161c6467b86890ce62c7a633cd0f01361c2c38c850519ee1a243398c7296d3343c04d870b0a061c6467b86890ce631da57bc5030a0a2da456c442d8532342c12b8cb71a0a1c4c3858503038207242829159042e0c1c6798377034633e437886c315ee0d6c6788061049e0a548c1429984ae10b465b9159082e33f414c8ccb18ce343c04d87130e1607040e4871905f2068c67c83791af633da633c09b1a1e14f4678858903fe0f542888cf30bfe14ac3a68c669997095c65b829922b2026c38981c10392085c183837b034633e467b863f1a0619dc57a4299a2b21c4c0e4859100c2095414c83770602332a14cc59100c2095499c83a9074e16f414c918299971644389870b038207240d186ef2306331e14d85bc885b1c4c38581c928be10b42c8934f0ffe0ddc3778ce0885b360c8ac945f03921c4c1bc809b0e161c6418582ff0d121bbc20e8cc5199a339c663842d1995360e20e8cdc885b1b041ad86731819095e12b840f085931be12f88af82f60202216c8af1a0622bc216825700de026c38585030382072438c8d831a1e1a1c3388c6f1a0a06842404c6f9b2233c42c381ff0a76119c67f83d718dd360e239842d115e341404d871d0e16140c2fc85e70a1a3142457c42d1b06095c6c8809b115e345c23a8d2f08de349c695935f08f234ea9afc53b0ce217f454a93eb0c4522be21688af04ad1e463c887029bdf153c2a68dd48c471af431148af81361c2c38c847908ea1a1c4578e050906382c04d871d0e16140c2fc85e70a1a31d2457c71908f21c2c343871308ea1bac6c8809b0a0622bc6be8d790d7a19c42868c76915f1c4c385847908ea1bac2378d91013645642c3826303fe14ec037871303820724165830505fe4d641bc848326be0f5c2fe8629110e22243ce8873115e37ba9afc5030a0a36e46f68d890d7e0d6c57b442d8136342c216853d274110b604d8d0b1b0634dc9d0842d10d221ec2378df30bfa4564165935f0c5110b621685731b6619cc9d0c4791c2d4d7e3398db29c2717f43144d8384ae026c7098d8326be4e84216c5070a12153c2a6842ca743142429f8d91239200ac28182110f4e1e843b8874d27fa15c405993a0a773006c0875367806a2f629afc2571c26360c04d85871b22472429f9435005614fc9dc4b6996de13145b44d8384ae384c6c8802b2392360c04d840d1afa4d7c29f871d0e1617e42f393670b5e4ee643c87a919814d9e2818505098e1324636535f805614fc282850926be1e9c3d1877110e6020402a840b0b0650d29afc02b0a7e33028e4c26904b6360a709c40f04ad383e2128b9a9ba719dc511442d9ba648dc6b04257885a11d412b4e078b2209526fecd13246e347a229c1e90e6e0f448e99234885b095c216809b0e161c642398d0f1a061a1c33884671c0e11fc67f442d99fa095c04d8cfb085a114c20c8d0a88a71424283923719de320c01a802308ce33fc0fe805907aa144429d858508a6379e4318c9688a71d1c229879c98df14442398d0f1a0617f433893ec98cf15cc287c6711a0510b604d81cf0e16140c28381c10e321414681814908e6343c343867118de319c24d8abc84af01bc0e081c904ae10b468281a10a1d144628385090a9e1534677923719f5143e687809b0e16140c38c8d030d0e) (ReplayFast.packedGroup 6 0xd441a68a4aa99729441a78b28a99303346a754c7873a2b52a62c36704a1530e32693a4a9830abc8cb545d82520cf297dc1d70e4a132424f92fb28b9276e221843d13b515b62b6804ca97f1b1437e867aa8ab1c2438b8688900f201ca2a54bd837212eaa4bd49718a12fbe1a8834517dd1ff6264839d0ff952ee2728514a973070c19e432b82260caa929c1dd071a494a243c64b090d4e3e9c78048a90700dca4192a6a96f0c4c15a83b4a96b127c60c5467804e519aa59c34b068a2c92a58c6c30d7e43c2a57c129067552b61d586f0a8ab1544a2a54ab837616ca5b1cb6316c9526606f9498a953076c1ce889e907b20f43f95199805646649fe40038056466400154a782ae4c44995480b90160fdaa52c3670625060e0c181ab03092f0e01682108f2313ec3c89382977f1f4419549f5977e27d421f8bc2a9470d9c1da54a193f20d0c4f4543185fa50c2951c1e12545524602f9490a93f137c375549d82de0deaa4dc54f28661eae3d58570a91b1cc40f0948c983f307c21f8c26876f05bc0b283b6a9330da41635497893e315aa4ac7870fa2224c195814305be19eaa49c75f0099521e39286210cf52cdea438b37067e2d2a52bca590932295a5b1c49f093a2d8a5b2ca5d16da126c5b25491831a0232403c7af100e46fa946c49d2519523e5ac8351168552369ba87cf0799522e1a38a4ca9130db412a548786860d3459941af828606bc0be548581b20b128e9c0d5021d1ff691a91d30ff9520e90a804ca90319cc895547f832e51f6256810ea8f7042c18b5479844e0cea041c227252101fe326867e8007020c001807e96bf10fc5af547782c60dda59dc621069a4332147c28f0bc10e2e1c5839706fe2d021c5cb3b07162d32a3ac1ed033d51ce2ff80cb055951c607b801180220202a36c0cb1455519603382529003150c4004cd38a7a334a975c1e525d531be02b8c6e8c4715043114c978a76325a69ec2f11a794fde16e93f6a8531504a14540785ce501a9c1c1dd27054cce3589332a2670b7c89953918aa64e4270bc1dd1c2d36262628d88998300ac6604cc5805a3312a28c1fb28a150fe014943e993714ec64d54378a7650da6abc3c11aad4bde09292f6a8c3009ca1d436387220d8a9e4c20b2791515e2728516a4b707bc92d4c6589c23192945c1db251549fe26f927ea3af07cc8eb52af89c24aba44cc1ff113122460fd88908ffb1cdc3fe4d5d81ca0a62215c42b1ab951361048207286b0ec41dc940182c60dea9f6c58704894c0e0f69302a7d70ffc0548434a647199499151198aa6155439044dd89ba4462195c64d0655135e26b92fea233116488c511b9892284c21f8c34a233059425d5117a236446425391169ca30b9c1758e589c7b394474382e71c794f0e38b87110c3248ba1f4c04307d14eee0e181bb03414e862c9840aa723162c29c535f807e075297bc22d06754bae1e491dd114146360f680a103a9385e262851294f3126453c4dfd8bae14e26f7c4d325d5379638891709bab077439b92f69b8f018412a4dc58e121c443754dbf8e721a1a6dac63f0d1936260ab8d889b4307740bf4d8983ba0602588c347068a2b0253cc72f26b928ae2ff82aa943b140c2828c49160e1324627445198e607040e4856708da11445158cdb1bd6095c07284730342159c12b8df902ee159c5888a1d1bb528ae2368a2b14f211cc6f64a7988f231cc23f84730ace143c51581cf0a0e07040a48ca902722a9a515cc7308a228ac23f84c10a0e07040e48a79160a11e40d04a7988fe140c2838505187e13146204a2b8982114423681c10392159c66b825702ee03940d080e5039e07040a48ca1027228f2228c46d18e61144208841d0e3a1c2c2b385f907b2141c2848a7908fe28ac619445188e637e42088ddb08da37ac2538c7307b210442288dda9b0f10f45a74d7b819a032c6c4460b8a0e141430584649acb04ec09c8c94809710fc0254d6189864b026a9c60d0c85353e016918d0425352e0cb91829a8716446b94cc585ce084a65fc283049d10ae2158d5498f7129ca268a20943b1c7438585030a12103c50e8b08885731cc2b3842b0a0e142412b850f197e11bc2088d531a9e311623f8425186512b600d808c8857039438585030a0e07040e487190a0a159c6228d590856353c2088cbf034205dc5828b09160e126426184ad161e18ec3434c4598e61c2c28387190ace11cc3438cc5188a119c23f8d52885731cc63d80e50a0e07040e48d59085635946a1846d197e06846a9817708fe2c12215c70b0e32159c30d86710d0e10aa6a1c4111a9e141c28284731ab211b46a9847f094e30fa662cd650ce23552646c025280131ce662853d1b6a159c6398cad0532039464681cf0a0e0704284847302922b4c6ea813908e60394666d1590a0607040e485051a853316646856718e632b414c8dd502720094662877f0e9a33326a1c3070c82068c5204ccd999615cc33b8c76998b3334a3780f4996f02e403d4cad8a0e14246fe4c738ace361c2878c7308de32da639c5671b0e095c6398c8d004e14fc0fd8ccb07ae36846da85fd1ac2352c662879d0f3e32b41094cc58b0633146a18dc49ac3361c2838509246e35ec6b04db387561bba6bdc56704ae10746394d619b4236d42fe83d70ace361c12b8c730a7e07ec6658d611b661e744318d7a9b67)) (q (ReplayFast.packedGroup 6 0x9a47fa4a3994722bbaa9fc7e90f824b5aa9ad53f2a6955ae792826920093c9e793907f04b6401a33ec7310cfa0f4251cc35114712f2612092d6962307a40f08aaa91e707a40f088f2950f2c445e48351150d523ea478a52aad307840ed8a3c9b43055c2628da0aacf14fc8cc5545898a25faa90c73507a1544e3268328a2472f9421e8bdc96e3090413e445faa16117a527c205040608f222fc58b0e2e448c22f4a45982a305c21e8c0e88bf0a6c22f87090e2e291222fca4f08be3064952829508be162ca898a9716862f345bf834909e22dc41288bf3048241aa981c4f72605544e54b94e1893e305222fc45f075a022c27b955888bf542c22f4e17910217aa5b8c71f0e221c7438483a90dde2efc15b8301041214e490f823c963b04e47bc4a4f8e121c5c255c63d0d11117e14d87090e2e291438b858b052a0a6c891845f09562dc4384868f163a4d843f995670f6a1904a71837d29c22d6222fc29b0e121c5c22f8a459bfa18f4345488587f610d22f0c7350bd62214934445f8e2e162c14a829b224612ac5b887110e1213c432086ef0d122c743fc885518a61cdc4788b0d014a385c52285e1047a080c1828c6308f6117c62645e1aa8a17849434a45886a0fec62644ab8e622dc45f6871709560f448a583512a2628f4a938a4e895719a414d8dfd16e20a542c587110e121c5c3f987b509564d84ab09307148a0e6432084f12ace1bbca70c58b0b3e1c5c11e820304160be413994e100de14e4ab2855b092912ae2c587170956448ea738ab717f706ec0e580c3157f021c8a94ab7a9ce2afa522d4e7025252bca6a8ab689570a6c14a91232a2654843348dfd21ce1cc427d84c10fe20eec2c587110b7e29146b983a921d60944335906b10b61074207928521aa12f42558bfb170a09045a94a45898229128ccc25b2331559eaa285e0aa432dc4a8982950b162d545848399218a0ea4128906b170e09045fe551386a20d1c5404bbfa4622efc90d51238cd20a6c6fe858b09e229146b990e52a42448a2f0c2050aba54ac2f080452a2555960dd81cb01852916388870914892c765f68b1d2aca549c57a8a0124d231d2ab2caef179228041cc93e114b92c761e483d10e6a2c72ab1cbfd18924d4c5c34a4f87320e0c52755619612127c51e530796aa127c5294b718e12492a58ecb1d07322dc25f6d53f03c2076c52144b38d32055c26384b295df2bbc1a28a4697932c445f64a9395260d145e4492d925a4c1aaafc6810a714bd6310867d25e955763109468aab710fc607467d912e19f2a43c897290d00e601c8224aab304340d3551d821a53a28c9c725093e464a965d51d25951f4e3e087d2aaab1be49b0418581da0612273c4e7252b4a54917535d912e4d72196c11106592fd634c8bf495f7130c57d55259ef2426416d8feaa943555454b49c1a9422704505834f136d27061a5834d138152865dc89e906a226c299ad3352942282a99ad335069a0d1c4f35335a66a2ee26a8c107234127f6157952506ed27e64fe8d5106a20d244fc49fd941627041a289fcaaaf0f8c02341af83ae03b40d74dad9b5a013aaaac34f1749554e0dd833aa52b1c443849294947328ec1a38a38951f2a3c1a38a7caa2b54545555551893e260aaa7c38515e5553630682c4aa97029421a4c278e5e1cc461355498142011a616ca89068e2a7a5f7cbef1859551e01391bb04195516020952aa09f00dc01a904eaa8711742495541982e315c1a88aacaa7f07a40ee81e3147554f697b937aaa772eec5da84c31765000e0bb8002aa734c8c9b05537803200541169153008d544e38b951318c5309658084c518494dbe555835118a54d869b0936e857b4bdc15e5535953a075c57e550986a20d3453652e7869a2f9a0c2c3952a124b9c0c255338932304259dc397167554ae38f87110e3a1c24a95553180be01740ea552f8b2a094aa96c06703a954ae90f8232aa530be41bd5527855e4ddca92c1c30671548e0e2837aaa4319cc893551f89b212daa8ed14d2739213e310872f109d45de262815722ed546e0dd8338aa3316541285517905a1fe2a78d4f10559545621e8aa4aa27116c24b4ddf8e221c246ef5511874e0adca3b549582261934a4a550f86822ccaa86c91d0a71542e085814caa13076c1ca83ccaa0f14bc29985e0aa0b0d2c5dc55038c8644f2a32c37528ca0dda5dfc16b04a51d765df875caa0316eca7fc4f10dd553d6a7a833ca7f30d4497a862127f153f622d8492a9f716ec37554f983864612a7bc63f271553d60e1837aa9e7117c1fd84b6a9e301343b387caa9df162c2de54ed82c60e9c1578376a9d7022ca74c4f3034d539e1028209066d53962ca8808a9c71c4438484f10ddd213e42785129bfb154c2c04c638bb637f2567c34b18c50e8e1d18ace98c7078463154df844e537aa70c7110e2e116c31c861898c703b41ca8c62a9bf0acc19b54dd8e121c5c3198688a9b7124c247812707d5505e5a1834516694f86a0b93e0a9b3082430b8538a9af249429c54d585660ce203fc34700fd534e15992a0a4070b7c7f046f9a2aa1252340c45b240519f634086f90cf914760f9851ca9a307744e3484f90a2213c449888b0cf61bf490454cf80ca094a94dc69902ae1b1c94d817ea547045495147958fca1e521b0c69b06c15336449888b297f1884a5f54cba996) (q (ReplayFast.packedGroup 6 0x337420e8e090b0a59463ce8863192d458670585450e261c2c6de86ef04ca0bbc1338cdd1c12018499e8591287a09d46ac964f0136332c6d5867322c23842b27c5f30b79533606680cb299959362ff85fd299b363c53d8dec913f1cac1a6889f0fea53343f9564b8a7e518496987acac931b1437f85ea8c6318c429c5647878e177439056458aae0f9ab1fc517037211b4b1f56438e7a590626a8514ac7f12ec3828514a62705b4989563d98661b12b1dc30106ed4c4698886c6ac731394b004c6d98da16945b34bd389ca4be2542cbd306a20d1c5424bd395360d245e9531587f64c52203c6a90a72101c25e563382de1ac41bb4c33914e1fec8a541858696061227dc5db07c210e222dc45b09f658cc61984fb08b61c1c26893310376145a619c50109fe30cc27d8def08b558ce2688514a62705a401044fb8a0213ec9898c3688c71aa42318539080212da231c4630cba536aa8fc4012a3d4c4e22d931308b258cab1bd32d0a7158ce27f84fb18814c4e22d83fb08b613649894de58386072c6f284be88b7116cb1956318e121a2a95fc7412975116e27f84fd187e58c422d43cda57e0f3222dc45b092606eca2b56318e0e52ea22dd6332c6a139428a85170e0e1c240dd850109fa13fc61f8c3512fe116c24a917107c258c2b1ac1bd28ad58ce27e84fb189158c61fe8538a61310cc21a871126114c4e25b84b90e224c4ab17d189235119460b786508d531aa43568538ac5b17548b8562b8a8a1b04177958cac5357042c056278e7653eab12c0a50871588e6fe85810aae10e2b10c5550cba14e2b0fc2f922b1587605c91baac37163c29c56198bde1c82b0bc2eb19a5585639f85f8a34709ac8d156138b0e49e2265c6bd0995584605c91e4ac1f01740319170ac1b1d0c8d9560b9036219ab04c6050555581e33b857687ef16141fb51e5804601325dec5d523ca4ce23aec44308822ef2063c0c9018e032c3ae5519aa324fc48b856058c5e318ab01c3c50cb61c82affc0452bfd58060f98516a26f44dc11955ff8ac60faa996c6610929201e1b7932c8c2711fc403460f8c26183c39044978cba1c84309849681d30124074939aa29b45341b255fda29a1b1aafdc6090c0e1c829aec1e50e624d741e855f983b20e9403a8180a9e71aa4a7955f78d4e0deaafac1e52be70e6c8a555f183ca0e048a5522b813a48aa6d3c39d1b4136966d38da503a957be3fa882b090e10fc953916910c957b632b86550a7157ae2c88dc68cff192c24e867eabd3072c21c4487822a127424355e7853a02bc2ef95d1086d579639c86ea80a70d448e8405180a6000402855e38e821452af0c01707d5577e2af8720abbb44642c055cda7465732aedd201034157663a0851aabaf081414955d5976e27acae9c441175d57469058292ab9f07948a555cd98360dfc6014acb8a020f042e78acb050131860168c608cfb079433e534d840a14c4101934cab9700fc21955c9ab8e2cac5a1839716b5571eae38ba507362eeaae3c3930742306a48ec91d0041571634d81acab87183416455c18a5a16f2adfc261200956f63338720980f0f9c01fc3ed007e45c2593cb27180e2cbaaddc1d9074a01d4a5355b98b1a16f2adbc4f50de556d638887050bf156ce32086f2a68f18ec6df45798af247520d6c38104821cd42e395b304fe06b40d89346ab671ef43dd87e50fe20d940d5926888a3114404d40f983e64e12079c0f9000a03ca6a4c1fb006a352410647338e661ca46174c2395fa30ac2638c229aeb00946ba4d3d8a8234f2a14c02928510a3e2ca828ea9fb1974a7e4c278e5a309aad8c2ff28c556be2f68dfca9ab197ca6a54df8cbe537a195c349065556b601388829983150c66054d38cbe534aa88c6ab2a211a0632e8680a95f1994a574c658d5a319299bc3ab266d209e06688269ac709846b14b65861a1b941894b6398a2312c2628b0a94af2d945b18a56ab5709a47e25229805648a2793cf272b5356acad45095a042425479f55ab84d609841338eceab53566476a825d1df156661349598ab4f10f44c453ada00a3c9412d907c8f134eb43164145828a1e241e45515838612ea94bd2972a295686ad0959aab4b07d40a855a38c9a19e22aec2af24610a3e2ae828eab433f141318ed29b0f2d5c6c38b54ab3f0994781559d8a7e00dc8dd559b9fee3c7412d9070ab33098c1358fc69c3f566470f5297a52e3f341318edaab33098c1348e48aa2b423479a825b202d4f96a8a8aac9bc7016c9f248b380b2378c45955979e42400412d90789337015c0bb807a91eb23d44cd849b1345565620d86eaab271bb423986f0a26314fc8985591a0860974814558f8bfe18aaac6c5fd0c554d0e5558a53152e2a4453293431551562e38887090dda18dc917556f870655ba70fce1f04ba386a541c3471505425612d9094a89f38b4a278e56ab1300d48dd529784ba4a5aac3c0352b0b150c8dd55839e9a04dc7f851bb804e46ec109557984b2441a22fc45f2af156061349278a453015c12d9228aaff150c109557d861a1b9c189557b9cda097472655798e221c24a7fc64129fd55deab88af916860e345f9553582aa09041af4bed97da54d2abad3e114a155ce62b834717c955c6ab8839907062cf2ab8cad107022bcaab7c1550f3555b61018020979f0d245e7548ba7c2522c52e4aefa1e6) (ReplayFast.packedGroup 6 0x69210ec21d1aed22be16588af1b164f7c6f4891b1bee2b746dd8ae71a0236041818d291c0658ac2a2888f0f5237ec1074ae7923622bc6c593df01ca2b9c6948dd108f52b9e4578d8b27be37a448d8df715ba36ec0bc80cd059600b407b87810f4a37ec9cd4add915e362c9ef891b05fa0bec23d491b915e362c9ef8de9059607340e881bf038e11cc701891b1b760be417d8d291a0236942a280cd29164f12546c5fd15b9246e20d8a8d06fa11cc70188af1b164f7c6f481cd03a21c340df81c7078a1c6c66c8ae71bfe11d4680819f019a00a40ba943f0efa4f746d2868b029635dc51c825f00ae246a573c4731c0622bc6c593df1bd250a423a8d00951b11cc5468e03115e362c9ef8de90e1a11d468085fd0d6a0b2c1e1871b09ea2b74694868b19da2bd256ec545005a4f42546ca8d07860f1456e8bc7071e2cca56ec3c3078a0e141cd8b30951b0f0c1e28bdb17960e0459c48af915e11d400481bf038e07340e8927b1a5222bc6d2831b0e361c34185868b1c06328c6dd871507860f146fb86ef0d822fc45ed8bcb06a20e0c5468c0515e122be6518dbb001207f438a83c30e1a06fc0e383c5078e340406594371bee068c0bc8ae71aee4fc49ee8acd1bb237fc3788cd907aa016413586c3005222bc5788add19521daa573c009039a0f0c0e881bf038e0f141ad93d915cd50de651829f08e60c42457c059115d49ee6518dbb05960f0c1e38dfb286e35dc9ee93f104a22b346ff8dd90b0633642a1802b24f6507c35f8df708e6380aa1bcca31b7650dc6fdc26704b251046ff4ca3839a07440df81c71bf634a465183091b4a54b46ff94cd04d2097466c8acd1aed54b66fd8d29037e071c0e681d11946369418494cd27ba35dc12d841d19b1533638d870d0d160f140858d82994754b46ff8ca307aa103c6ec4ca3a99a33646fd8d292a5a37fc9ee8d7704b6015c68080cb005a0b2c0048d49194554b6a668cd91bf634a4134952ca99b37eca66952d853e07340e881bf038e0f146d2814b062618fc6c154cd959a35dc6fd8d2904ba10746ff4dfb859600240e681d1037e071c18383051c0634046d285ff01960c6c51587c7110e585c6fd543786b600240e683c303a206fc0e383c5286d33b611d8ceca91704dc6515441a7ba35daa1bcb3127b30c6c6d253c18d6a584c10853b18d6a0ec210fc7c703fa17fc065879d0e8e087c5154dfb847637ea9b1c59f08410a861509098a5b7141c96d534182aa0d7a230c5fd019a4f620b4c16908c212e28dac545288146be5f78ac4a2c3070c1bb4e0b8e56055c263879a9c130e0c9358155268137e612780652a5937b632d868e9afb150c6be4ddd81a658226e5c57d0a7136f677082591e0536ae29885809b1f09ac7694d83a91655d26bec02b04d258ba6acc52d0b0134be10395d699bb196c19c4b2185620cd23a5c74b0445246e00481fd078e246c5908ca984361d1a569c02902ea0202559c5430fc2330253cc54f0ae126f68ad8220918b07840f289bc9183127c3fa889310561e1c1a884430e5e121c08a867f14f24d8c29e80372bdd1d3e2c385b084af153c18d857310c6456c3e38225001a0aaa039cca900e6095c697874f0532009456994cd0136332c20882351bba35646d583d503fa04dc027875f0ed2456c3a3886d0446016c64b82751afa4cf4704407384ae34bc3a78299004a2b4ca668d5d03a6070466e80c301724564165804d1b56488c3af8765026e23044d68781118a03bc03987468e9f095c11d8d2e84af2acc04d8257195251843d188730e9e10446ee94371b052ace6788dcb156632a2678c5070a125912559c74f082237742128cf10a1230e43a784111bba10942818509186e363c12b844326ce2aca6c7c74f0a86360e20e8e0899e333c42a1853f1c1217cc04d4cf18e9e10446ee841d1c1216142f182570b5a21e43d4916319512d762208b5c8e9f32a466e874f1c1615146788ddd1b2235f4682c0b9233133c63a78e0b0a8a337402c802b04ae46d23a7c74f15a7141c2848035006e2b4a65fc47f278d1d3e66e8cbf1bba36446be805708da37b41eb874e997f33741ea80590e9f1d3ca668cf08e9f00ac12b81fb0e9e1dbc8d74ab38472356212bccbf0a0e142412b8e090a8632a45598dcb246e356401a84791a0a501c6d54ab3997e095c704826919ba10446ee8425156633c623c8d04956732a42368ded1bf203940e785070382142409c847f02922aca12bccbf08da37b41eb81fb083a3374015825b04ca35f46de8d910b2235cc2f98ddd0bc6026c228825700b214fc6658571299a218c6c78746997f32fc6be825d04b6360c7044cbf9c1636446ee9161276232fc66e826900b238242c882f3005a5334b26854503f64f046c88ddd07aa1f1c3a38cf1115235646c7c035195133c61ac8367055a363a65fce0b27620bcca6691611b2237741ea964d0a8a0184b298d8f2caa1f1c67882ad0a8e56341ac8cbf1ab15956179802d0a8a4f02b29c06105e600b46c88ddd07aa59342a281fb06ce095412785830a5a0a0c6ac958d0f3a4f02ac6c5070a1215441f38dcaa763382c68293b12ca6026c2c8841d08de37b466e802b2c9e1ad469882e91b5534c62a28d312b194ec6705964d0a8a38246548dab004e0ba4abf8df90f4a19d49d856539b2237741ea964d0a8a07ec2b38ccb04ae))))) (q (q (q (ReplayFast.packedGroup 6 0x80c0c1867b01ca4dfab35c80f1bc523ce479897103c623b2b2ad65512310c5630d82090406039416f8315126959a63a194baaccf08241028812a9730824102820706ea0dcc38794b8accb40ac7df825d2095598e4708205040e09041c7902aacc30904494565d920201d4467526b8412080c93556098412080c8ce4389ac120e2448b839f12010e261c3838911f558264898933071a23f27f3c381119134be31d868c925f3d441688fe691c324bcb0482952cba34bc21f829711c134be697829713295826b04892f052e268c14a965cab1b2ea4960958cacbf57dc1d755f58e5657d23dbc73b0f6d5976b04892f1a5e5974a53d4a711bd5976b04892f1a5e596e22184411325596646888cf0706231aa53c43d11b126a64b987371352258449385350b7a080c10383b5121a3c9c26494a6acaf04340d054018412081ca005655870a245ab29d653121a26a4705899eaca71cd4b2989111342055c3cd56538b4a23ec7058922ac9b593447d8383122d59361c08399120158d610182071c3d58be0f29520ac2724644bb838f12a95826a5d8207040a24bc3849635052557be0de85b2abb301d41d28e0aabaf072c149558d91ba491c467557b870a573a697c0af0bbe34baabac659271955162798420aa87491c1da552d89864b0aa8cc25b20cd533614d808ca94f01bcab754a58412080c887900305ba429aa45c10d061952062639160a8bb159c11e544f80ea3bac788831b1e11510618d8f0ca86f1c9c2d286c4a7d3043418a4df78e4e37da9c0c0e50299491e0b793e8a48b082410383a924611b362ec82928d9707bc922467b8d9a1bdc365432b8482171c92385ea8287193408987870fa2224c0a1832b0cf603949c0542986ee0dcca0ac5991011504e62a8b09098e3122a01d54513054fd60ee81db03b2281a9f4c209040e1ac41bd53e783b6076446853df89921b229eccff121d2097483553d1aaf63a4a255c7390955387e70f944e8fb71f6c3d053cf8e221bba974c3bb02ae4ba29e6c65b06754f063948512a53b024494e95f88a571a5c34a852aa46b1c3c377514d83564532844d089202a097489251ef8e520e6c91a91ef26554ec639e924ca73b0d3c3c3889302860bc433d539b843248aa99fc57f04794b7e1ce8e0aa4f707ac8ff819ea4d7042c186519d8c7e0c3a8cad3e92b9d463e7fc907304b63c7a8b0c6990e561b1a1b1d33f06c544a603a879a9cfb09a48004e7b84d23c5a409c65b066d0fe60b183728027004c40983f8991f009c2a18c8e9c070abc19b83350e1e45826ffc0b3053937ee38787050d1500e62a8803892870c1c3ff81a6836b0e3c0da42d592860b526fbc5a5273937a680f8fe305a63fca6ecc11f092137460f995d89b77070c0dd81a28deb1bd4886907b04ba400a37acdbb0dea40726ddc25904ce424a6c5c5d5086510ee057843a9b030abc66e4d779f1a3e4c2538f8e9a5329cc8c780df230921660f1919310b20caa680d4a5062d0b6616c82ef05a90b666808f5305b23d1a680c2d705e23fa2369c6dd0da61c82676cbb5093e29b25d4c3852739162e2c5858d0e412dae7d68f4d05ba3dc25afc2e905c244224e8c39913a12a7e382861893bf277c5af8b6a95132a2454f834506822ea266cc1231745333e32c954299571c5c384868e881302a42044bd78c5e14e25ccd48122512a7e53b833f153d2a265cc8a8906962f5a654c59906ed328e0cb810e979717fc1564409881245c25d6c0a52c592e8e32c8492973f13c41dc42578bfe0b4c12b4b9d8cca51725bbc6af06f52cc639e851a95eb153c6554af1806a4f9a573c563232e08ca572c06b0b36094a56fc52f0b012b7673e84671cf52a36a0a87a692870b7417782f31ed90b5616a82db05da42b216acf9905aa3dda48dc11328260caa3d8c38324d516c613085b10f6247f20c0c15507220602457c4c7294d16ae2ea83e30871087612780a92a3101e656e8dff15ca34a410e8dbb00f233645668d7704ba150c45783c31236065c680802d27820ec203cc3c715be35dc02b8ae51a5200ac56e8dff04d22a3457387a70ee201e405983c3115e08746dd89430a861e8c439829d0bc64ec42d54ae795ca34a456e8cc11bfd2b7e56e8dff15ca34a4134802b0a86250c546821d1b7622bc1e183c727e237641d880590d6a4b7a56ec8af15ba45646944add843a36ec45794031c06151410e8dbb27ba35dc45783c7279a16ec20e829d19b202cc8cc4a8d843a36ec45783c32339250e1e183c70b0e16146bb93f11bb1246e45783c3043a0ebc6dd421d837e071c1be891b1a020874546894302f211cc6fb4a8d88e6068a4a1c943115e0f0c56f8ae107024fd24a1c21d1236340417682d71a5237446c5421d9236340445783c3078a0f1c70182f115ca34a40168545151a084c3cf87a50f5221ec56e8dff0d7e34f45d18943173a2ddc6f493df1b16032c2ff835b04392b7648d8d011c060bc45728d29005a15145468add04261e9c3c188af0786333c6bb825915ce1b046fb84671bd246541ce8391173d2b9e4578b2e951b2b94694891b1a02380c178837d0e2a1c3435a86ef151a119c6f44ae5915e456256ec91b1a020df445783c3037e071c9e78cd8923711d41e188af078a4c946c584791c060b641be87150e1a06fc0e38df70dde1b045d18bad06b60e0c6bb8ae5159a) (ReplayFast.packedGroup 6 0x1aee26f931708f21bba2e5c4b50702240a25ac20704063f1c104905f0026419c16788fd07f3190418742a1840e004c101801d011a56a410d82771216231c221890d054216ec10182072b3e3f4a150c0130406081c13cc5bb1e4d09de103838d1df201d4468421b803a02341048207002648c44708275040659340d5cf2701a316ec14e401391c20824101801d03f2081c150827707f209e425a81ab0d760234ad488bd064a1b2445d84a50e56522c12096630d361fc43f9905f1f8e3be43dd87e3111600ac96b92cd06ca1b1445b8907036203440ad93f707f609fc10d90750b96004a45ec5350542081c10183f9003a06ac35d808d1e4e16f42fa94ba8d772f4c0d584b504f209dc15088e11176090414d86ba91772404264895e8d93240c26489708d7706ac13c83f904ee0a8429a82070b7a41fc2d289a9134506ae29a81ab0b7a0a6c47082a10d92090410383f90a6a06ac2de92c5096a1aec45e820704060fe447082a10d9209047e385350356593c83e853f0b7a4b142cf820920be09dc34d9663096a13040fc872b2caa1fc43f987e30f6a222c9a9836504e21b14068815b00de00ac16e93f7228a084c10d92410f3e22ec3a348bd854223843648241040e0fe429a81ab0b7a4b142cf82031f8e082482f82770d3612d426087910e5659543f887f30f761ed444592d704e21b1403782dd034e043449c479192e2234421f896c8357238413a82070542080c1fc8f2701161b24120829d258a12d40d586bb914e25c20d5c8e105421b24120820707f209d41018f27011641fc14e92c504ee12d435d85a300de082482f869b2cc659543fc87f10ef61eec3f192d726a60d940d881ab01a2056c3c888a78a1a41e23c8c20704063f1c0fc899d117a237c4c980bd07f6009c01a801320e91b2613c8956896b09e44ab84b507f20a844708207048241ec364841920fd1b26103820307f2238415082411f8e082482f817304ee56a42d381991ec2032c16d8d4e896b09e41fc827705422384101801d040e12d4481890104821a6c0d6890d0d925334ad446c98d361cac5d4914d258512d625a827907f209dc15088e10d9225541208155259a1fac3f487e30f1e1f0444e95f91bee23444b992550f211b2625a83f904ee0a84470820325161fc43f987bb0fc61ed496686c9114e097426c9002914f0a84470827725161fc43dd87f30f6a1f8c96686c911161fe43c7827907f20824101801d0cf6186c47388a7011a59749bf91431265239e1fc82770cf6186c13c82a10406400ca52825b26fe24ca453c3f90542080c29a8207053616f420d8f268d9312d413c83f90542238429a820720f64b5c4ac86c920fe09c42de92552cb91b2613c82770542080c00e82070b4a56a44b0808d082a2eb225ac2a104ee0fe413c86c911c2240c48489010d3209049a9815d035a1fac3f487e3121a1fbc3e087f1096a4b5ca4583f1175a241a364c27907f209dc15088e10406081c364896f12ba1cac12092cb2ade09a47e346c984f20fe413b82a111c21a640ab86c912aa090496687eb0fd21f8c3c787ef0f822274afc84b51bee23441f88973175a1e4696b896c8d93055c1fc82770542080c103872b03b61e443cd427987f209dc15082090406081c92383732972058c13c86c9129a23fc0ed84c71c161e46acc92c08d931e44104820706ea1c141b98163248e09dc36484c1249a0c9682384c906491b26104820706e6058c663806f0f2209e413b872b02a60dd4349924707f21e6c364829b2ca51b2639592c30d9207a40f088a71216239c3fd80f907960d1c4874cc7998e1e46150827904ee1cac104820706e606e41ba87050d26058c92383f904060074046948b2b521fcc44586c90982146c3c890479212130c48547918d924f7c192c4c7133909e6104820706e6054c0b194b9248e0fe413b82a111c20f0400e820512de251c48184fd098e09e4468808d27ce01d494e8eeb06463c2213cc209040e0dcc0b1890304ee491c4b784c709fa52e44a383750d260fe41508203040a331c192966507f209dc150820704f241fc2d2829b12e509e647083f904ee0a841e0820904f20a6c4b987270b4a1b24855966d11390c96104820706e6058c037890304ee491c4b784c72972251c0dc815306ea1c1434983f911c20f04102841f0a36429c83d904712e20c9413c87290f21331e1fc82a1040614d41038cc71e4d0fe613b82a10412081c1cd83a52c260fe4481427785420824103897704ee0e041cc896507f2244213bc2a111c225dc10482072cde09044b2924706e652e40b189a102a6254c48884fd03b659c44a0833f04ee1fe41e4567184060824a40566f92ee082410282072056417c833831b12a6599c91689ab06a223e284cc9452cce258a13bc8e1078208241028207067e426481c9067064609dc0db56559402573c46f55038fe21eec3fc83c1012207944508327036d522e39595cf2516231a150c20904060a844899481861a11e418742a1923224acb2a948b11f64a2c3f9888b0412080c102913d2a06186c4099481122a248c1509247122d13a627481a2a91759bc48b892b2caa246410482052916244ca8182a110262452a45c2090406522a150c33f054159be104820707f1595648c8209040e59541ce837302c623eab36c32510b5540e29b820904060b2ca81537f8412)) (q (ReplayFast.packedGroup 6 0x3be419e88d9064e4aa4472432791c2171c3938209040e4a04a5d9457118e1c140dc832706f6233a19ec8e10b8e116c22092a913321c9c4b6801306fa573c3f892a913320cf495f8996867b082410282072976515c3838705037206ec19e837b1296530c4ac45018e9e457c6a0432782aa238404e850100260df4104820527ce23448a587f90fe2355c3dd93a502220a043228327067a23327f3c2412a7e4b327e3c013076a491c4708091078214d449188fb1256247c48c84fd0d32055c0ec928b0b9e1cac97487f10222216c3229503156e245277cd65b294d382e021935e9bef131cadd4143a9da0abc8a981429bab402416f8fd89adf02b40104cc788b24cc426d94f89813055c909883d29512eb621b95fe9753123c991865d05890006000800d01e91e663cc83dc9643004c1be890512d2500c3cd457789a2146c0dd93308aeb15dc28f857495cf0094604455b8ab6577a4d4c2390525268e1a69487274d267e95e867a932b461c2cc863093271af42d748a784120814453894692fb0fec10d4973931a260c24c897c92c325e4ad3898292b70824102922c929f1c1c2d9494d898a37520a2c1e10289251610182072b41249e49e84c31275248632c945a922f23844b48983268a25fa47fc1e507a123b6395957a85b30df416c48e7808a2b9a462c6a5293d0af629b82bc917b513400945ab815a16aa45dc02b236922e629f8cc48e67046c8cd46bb83d223122aec1211641138e39b873289ab0ea42ae44b589b253ca204c061100d0e362eb8408815709d447080aa87131c94a5f4387898e4a6a18ac4d9256d06160f08184857b197c15e42a18e564fe213cc1d7232506ae1a2948c80ff1cc403f41438e1e0cf2009c3150356004c27782070286082447082a10b96090482f8205205609e427b85bb25c2419c19b831b129d0c5647082a10b9609041038143002606ac27b86ba84f30fe40d5808b035609e48a283f903da030a0a1c1430356022c0a181ab2606004a13cc01309ea06aa10dc0a522e1050e0a1821b04f20e041bf831509fa05740f288e101220f041048205122649acb0488e912521cc41a883d10ff206dc0898115122a2e744904315828609e41bf838100260fe439d81ab1246138c320891284f3050c1fc8919070e24d40d5801304ef16ec27b95b28437050c7f388d08287082410380132462050c4b18955122e0e4cb0489328287082410380132462050c475895524d6086a0a1c1ab0412081c009923102861cbc13b4143862a082410380132462233c0a1827912890c561048207002648c41a8895484f308241038013246208145ce895b0c96045413c81ab04060c54499895526ba186c9f4431584f2077c1048207002648c49ce87f507a225520a1c2790412081c0099231119e077c101834912aa0f443fa9495028624ca13cc1ab0412081c0099231093e09de277895e843724cc1c9891683570e241048207002648c40d5890111c223ec12084b4835709dc1048207002648c447082750406007410d88c92cb202340d5421b84364a940094277871a02cc1048207002648c4101801d062a023413b8279122d09de26a8277071a086c45e815709fa23840ec80910412081c0099231078222e43ac81b711761fc43e187eb122a573c1e491cd0df60c6c45048b9841208144738915173a248408a88b891cf044c45cd38711d113561c680b3003a135404688b9002608241039231040a2514a278916917309dc45e83150436004c49185bb117122f6059801d011a23b226ac277071a0764059821b0412081c009923111c200741028b9d011a22f426a88bb09fe35bc4ad824112411356009873d11ce23b4491892109aa045492188e891db076447080910406081c03a95a90f65239e009873d0412081c918895d12b6135408a924311d522f6009873d0412081c91881552c82257245dc8e101220f0410482050eb206dc3f887c32b9e1bec398827f102659844b148b98e7a4b3a18ac8e101660c5213bc0b304ed22de4ba9667128d09de1048207002648c44aa88e1003a023448c824104ed0e3645b8383071a246245bc209040e004c918964d12a9229e91688ec8f6328048ee82808d9325540aa8902871308241038013246259c41c4421b8436172e29b85350a62543210dc21b11c20904150c209040e004c91889568437086c49282a10436082410380132462238410185cb01660a6c48c88fb124e59342e387b120be3f1c3f887bb04fe02648338e6f059e551a2e5c209040e004c91888e1123223ec464964d02aa024450092650fe10fe6470831584ea0a72150c21b0412081c0099231122d086e1048207002648c4470820303f20a8445c895f12aa593410d8a0120be3f1c05987f10f760a6c4b085c704fe026404a8e6f004e01343af87470196034c7b0846f20ed0a8610382030b960e347e3820920be0a84009831520ce0b3c1fc893c862b0e3418a806f261e25fc103801309be1aee453907a862b081c1c6829b0026080c79386c912e60c544b786a50d7610f44b64315840e082482f815500261a7c262836520f61fac371878f21020c546d046c9840e0e3414d82032b5207740aa801311c2081450093450fe21f8c1b286930dfe22dc35d86c9133d1aee77c84df0d7641ec0bb8f60916f238450087f10f764b5c14d8203040a2654364d45d0bc1) (q (ReplayFast.packedGroup 6 0x4d4c958893a819f2384048832700260df400e8159248a0eb40468323019e23ec4808241025e573c3f887bb0fc609fc9a986ff12124ae40a9927e825f004c1d687350e622434487857f0c7a1a32067c5cb0026056492283ad003a0234191815b064e033c1af87f9025e054c0ab927f12b90d7e009837d2b9e28041e4873112be258c84c80f9068a23aa097c07511c20244009837d07821e3c3bd817d115a039422d81b7025e053447540cf80ea0cf40098159248a0eb400e808d0646056c470809106fa0f041048203040e09040aa87b31d9e3bd466188a70a861e3c3bd81b702fa22b4067812f27890c8e0ad88e101220f041048205040e2464364890312aa01d412088a719863bd477281b70646044419a894682b707940ec890282b30c940ac81e512ed056619288e104ea004c0ac8965248e0e9c14e89a11222055c495807509fa25dc470809100260df41e0815b115a0d7c3fc878f036e05f46c4812f134e147447c435f80260df410182052b9e1cc499f89aa82b72684488892b00ea25dc009837d0eee1de43c687f71b12573c4d38731257e26aa0acc32512560cf44708091064e09041af815502b605740ac8911134225dc1fc84d70eea1de43dd87f704fe1becaf844d7802625dc4708241117e02441be81f90baa135c4d38a010fe21fcc3dd87b504f619143d980bd04da009c01a85368c8b01bc1fd864486bf23841208091114e116c47083c1041208140db811106be0cd44a9435f840a081c1af88b7863a0c8c81448a791c20904009837d0f861fac41dc27f0dfe4ae21afc01306fa23841e08209040a081c1af90270fd61e2e0db832120b90c9619288d48c8b138445b43258d6a0cf4193801307f219143c5883b076a491c192483b802620ec92383a7124d20ee2ea84c1003214c4453883a916f45c40e281bd2cad229e1fd8165097211641f684328f170fe432286b5067a0c9c009878b114e491c27083fb255e0ec4349896900260df4104820303ca1cac8a592c30fe6167c44584210d8e24e445b48a7802624dc1d3883b803e006400e891d122e255a3c5c645120a004c35a83b5248e172c03a878b12e225bc394815716411e2e03a924725be25fa322c5e3064e108c009837d003a4b146f7808d0c8a246447d892303ca1cac8a592df098e1a643fc87f325861fbc445928322f225d2322c7431bde4b142ea8645120625bc0ab84c72bf21e2c41d928307e257bc8b8464580261ad41da83b906fa0824101820703ca1cac8a587f90fe61e3c4458645121201d445391290306039445e81530d260dea45ec6c7116f186c18948a78e86229a322c1e500260df43a186452582229e26085148c8b167cb1a80b925be241229bc7570f4e55fa19ec3f9067a082410285370c8a1a1c45b88a7069a23dc9168950916f0c641a189588d0f15fc3464645869e0d041a588b68a6f172c4c8868728021c3c00983ab05960fe44cb83270baa0cf496288bd0bf2167c29b899100260eac1fc82cb132e0c9c2ea85f90c8a167c923899100260eaca00869303ce004c1be896912fe54b44c748bd87f2082410285670afe0cdc4c18907131a18844c7468791c21a1c12089568d0f0cf448f4537934e14dc31086871349191616583f9132e234400988e5117a0ec49628693248e237c46e81e90c89265e382873b1179191619383f90baa130c32249918596004c1fc83b9067a0ebc353873b2a0125e67698f1f05ba3c1a4bad42f22be469a4b6c2f31ed525664a8833f12e9252e32c868a9293098c8124939802600746b6491f8412080c103905d1f8a0b74839490b893a4a8a46cc1eb24ee04248ff4791898e302219ec79111b24afc19e48d98f22186c165832700261cfc2bf91b30b3e1b9495f853711b22394b3383b90762234446684f324e20cfca3488dc91b3186c193873f0afe46cc2cf80130dca4afc29b81e7064e1cfc8d980130b3e0df41dc83b109e649c44bf898f1ac225a229bc01306fa14dc29a853111be535c4d38971117a1cacafa86931a651e4630d82cb002614dc104820723ea190c36886db0f22238413a88d905390cf619e898891b30c9c29b82090032081429885d50bf2159c46c8b9d1306241e4b4801306fa1cdc50087f5112626344a4834d2b45236628483ed0872072c0e883352b791e462778790867b23542218982864f0c9c4c4833d11aa4b144bc843f13050cf619e801d011a0b2c00983b9075e007429a9247081616ec2788420867b235419380130412081c19e893f127210fc49e92c507721e461d78519037257da19ec3f90026236492283ad12f21cec46a843f120e242c19e94bb0f210cf646a843f03ca0cf2485c73b2976257a483c73b2976249219ec01306fa238419e82410dee4b5c3de87e525724d4c0aa89092c86242a46cc8d5002623641d38907133225dc4b2892b087e079419e89a70e46471a483c979258a235421f8791124a257c0f2872b0679236646a88d9120e10fcb34890a91b3235446c8999087e59a44d348d991aa236421f801306fa247c923894b0ff2522cb34879092970764009837d0f1e252c48c896f00ea131c92b494b9f8e01d496f96691339247e1da801291b3235400983b5248e247c483899912da57644c8464591a21cac009837d22961fcc445958d2412167c471857f0bf10cf6009837d11c20904514914a864f) (ReplayFast.packedGroup 6 0x11c4306864489ff036c38c870b0d121ddc27f809b192a32cc174867317721e2408592228eef13fc06d81cf03821ddc6ae81470f13036c38585030a0e1c64347936119491dde64384ff81b61ddc14c809b0a1e11e427f87b103a6073c281850703820724282814f09064d8455e8ac11b4a34ac70284c305d21e24ad647b181b61c2c38c868e8eef036c38587190d1e1dda3cac0cb05a203d23bbc0e50eee1e5453d81c1039e051c01280db0136074c281850703924d846c68da501960b4407a8783111a11b470285ff19a51e560e081cf028e036c38585030a0e1c6434793611bd51dde072844d0eee073c06d8451043207040728147047a1304666478da2de208463d47138056084a322ccd5018a35ec17e82c48b9709743a7447199aa03cc06685ca885b0c6c6ee40db8e321c2c28385030392074c0e781c101b63694238814b26c21a2c31f938d19ee33c46ce84c10a0a1ec4a9d81a10476346c16d842d1b0911c667880db1b3a07240e981cf0382369411c8d470e320cec38586450d1611c48a48da31b0a11fc3d98805277d191606d81c903a6073c0e0871d1b49036e11c80db0c8a1c4c38c878d271a1c723c6c5030a0a1ec40848aa91556130c558471d839e140c28381c1029e4d82389c719039e0cec38585030a0e04b49b0868b271a18fc28185070a0a54ec1a08be309362f7a322c0db0c8a04ec0a08c828c8b1c64283850301b607040e7814b26c24e3467884c10392141452081a10476191468f84110f29191626081c90382140c38c8507039e052c9b0938d0a0a29040d0870b0d1618fc56182e7059e33ec679842da3c2104432240db847233c426081cf0a0607040e485051b92355406d814b085a08ec69587131c0217cc3ba8a410342022c412871c8e27340c173802d0a0e1414abf879f0f4e456c3c18039063636348f08deb019a1dd407a442d8e324e3406d81c1039e052c11c833b085a1904418442d99e2372426087130e161e3437540db8e3208ec695842d08f21ad49c687eb1c0a1604174852f194a036c0138d311bd510b6072823919e2372438c870b1a5611e4345842d0be658a2418c1d3039e140c28381c103924d845348da4905b18fc345477583a6073c0e081c90ee91fae26087130e1653ea3d9c47f237d1ec628185052826287426284c3161d191628185070c8a10946ed8dd70a1a11fc62046458a0614142848c37186a143432247958a0614246918d2b084a143461b478d883a07040e980c30982072420e81c10342103c3c685030a0a14249cf850d0b76504a3c6c4c1039207040d085091a06336c6ed8177084a2c0a3c5c54505ba563a216c70b0e26130437585030a0e10b4685846f1be6380423f878d0f1510b60fd85430e161c4c26086eb0a06141c2168d0f1c0a11bc3c58df508fe1e363c684c318811e362838505187d10b61e985050d7a1e2c6aa8d030aa211bc6f585fd189e19146c884111af210b42c391ac8f17140c2868c548ef30bbc133820f0f4a1e8c43d88730c5718ac29491ec8eef130423d4315862a2c3a3bacda5194a04dc681471d8e3a074c4d4829c8eaf07a424c864b13451cd604e85cf0f611bee8e6930d245510b621686fb1b22472469b82631a2d1bee5b482690df510b66728cbb19ae0974253842c8df7348c2538d268d931e5495c46459bb6129c6f545cb82f236e229bc76715cd056601b815889ff14f429f8d3a89fb13c431d8b3e89af0d3c97a43f98e2e1c242ed85d705461a2a18ad54f15f105960b2831487bf17d4b0c435f9e86096c84b433d8b6e14e2193c50508be18f439c86a50dd61c84192c5b92bd90c8e183963a854718cc29c41f99876127c552415b832a460a0acc47f0272033425088310e9220841ef412f815202b407f40d185d604dc23040cf9752048c24840958b8e178203bc33d00260df44708325019e23944659245075a234446788c71192076c0aa80770fd61fe492792b880ef238409780950132033c19e88cb00260c9447283ad118e491446781551192090446881db003a023445a837d0412080c0fc8205040e1e3c416815901a201dc15180d3119a2e744ad966711b6230c24288e281a3033c19288e5067a232c46488e1248a233c12082750412080c1038fc3053a09a42dd906280ef07e4067832511ca004c19e88cb11920eb44638207040608241be88b5003a023446881db11c24914467824102aa04bc04c809502b201dc3ab87cb0f5e1d1c3cf820502b60c8c109852305560344acd831b205d0346067832511ca238413a80d086470cf406788cb064a239446488e1248a233c12082750406081c0688fd282b7080c10282070b3e09a47dc89450636383411241599d9e3bd40be80e5005a032c5b287471e061e7cabf412f819e0cf44658013064a23941d688c7248a233c0aa88c9114e238412088d103b60f041048205040e04bc4668159204e359c3c5415991c20f04102820702b222dc0db4159840a081c69f831b1ad504be067833d1196004c19288e5075a231c92288cf02aa232445388d103b623841e08209040a2e7419a88db022213fc0db40cf864a0cf419380cf128224d409787350e6224fc5dc85d50afe1eda097c91300260df410482072b9e1fe43f8878f0fc604bc47e83af00ea491cafb893b02a606e46c49129127a1304598412f9226238400983ab1266)))) (q (q (ReplayFast.packedGroup 6 0xc4a4afcbef185a46ba4aecc21068a2faa4acd3cd067615542c0495592aa2d3a4abc7150979255621f8b5492a7151467e495192a23dfc2338f8292a311d423790de919b10944664947a5f230da4a2d1b713252336622850d119a30da4a0cc15068e2f8a49fc57f127b4afc9cf493ba2aa124249cc591298924d60159438926717f49d7492b810e0082493c2690b0a2aca04dc09b177111fe318847e901716144054923981e110460b491f8c8a0b1248ec3b12cae0ed2471c8e3123a3cac12d9082923b09741348efa922f165c20545af8d8616ba489c9ff17f210fc5fe45b18b0e16c2488c10b0621243e4fd843f17b9243621f8b82920f556c5014905943630f421f8c5492070c6c89949018d5212f247ec0cd02ee00a43c6877d01ed23ee462817091f3099c47bc2651e6923ae5b582f305b642d2201c4030971239616d82e72139238e76b900b04c63f2246fcfcf1dba098c80e48dd976e2ebc21e8bb491b709747f648d596b22d4424c8b5491a313242618b06919f05ac0b38020891b123497948cd8a2e14540dd939691974e2406148c9878a04740ea48c78b8e2dc2461c0fd015522fe05c8ea285ab0b546ea8f4a917b1164a8f48b781560a4a45ac28315c910b6169842c915b010401e81d491573e5c87d8ea1191a1d7c3a48025026e441c65f8d5f220211b488a48a78a7a455a419c83304764442419d15910660b2c453886b10da1d9c3ad90cb1d4205041aa8235209600d418d8ae721564d3c7cb48a7a2b2432c41988ab222a14f42b9854f114d22ae41982cb0ffe0c047cb90ab027622ac3ef87671d42009457888a691570d5418d88a7846a412a419c677219520c60c381d4905f17548b88437299d20a603381d48f63075497287b08d1f19643474805900a20a40a081391e9120a6726813b1c612016ac18e528097012c705455b8096156a1efc04b07bd1fae02589948f63012c8e9458b8096162a369c04b0da51e260258df88eff012cb2344978096125a3bbc04b2bb91dd602595308c1f012c3074753809657ea390c04b226d1c7602596028e33012c8c6470b80964462329c04b23ed191602592d88c53012c9a5460b80964ad22d0c04b239d143e025919e8a13012c45545078096487a281c04b23cd13fe02591868913012c8e540d580960352241c04b22d51206025872083ab012c0ea447fabda1a2a238c437171d11a60258e0b07d5115602582050d9e1b642dc921f0a71114601280b9133510ae572926e879f14941fa42998bce469211bc60d2861070602c875281b7356c6f0409b976a12645d840739c1e10946e788028097036c03984730096329404d8cb28097012c38c870b09021a2c38e404b89020704025802708a2036c0398e050a8a084c3d384750f060a6468180012725074e0068c60809708dc025846919d5012e11b8c87004a34ac0e0814108a20f3c6938cf90efa1dfc3a4869110662bc4025409b846e321c2a2845101b601cc23a84671906328401685fd019a074c22a847f193a33c404d41d3819a17f4228882910421e1444380f526da18a204dc09b199619c470841cf804e38420e4cc1109362a5a0e0c1c1039e142464a82371a36074c0e4842b1aca3692215c02708a210ac3b28781079e508c6d1442b804e0f6ca058c76846f13fc0e481d3046e073c0e083cf1b46369464a8451004a359406680f50efe1a44a058ae7006a31da1e7c0db08ce01ca14cc1410ee908de11d84810136120c14c84810e321c2c344809b046e317c22880db00e6073c2158137004a2a8452e83cf08e2370417c83391b2e2a2c065831b01ea31cc3bf8691191911c61cc839b148e13d456343cf98be120438c870b0d12140c14c842b026e2a845608a5d0a0e2ae4012809b01b601cc0e7853d01a24864639821906762a2c1908653091220bc3fd83cf09e22b1a215c471046a10aa238c09b090232cc29e8ccb05321c643858689046e317c22880db00e6073c10c81fd0676360c2828c9108e20be41eb85fd1932585c5168887111a1e743c185a1287e32c420f8c7e8a0b17fc18d946d22ce585a11bcc5f090211440e7870b0e321a2c5dc8a6909060cec11b809a88e3141c2828c9123c232821edc02719bd012e6568471006e0f6c02584a088a31144165850f22b2346a287c451090236dc179850981b601cc23a8cf689ff08ec14c447793660cfc4db4451a8de1142238cd2708fe32b2228c45108ee11a606d847500e5114623880db00e611a40e7850703821424228814b09fe48dc2878d0319fe33ec641847f02822a9a287c47108a2036c03981c1039e052c234850705ce34ac6938cad1aca11fc55344ff99de0b9c689447188e211dc240c0db08e601ca23bc4771a760bac675447785ce0ba468744718e321144385868b0e32073c10c833b18be29fa228c0db08ee01ca06dc50f08e2036c22882191aba08f2238c50f0f62036c6ae8471025a140c283848109fe4d8470282e91a55120628787b101b6026c2418bb9021a1ec428184808a1f11c406d850f09fe04ec3ba44ff88e204b406d81d3039e1c2c28185070382072438c868f0c1511c606d81d3039e1c2c28185070382072438c847109fe0394347814b0c174d846d244ff81b6366c27f447181b613fc6cd8719039e036c27f845104320cec04d87770a7e331417393c50f4e03143c1860b1af6) (ReplayFast.packedGroup 6 0x2fec19d4415882a167287dcff121ce3c5c06dc02b01b5437e9838b58a17f17442e982a328a9141e0048506a1572d6c5a18ad125be2d4a4cec99d0761429e29e8a8a91a3504c4688b0f098a313a84ec1f50185255e0e38956a1333b7412f8fcea12f099412c8efea11b43147f882651e2d420e0e1806d22a5068e00992e5034541fe1579428a0f70abc1b95077a17e3a147f5959d219141d678895191fd53c8e83d8f2304b6400a77ed59720ea3bf412c8edaa0eb097c1328fcc959702745654d5d8e5247c238cc08b03da476cab2928501861c646ae50638116417e9428cf2a08f0ee41da902f855e4a82815c7312add40a65de9339002a0fba24bc4972c6d197632e8c82a04f01b4972816b0769402e1e181d49fa718ecaf24ee59dca099c772825d20f93f2639d85f90e22564a738ce711cad3f1e013938e99ff065c67f83b89ce71c3438f85f88f57153c3d594269ce339c47394fb9804a2a2a795d0671fd609748654f278e0e510a781c52d07dd3bee1da83b9055e0dea77cc25d04d23c0277bc26320f93bd61cd925e9d9f14fc7674e499dea39241308e4e9deb09741338e6e9dcb56fc7e84ed7831a0da41da4ecf804e520a73dc2fd1aa533fe17d8cfe9b7b3c9c6de825f04ca3f4a47ccedb11f23c82068c02501a139c612c8ea09c2355e48464e0ba2aa454c6e04e05a086434c86d8e018b12016c21294251c1d37e68388259219537d623a84209be7098c1348d1491ef441c47b90169bd7388c72682691d2537861328f1c9bb7099c1348f109baf3b7c1318fd09bab0f0c1b384ff0625373e17c8cee9b93566c6e482632b553726769825d1ded370e8748e7b1fe137062aa866697cf2f9c60d838f17e536e639d86ec97cf0e6c1c08c0296032f9c5578a81068e2a5a1d0c393073e0e845804db78b6a47546784be7a83a0d141a88be69b474cb41194d7f9afe01426ceca9d29c230a26cdcab1152e28f496f8aa89b2f04ec0a08e349b23330c19c4cd399864a82666ccd3199936361da95290771362603394889b0b0d9c16185331b8d35ee00d824e9af3019c12a4d6b8da21dda66ac37b0d5633526b3c591104a350caf686df0d1535962c095c10dbe1b543bb4d5f855e0ed26aec09f02bd356e38b96309aab1994a9e4d478d561abc6e54d3f9b8a140a69dc5572659320e1e184810912320a69bc71b039a1252699c59d2c41349e3878d269a63032c2ff88b122ce2f2a650cca10f112bee2648afa9a57162c2de4d038b32340a693c59d1985348ea4b8aac99df1ac4a4e471d99de1c7268fd4050b79346e2dc8cc29a2f1d4c3214d138a6a16f2687d18300c20e9c1274d0b9a22465c9434d0386de094267fc37b076933f61ff917099f7306c5d28621183133de02583ec99e707b40d046e18dae1b82645cc8b037a533c296872098c314fc6304cf199861202677c70f06d60ce2675c3b508be0eba673cff91fae0b7c7a44cb19fee32c47c34ce58cb612aa66fc7390e3906ae10c81aa819f06a40674cdb8b1a320e355853896d74b6c330853893d3130c8f748eb96d623ac901901893cf27a44d8834513cd2f6e5ed8c3097ab2f546418c28936f078c4db4cd797ae515215fc2bf06f633563578538988b3114722813b1d5d2e669b88b9899a72e5470c813b1c4d1b863708480999b2e547114ccb9e2e19c478d40ef81de33840284cc38cc6197c29c4cbfa62612f265dc255196714cc16445978b2e1202658c2db214532b615183128c53164429c412b8c5206440c4812a994b0db40338e0699430db40ea41c98392305264ec6d50dbe12021a1cbcd0686306264cd2f10de1320e1a48a9c95470e9455148c3837a072c46181469883310461fc141187d123622f94ee8087010c2464b7b8b1616f422f8c5e94cf320c53391130cea4412533c6730cee442251fcb7b068a299a07bca3f01ed22ae45590ca992b57b43444c9180ea2be2643c1012711320e86690c90ce2431212bc6730a7a095a63fcc4521d12fbe5f7870f095531ee3538bee98ef0184a14824e98e7017c0464bdb97b60d2455149d19a2242fa4e3c9d1138d29ae5358f2498bf2b0c2de4c45828204dc7d54c419c7604ec74d4c3f826e3e4258ece85163a431261ace71026e3d8a616c21900121914199858b0a7122ae455911098433a742338e98906720cc8834c09843200240ea91530e412fbe31e8beb8e721bb20c2c73703092f7e0e281bd03452ea638787050d112a865b88aa115f12dc61cd8399161d2836286900293a30e6c4e849c7938e0e945064b6996160e6460b451f8ebe147c6e14b3185ce4f12095c12b03a92c8686682f31ef12b0eaf6850295731b643a94aa1874a306a545c0350a9e373253fd507272129ee175900894d719cc7944a2996fe29941a88b8a943b141c11949d5abda516a4d9c0d9004126ae06080bf03a9269e0ab8699262126964d28ee10a763b7a4d2c53f0a863cfa4d1ca6b27f926860458996933b07b40b181a0919b3e047bf8f831ef623347be499b94e60b0c09089589333475437549978c7e339a4cad1512341264e4fd8a19068e280a4c8cb37164a2ca41a38bb8931f275c4ea834713c125564aa89d893070ee4a51831292ff11cc18b497799da2ee24bad32111a925c622f8502896f1aa425b496f85ce0bac80c496580521e0c3b89470920704ec4814963a7b6)) (q (ReplayFast.packedGroup 6 0x4c445dc535d91860a4a9a9c3fd12a94c465cb83471749334666887a28eeb1dd40464aa395464c4451d4aa387322a8a068c6730a7a03425e3c349178d0da61b4833493cf0fb467b801502e111de23b89e6a6972f9c5a18b3d070a2d6a911caa124454cfe17c93c299330a6c03b8c98a3bb4bc48dc4341a76a477454b834117993c367a18ef104ae3c3285fd0bf0bf132466488a02a65b45c463a80ad07d94ca6a5890f70d8243ba990cc1b15620d145f453138e5658f2988c39b14914c3ea0b8a52a3370a6c03b90bf2c2939c67248e70824f049c8cd51e783ce4f027eacfd52a12479c5dc519b815a555a841c3a123353fb69b78c1495d328641a889b8947328e45748a3b06922bfa7ead4a118313f16a578b009f7b0d447ea89b89e57241c60a4e0184ba323a614c337066a330c0e5858f21052f6e0e5908293c30e941cc8bda93af275c4f0835113592b063228753062129d653a8c2915822a72614c34f069630a26e7cdcf07712e9e9e583a722b129d65dc8ba706a229d2560c34d1581040e08181870096008232ec29b00ee4fc432e921c9bc33fb47e28fbd1c023fba6c7cd8f1bc23caa986c29b00ee4c1e2f985b713a9464e8c98316a6070f8c0105217a42e15c297dc6350a711f862a187e104294bd674a82f31c71396672c82e905a6392a72cce83059e3962979c30f28220c5a974ce8d21d23fc487590e5004e25162a1894504214b9e1fe9170a56b161c647403f807e591252ac44114a91f6e1ab87db04254aae39e92aa95df2bbc78d40a3814642721f4d5ff07d147e61cc8a6696bf2d7c95a501185960ee23f5c2070fd52b362c38ab28a1f081c0308acd22a2143a7e5c1bd23f13b667e58ed904c6404252dcdfb2bc9093612682928877177c21d80af2ba117362e681dc94b329649be8a5aa5cb179c2ba52db8e1614e296cccc306750fa6a5783e707d2157c19d519fa7fe50ca83cc5df233d3f3619b8043066938467e68e1104ce097483c4fcd9f9a405a8cfc0af05253f5621f8aa49cfb092c73e4df999860cda4a4cee312923f526f0c26104ce3f126edc5950b3213fa6b3c2071acd363e6fc8ff68c4f189c8cf8de11fed18b655685a515610b268e582c88c4f467c6ed8d8e8a4718b4291862699c3338407952d58b4a1c9c6fb4d5d89b24c52665cccb1e3d120e05f848290a716940f1872f099209e41d292fb1aba214c33986ff1c2d4b3e03092cb850e54ba961c3fd25793f367e6826120014af6631821aa5730a6c4f552b79d1e1af47494b5f96be4004172901896432c847f552b59fe2431417790eaa563472c163519f9e223fac13490ca9b3b467c6ce4c7598c610ca613d52107a2309c63a52a384ca3cfa94ed56b22214a6e29985bca4db49b41f6527f983630542618c129b7b4f940769208879b0e741e648f9a74657345dd48f791ee36f447c496582ee259293bcbab052539f605586cc9b7b09ac73e42d9ab5236f216ac2d905a949b6359855aa4d71b643678cf0915f1c94457490b8386242a15fc167057d49960ca818d03a9495e1e291cb2651349e38b8d26a4ab00848e5c0dd239510062008170a49f43d416e90a09bdb1d046f652479f0a3fd416d90a0a017162c36785bc945f14fc96a821093eb553430680df81be037480582c293e7134c5174597948a23741a593e48b27164c2cb49ed98c658923aec9f50eba27b421e89f28c6318c4a2a52458a0632740095243878a196c2c54497a4da125a918cb5114a612745ac4c958e723252911d1571685487e39c86ee99e30f146784fa79e6205d47d3521986e2506c16442a38546356a6afc3171abe0c4a909c7170e2218646315209a6ca2c228d5c39d17e52c6625595c0962b05cc9e949cf962a273c21f8b1887471cc41d1518d99862132645cd1b14ff117c64e490b8376067a14cc53b05311416175850487470d4448543a187420e8a146c28d1915123614d848c935317b453f45cb8a86172a45ec5df13511ab630a918c83bb07748d544038d5a22f20b6c16d0805333e08e8d50867b480c19e41238246333a901c29b00ed141e10c8506a32b07648ca474b83fa1d2a8ffc98d2aa9246e1df891a818f0efc0635129873244a2559c269156547de0f595daa3eb539c9bd51f18026562a8f7c2ed05de3e225a5cad71695364619c94e722a524066c8820506692136a73884c897f12fc2338900a3cf0d2c5574bd598b62ac41a88c1a86870d0c19f92e6931b2634aa888ee950f2a1c5ea51dda76a0cfc1a58a80a3a72f8c55583451829473e5eb868aa397037c0ea51c9a8724b748d351b580264e228d7c73f0d110dde3068376a35b0ad41b943cd83b61cac1e651a5a2aa124a8d0c3831805467ea5a8a96a3372b8c5d2839d1775450e5a18b59069a2caa5b6cb5916860d1c59a492991d224a41a8891896d7532c52e950516952d861a88b60968f29645b68351168d2c9e5b58480865b1934196438b87162c9a1d1d14307462d3244fc1e1072e227a52fca5f168d464e18983a9059146361b582c2946b28d45285187855e2efa56bcad7073a2dca6dcc6a71b7145ae38886f094bf531c5b74a3594be0e7451a516783da022c061515796b645361ce8ad0a2870e5c1ca8ad8a26f56d437651338e620f2a699c70f1a6503f607e8020a233294c5aa849b16a117462e885d30c614426b2f83b8a203) (q (ReplayFast.packedGroup 6 0xc945f54dbd83e20a6c6de54c798ee058c9e554c3883a106c37954bf883a5652a5dc4f1167d52e60308b8e95af30541cc8b08874b2b5c61883a515fd4de60f8829b26f2127c9f254b5ab82344c4128cd4a9632c3460c8c4d25be316a896cc171616312c96f8c58a037406c89651b58bce2a2a215c42b19dd2c165868b05093a28f252cc1f1053629620cdc54f0449062e0cd91b5031552ae37e86789953533c6548788a953150cac08cc0a94f156c1f654a5806a3a12a25c29b1ab20a5440444fb89f64872a1fcc5b18360d1c5f44ddf8732482220bc4171bbe45c2022c205008a0082848d06d1fe60974877501ba036097484851cba9ba318a8a8c013287d26a614d82950afa26a462f4cbb9c3a388412b8e2e965b09ac7274721843200248b992010e412ca617e8cd49593420c5968ac9244e2ca258fc06723960dc465d473380ce0dc4a2592b083e34acc58f81f10e66004c8a8814e873f0e7c5688395168545460439150873f0e4c1cf8af88e67053408583af078607c458f87331f9647ec2d09109010e26caa51d339221152865da8ba517662cac4a68ae2a93f2efc412538d85d6502227ec4fd27193c0e1278251002a3c0aa4ec29515c9402e38787052015052e8a880ff029552568768f8502ee3c6a58fc1f12aca053a56bcad707360e6458f4cb386ce32cca6253698a8a2f6284ac53f0a7a14ec8124ef984d63b7a6ebd0951bae3be484a4d3382ee133a56ac3b9075e13c435395e492e707548e58d32823f047c4b988d102da454254ed36915a9247e31f83b88d771aec48f4a078d762a740ef8a06a577072c0718d6e984b09747824a9d8d76247c54e4afb95f6309260fc01b08ba4692067d323019d30769559281077128160f592ba936f281460f84431839247e0f389b685830b0448f545d8312043a3bfc6630efd2a0e5418a98a69347ec7e5806c99a7334c9af52618a0e08ca8a0c1e524c202f2570cae11771334e6168cd2a03f57b48d74b218e2212f24eac5f313a90b968a08b2105ca0b8480f5219a04e2f3c89e83c30c89461e7ca8f4b1ec238ec762853f1a09455e29f8d4e9b6f1d9c006804e93bf0f146db495d93be25723bcc6bf0ef1420691c955ea04f4d2453d4d3380ce486215fc01f057d059690181648d1f1d0434748bd8e5657ca126c0a704990a360e2828c8b2b02bc45e42918b2a0a424d9c209136518a61038628931301dc14d898896f700548134a2d85362dea4cdc60d1335087e16f821e8f3314f451643d387a61e62354c7171a6512fe35484be9b6f1cec6db41a383da068a4bac97521bd35ae36d8d6a934f131c4d34c09840a3022616c20918591de62a08778864f137c1934b718752461a5b7cb7122ad17062e085c30f392d9e8408f2895ab2dbc5b384c715a9426621b89daa12f49bc352931d1c0d4206840825b20112f6e53d946322792f3e53d948522792e065ed92d896bb360c4f0c9e114710ace1598cc306762eacaeb4a3f894e430a4efc351179d277651f8b8093b7277c4ed8b5d13b93c8e84b90991e452c4e661945c939f4ed4a7749cb939e2c4c22189caa91b51b40bd81791d85272e4e789cb1625522e54389f90886257aa44d4790396302a597c227116d2b265978ac909922cb2a43d2cb0901520e2c785bca8e3164491d546d9ef2431c0bb8f10a8bb2f6c19c54579ade45c25dfc591177e4b1aa27c567289b086411e5439844e0a72148c291299d4e5e45b829ca12f425c79151ef844e52ba887c673114d2c8680182e9221d29ee590943923de29ec7a551ef85ca0b8c7a94b21964247bc7fc82f11e9148e638393968a4748e4291544383ce53428a0d141218d50fe66d8378a8730b9c17082e91f3150c608e8ab799862adaa12d0f121ca19c48765423845e0cea570cae106a228daa0ecd1104794fde21984350e124fda45fc8bf1e51506e8b884350bb60fb2a0bc61701c250420c9c193176d504e5848b05093628f2a08cd6f2807318c8b85401a9320682581c9c9161611045814791889a1e429ffc70729554fe6aff8437234133a6696817719d133f66b7843885830f0c1604a09804235bc67e47c98abe1f22502ca051411083e5bc820ea7ef06f428d4103831e040a502ca05140d4fa630a8378a7cf13cc8a353df8d9e1b643bb53d399c2013a95dc013257647da8d5c591040e158c6888cdb19e1468694391911a211ff65dd8ba5176a1ff45714391838a06f40cf4315862a46848d5835907220c529e7cc1718b20e7458553c3a00219c48044a05887a110c50253c198b2315421e8c3c983b110460e4d6f815235ba9dfc03d08714ed638493cea46b1c1c91a49cb887a272a9d7d3970925064e4f584431769062e0c9818b03a91bbe8ea86eea74f545c24351a1a342306a9d1c7070e1e1c5c59352bb834a058495d539da2ba00e2589c9cf139a110458953978e1e1c5c38d8b2681bf037c162538fa6aa4a1c83c537fa0063d2c0bb8ed4a26f1cec89b49419282314a513ca2700a14dee9bd8bb4a6fb30ec1a38bdca6f7314c1a68c14a42f2c2421f8b02963700d42a7921694bf2c6c52f536f95d60d1c586536d860a0532615c6771e812c6e58d8c2b074a2bf258dc39b07322c6a9b2c31b0d7e2ce2376d1d50dd9326639d8c98a6bf330c9485311876a0bec6774829825e4a4a1a1c343262101960328828a623) (ReplayFast.packedGroup 6 0xb5437d81731d061c860248fe9231656b237dc465009203ec16a81f1215a08e485d8fe91d0656b43d18873083a106c8c190bd216e419436185ca81f707c423290ad047242ec0248fe901f602348c1806320ca42c412c8ad11d0601247f482590a7e51843cf87a322ca21cc6b187ae81f703ec85d82050092364c0f58187020e22b4a14802100ba232485a868d204e429433b8bb881f707c407d84ac88cb01247f486fb08ca07c439081972306419412e87af883a42f2390c46503e242947418239217608140248fe91eee0c4c45c87a70ece323485785631a221c849508195053a1c1c38b83b913be17e2232d0a5047242ec0248fe91d060df429f83f71eee0c4c45c82e7026e1e9c3d287670fba32348578d1111ce0c64538835306aa192c3988677280e01440198b932b9d0fde0248fe91b261e0416595ad0f3e1e9c8b78767082211d42378465216242dc8598d6d083a129c02a83f721791e060cb848328fd1bee0248fe9047242ec74194610f4e1d9c37d8f77214a0c4c1738137191a292c85792932402158c4738721246e0654a5c91088df708e485d82191d0612ae0cb837d00923fa4a30879f0f4e45948b7876708ca02348c1806320ca42c46a08de311321bec8fe446581664294209c4ab00a1015e02c8057082642c2024c04922b1104e45a90648093104c7878049217a1194856826b062211d485b86f30d8605eca8e8ad88dd302e48da4413846a104c232c4651095104e81b841300920c44856829b016642f4852823b21763a0c29d854f0bce325c6bf886308ea456c85b86f3284e1b0c1a28c2e88cb012485e90a508ca3a0a209ce8308263ddc02490bd214a11960128137047608d485d90370a9e00d40279215192d104e0868049217a0c14856918320ca09845688c7306e6012485e8305215a098423a94c3216e1b0c5a0838316990126024841d1e1d0126165841320ca012412f90ad10963a0c8528137046a40dc47e87650f02106485b817701e501268528465009208ec11a8e83217640dc374884b053a09d4a1987af0ece23f605c8d748dd3119411a8049082642b41888475216e273c0bd8ad102024e5a024c41320ca429411a8e83206e00d402484ab828242d2024c023016601243b1876f27f91196232841300de080c11a8c2888cb119439f85f30bde2302232c29b214a55ec4c74413a14a080c2c8846509560a6c209964f046a3a0c80f8df909d702e44c744138956104c0339377052e4b1a255c465104a12ac42583ad0dd22b440bb90b6895720942788311215a209485284650b2201bc1018d93216e273c91a817b15a231748a38ab71b06317c2be84aa8827119403793391c0e23f4412933726ee0ea456881b9038a42b40bd90b7082613ac061909891fb0a5c99c44658b2228148568d8908ca4ce470382970e974ddc41244659d0608d481b8035047642ec2a78a05215a212c2c88d890046080c6c98055003601ac85883d511fa09d414b82870e96209406684190dbe1b54928846491fb01ac858801b140a42b442585911b120b2c1018d93258e340c9bb85bd0bea17bc20c90b7097a23f4232c46521652816741859100de4294101837d062208ec11a90bb1bf2486c02a8015196e527c5df829b0bea17bc23a88c1017227e450289c6996f08d481b8e83004609d4a1987af08321dc485b817b196d486e1be859124764ce470392cb052a0a5c4128419081e4cdc90d90b722e206e428c817b139555ee05c8e82a317462c07950878b0e16148434b418b3e1b0c3798b40a1a71cec2fc46ed80261ce42be86eca0d31cc433c48dba0d2236c86954ad8d4e52b2a00d401034d55e61158292aadf08a414e5561853a557e144823caab7172c7af55558dd6555435186a11b9549de101829d046a49daaabcbab05392e861c08ba0aaab2ea43754d4580563514a814f3d969e27642208b5696f315141748b7904253b7678c8f3d05d23b72aa8c25b20dd553e1ca839315a130ae6658c2b1e6d55368418a66a5b7069c7d38ad08b6b1cec36785b50bda2ae496d5547843200241028502aa8755dc9079222a4bb497413749239246280aa9fc23f043209eaa98c2272bcd03de2ff80cb01ed54be35086a31b963392a96c1e1093a192c1a893e291831a242fc86550cae0cf2029c8c100a554a66288453182d547ea7383370c1a14e2a43c807290d54661578254aa2f14d400e840a9d7f2b946e44ebb9d7e3b2c12e8eba86c70d8c945550d814a1044043941b0436048c6ad8021132e004a8e7c739064a16e48e7420f8a8a083a891c1f105364f945228345224607c414d93e5068a2f8aa84d5430025541ea7e941a812b004c1be809511c145ae384916a8d930ef404886c8aa0b07cc98d54bd958616022bbc4d108b215dc28d870f2979540e01582109b5b009c6d65473943201d458644658c1e2c9c23242df85be51ca9dfcd11277e08caa80cb5713b2110c5aa54fb837212f2a7cc3e109294f4e01293d2a9e7071495d54e1877e0eec5e654d787c24202377c73d09d61bbaa68cc37013a2e1a77bd56116192d2677b9110968b2d1421e8b48890707c424154cd80261c62a51d3b9294551de95283b8953f1c1c54f459984a6093c2cc9476834b1664129418b83da0694080818aa99728f41ce8a969f4f532c9b58fa6a9973e44790817722052fae0098dbf1752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465c61694ae87bb069c56843cfa2de1d2401b8425079e0f7241ad4c1250e0cda3ebd237066d1db68ac83050ffe0bfc4888af7011a018c02e918300ee107423a846f29861db411a87d7047620d4909960e906b4e7c79383370fdb241458086fa8faf460cb348515153e49da3e9cd111b451efe70290708f7b049419a47b991a2440a3d9cc1f0e1e1c5c2ce92388f274b848b585028edb356c6fd868d0b3a57b430c8dca8ec311e49d981cd037e053c38685b300f21c6c23787608ed75134004476189264d8237dd329219a431c35e90ca8d3b39cc5124691845e4d7a2dac5b527bd17b638f87090e2e17b4695466f83e20a6c3168a52833f371c6bc819e8c07469c02c93d48c0307c403b931a852310cc14884348bd30a0c11e4573a2b208f22a3c1c3038e3282293c0d728b913ae5438a39098a2a12255d4a5207112a674a82dd1ced0aae17d82aa87a717f41e944638056096c9fe441f8bce3fd2035c20927e601ac92a44138072457470743f794f62ee21c7cafb18450cae22d85a50e5a171c1c7869b07ee19bc19541b58b8e16940da4407854a092415787170e2253d21fbc69b0e5a4e9443e889d0bd619cc36243bf8a722eac12643bd8d361ca426195fd25310e2e60d8c13115e2be21aec8d5270e48c21a9d28726aa4efa16ad3a3091d0ab650c8a1109322852155c0d9041207c4465819128c50a9600d8249116d015e45c813700ad09160ba8ad0827f05e4079413d8a8a009ca0c40578ec20142018d5ad0f3e1e9c3b380270f8e000ca2780310a8e149c02b8dff0099015e006802f05560ab418c835904664b1c818825b1de500c609f944f2b5a1e7c3a487a70ece14fc01387a10e9a287c3e3845b0b3e000c0e7857100ae17a42f2824511c246ec028800f001a00c401982d5077a0d6496382a5055617ec300860310ba1c0c41587ed090e04f412d908520624a641b2856311ce2e440a98419080e48da09ec7b9077a09c41ae918f027a1e4a152c3bd04020a949ba864d0f3a1f5c34e870285ab0aa415683bf26ea1934301931e827f0df41328259293e3c1202bc003289e015c09f82cf231d04fe29f80032b5a073c3d387a10ece1d342b885e5048a014409f824120e6050484742458ace02e4615413fab5a1e9c3b3879f0f8e14fc8dd8051001a00c415482810fa64dd202bd44f00ae14fc001823f258e0d6402495ad039e1e7c3d387a10f8e1d9c3a685710bca09f43df87bd0fa21ed413880b923ca014400693750551012600182cb059e0b6c024829c80af527c5b3404983e2164465294cf018607b4a518f888007000c0248057047903eeb0584488007015c00180fb053607c485a813f215e155c2c092bf08ea429440990b70a1a474a07dc13f01f642ba09fc003216a3a0c0248fe9004e015c81b90a515e21d7c3a487b308de42ca07dc55700ee015c74180031b2a42d42378475216642dc28680fb048a591449f8b9d08c61604b348aab142a446c6298be3027e02dc254891a848b42d485b850d1d0609140a090a4848b26e455580b91bde4a049548d9a81f7000c85a8475216e1434741855700ae40dc0248fe9025a58041ed8a150eca02e441a8f0f09461284208866908fa3f2c2c0962d2c89000e7bb80fb00063a0c02b9037006a01247f490b10aae0b54787841d217a150c12242d580ae40dc01a80491fd2364c05c80e904d2096c13290bd20ca42b42f982070b2220946b28d5b2979000e7418f7700923fa4208840f081a3c3c85e90b70172150c1348002848b501c85240e987aa00b40fd8059126a1dac3b687710e8e1a443d380e881f742bc0248fe91eee015c81b90a51d0604dc17383db0a221d7c2a18749217a383c20790b080af015c11c90ba80af03ec141906504ea01247f4853f1d06429414a822705aa3c3c02b825b2a061e7c3d091650e9a091429285730cd213aa16ac0fb052a0a5c8528e830ace0a0c832828b00923fa416a8f7706a6096412e90ad217a107c1fb8d6d216a1a34b00960f1ba50d4e07d82831d06429416a8f77044e159c10c804909560c3c346899085ab01247f4802720ca0b9c20e8411217a421c12e85e70fc103ee74180fb1eee08e485d80491fd232f485240fb871603ec787805700923fa401590a5082609a4132825b05aa42f4856906506da50f4abd86fb277205cc99b807b0eda1d341a985e329691bee6c9838b01f63c3c20982d500923fa413290ad04b6419413490bd04723a0cabd836f214a42ec0f8829d0d1a178c1ef8bbd266a3b3c3329237215d104e74190a50df601247f48239217651843d3876708251bee07d957b1e1d0e2e74182cb047242ec0248fe92b5a1e9c3b390a507160a74059841288cb05040284353847242ec0248fe90a7e0d4a1c5c239217601247f495ad0f421d3429f85e306a7581c85a42d580923fa4134825b217a4b1c83240fb8092119418780fb1d0608e485d80491fd2364c232838b05aa56b43d0874d0f4a1f743d387670f3e1d2401390ad0a7e1ebc7bb86fb143e42bc68890a5063204dc525839906a50b5616582d50f5f120ca3e438b8092119489e8173047242ec0248fe901f63a0c23290ad0df6061c63b942920ca0964852830f0716344459290af2c960d24525438b96d60e2c390c65b1b7d1bee741823921763ddc3908137214903ee23282392176012409680fb1eee) (ReplayFast.packedGroup 6 0x437c32c91188503171c1404bb1aa5e337a37bc6f7295512ae7428feb09564da486643cf806e0f3a5cec53923aa162c37848278a82209ca284005800a08525cdc82712a52e5e0168953278a36dc3d34b9388ce43fa178c0cd05e24ea469e4b9199b2464416248278f4a21ec3d3802d05e617f44138e128ffb599c3fe42878dca0a1a1dfc01d077d01262a180488a8f07142a3495b92b650c25b3c5f31931143e0f8850e8b431d842d041a5834a4a7a330c66129f1281e0b391ac8d77281c28586ba849b176412646dd85361b72418c08d031e1d8441847af8ec21eba5a6c1e90a162fb40f89442856708241594b4198c64cb2592d1d1184d0dbe1b78dd495ef4c441dc4853893e214a24bcd37092d137e26f909695470824a0b47758ec21dd201fc557007d28d65518a3494db4e745cd47fd8cb654f2363c6750d8d1cbe34c8a1289bb07cc268851a82cb1374509405382ca2ee43fe805282cb2cac14d89eb176a0f445d287370e5e167c2dd8bbb2b9257d43f9888b02ca2ecca9d932a8e5f1cfc1e8857f23650f465da8baf11ba10fc95c4053976a1cbc53681e3053627ac67686691faa2e941e8805308a610fc3fa8bb1175e224c2ea8af70bf2159c11c807f295e2e5a57bc4c10e764c5ca9d47fd853627ac5da8ced0cd210fc5d785bb1faa2e94ae487fd244e0594a9d47658eca2caa54ccbf9087a2ff251cc72d0e4e316a50ed2a910491d2e3bb870b239d1b765e98a1d091a20943a593dd03e216441038295267a4b1c5728bbf056e2dc43539211043614e4ab28a39135208ec3858d3b0dba4d8489190c5211a439478b817b15a128e62c888250e960a545df8a1d258e1234572821b24222dc4129933d05962bd42788beb2aca07c402a923514724d84249846f15ed28e60f880b3164a2d04543895f147210f44ae8a9923f22ad25a0c1f1218a423487295b126d64822592d2db1b0656c487d4afb873241da3a5c5911b12287414a92c7298a1d2a50ec295267a559457d8591298a4b1c41293dd1ace094c00a89011aca287257dc2950b2216f42c88253003600549638afb040e2efc162913f0a5e456411e91cf15bd2bee103882517f61644103829504a64b1c5df801500364b6489f8539045e0b1257bd12324122ae6a46946d1e3205d47c14a1d8d4e1b7c1d48a1d0ae50a1e9ee8ab90c1a0a1c5df4af59a8616441038af52c9e4f7436786d90e1614e43068295177d2bd657a882527ba2ae422a82070b2249ac6a18295047a527c129830100360b1257acd43104a4f74143848d293e4564306845504792b6620792bc836b1c9c0da4ac59dbe3f4412f93ac953f47545934a8587d24c8a538d5511fe9287e38787070b7253fa248c4930922157c1f54a059b7a237248dc5e7191d23f655589b908862ab2425c84b0e5e1cc460a484b98a61cdc60c480b982a110c60b48078bb610cc2ab856304791d964f5807515c514062798bde844b4814655859c8063391c7d685011f6e3e240a080311ea63eb40a6822514a609a43168ecd2552106c555850d1f6114067238fad029a10642808fb12bc6143455581411f1100c611d80308a0300c472382250b02155c7ce8037083a103c76683cf1f490d5e2538500806300c4723404980b23304405858504d2351426394a88063201c7db8031081e3e92018cfb506ae3d4c01894610f4e1dc447e8a051d9900c67da83571ea6246c4038fb711fa3b34112825b04ca3da47cc859105065314024803086af3ed447e8ecd100e3edc7c48023044a103c8ac82351f4a0b2c7ae8059143e3eb433b814115e21d7c3b2876322b61f743b7942728660d5c18d827510960a747cc80b3073201ea1e7c059004602e41e79492943f3e247da8fad029a1a3433b814114b9201e7da85e7100d273e57a921515e123f67da88070bce10747db48079f5a3ed41128f89029a1a3433b81411589089672388071d9a23f47b482251f6e178c14b8ae51f4a16145598f5322b208ec11a8fb51eba3e2429d89cf04d63e64425831b284e456c43196071f59201e47e8f69044a0a6c03b8061011a106c96588071ea608ec8ac8f270bf20a5ca9e873f174e3e249108b00900f08947db829b11fa3da42088fa50b0a01849658e470bc6323c1338f9902b6524414b8253279614b41b388071f6a3c9c2fc891b227236441194807844a3edc14d88fd1ed210447d285851c8e178c64782671f320a5c9e5836700c202341d382530a66201c03b8d0d047215fc3298f891c16470c19a8a6891fb08947db85871c8e178c47e8235143d23f61128fb70b0e391c2f18f5d11fa287e7008f5291fb391c1128fb70bc608ec8ac8fb51e4e3e2429d8a79235e218c8ad942706320c6c4258f9904c2542c6c14225844a107476642258be63ed472380230536178c05c88fd1eba00d42a7804d0ebe1da48ad886d044a15d418c86691f1205344fc48fd91fa17cc7da8e470bc6246c05c8ecf1f3a158c50f4a4b828236b250fc2391f6a287c037820b04b609947b48f9904720a0c7da8f891272391c00188e7059e40a40184a1f8a7e540c3d38771081e3e94502c9350172391a4efc53f0bce45d455949cf80b2273c3b991b0939f3d742a7886d192d246e7ae820b289d2446167800291fb08d47a948b981722f62457cf8500523c6a44ec0b9214d22660e281bd034121f6a3994b090bb)) (q (ReplayFast.packedGroup 6 0x521a241c0090905062e004818a96530024a534b27801232a24d4c00913512c7e0048b1e8e6700243994af5801234fa575c009191525ce00489728207002408149e78012279a560c00915812b3e004926c9587002495847eb80121faa55ac0091bb52a56004900a950700249324971801225c22c9c0090b2529fe0049244945b002464e4a25801229fa50ec009164d277e0048ca08dc3002437049ab801235aa4abc00919ed25360048d1682570024095491d80123592456c009158522a60048c5e90bb002445647b1801228b23c4c00913551dde00487b088d30024234445580121152193c009064d012e004804a8ab700242ad43df80120f7a2c5c0090b151b4e00486d28ee700243c4476b80121dda307c0090c1d1d4e00487528e17002438546538012194a322c0090c89140e00485028ec300248ef44ff801213fa06ac00901a91206004848083ab00240ea471f82ae253238dd33108b25452284c009053601dc8dc850925f51c560b183228e1b0d1c57546f7859e0b9c7b946c585d200c234ecb5700ea2c2a31cc9e300ea2b6a316c1f105390a8e2ec82a2815302a48f14629853e33ba2d9c1f322e5137632c9330878f1d0c26e43c5822a1cdc24d8ace8787002423992ed053601dc2bd85f308420f0c11d82970be217dc5728753252e4d4c29c43c388e64bb423c857f0786053486f43c3878611cc2f9842108f245642bf85f3052e2b940a68fd51b910f0e23985f308424bb414d80770af615fc31c8539243a1014a859361047635541cfcb011b910da61f6853100410a463388460850f002434286830afa162c5eb8d2a83a32ca41da41cda6aa2b94148419f86d23e5411c839f08223e3414383691f2a0e7c7a581cd03a23e5c20d8f93078609747b0806123064b2c6dd8bdf22e2067c9628297034a446c6bb8b6708da241435e8030833f4e7c49e81ef1ab2067a1e1c39f08363e4c0e88f970b0a3d5c71d8035050e3d2c01385430422323c3cf87a322de21cc8c086bd006211b47c78daf08822f621cfcec51c760a1c0e88f971e9633043d3877103a23e5c1438f4b04d246c4005854311710dde4ef92d319810a1e143836983a23e5c2f38f791c7614ec7c88c3f0cee581c4358767106e014405c8ec508363e4c28684a2850f08ec7ca41cd850e38ec0f8829b03a23e5c1b48f950bce073455643699c7607c414d80b303a23e5c11c8f57006a08ec7bc8f4b187e150c8dd862d059629ec31d8fd4850f38ec7bc814d187e294a0e8ce3b03a2107476241d1850e3d2c0e88f9522b208d47ab80351ef2008c05c804d0ebe1da48ad886d284e443c18d803106023db2143c1d1041601bc8c386dd28e20a1c018840f1f1a0f3c7c58369104a10649da8a1d22e24e7a1b4d47103a2008c03785e30bea17bcb168c23246e0a0c2b182cd90ba3442143c0b903a23e5429f820b004601bc8c38287059a3e2a143c00903a23e541b48f571516178c8058825050e1b642ad862886d31644009943d0ac622a4033853919b60dda171d3c7281612743d642cd881e0f3c7c641d18be607447c884731f2638ec11c8f57006a08ec20e8ec51e96009c05c850d009a1d8c3b784631ec22bd450e8a1483a308ec7a580310a8a38ec11c8f57006a10747628a7b2c39073661f8f78838f0e7c5958ba507322b8a0dfc2e1059a0b8c7a341498baa00fc6c540ed8dee1b12073c97d07f6511a03cc1c306d10026004876b22b200240a4807901ce052407681bf0786071c48e951d244636620a4c00901ce1c540e8870d038e107420d841129fe1a749268da9097a459c46840ed8e2a1c34a7f85bb23b62892073c1bf039a053c1e28b010012503a03cc41923b61a72004c0e723b6039c2d9876101da35c40048c7d195e103464f8c811af900260a480e70ec232d42d980790a86002401a9407199105262d980790a86002401a8269117101e62d98d7101da1d84684847308ce01e470a8df10a8a2e6a076ca25037e1d842d9820b01ce07341e183c70bc617cc21093f10afe05240768db11926372495a8d688b6708ec2d98d711a6916ce2d981d10e3e255c8b880e704760f1c1e193f11972321468a88950ee621e42068cb9039a06fc0e3871b1a5a2a5469c847908da068467480790292124ca09495792ae4e7c2f9823b1a69255e4ab83c707864fc411d80e7197237cc4aa4957a73e17cc07381cd037e1c6c6fa842100f2052423384930afe4d82073c7150e3e0744386841d083608ec20885b312ae45c40738a831a6a34b4690911b094e34942368d39297e1af44824a8381ce074438f841122e216cc20e8761039a0f0c0df83c7029224fc9e5895501da35a412e8db081db0f1458040e783a21c7c20891710b6608ec20e876107860f1c8b393cb15064f240f8829b00120f14891920927ca33d46b48db11b3e324c07380ed04ba0f5402d8d4895070f148918d1892bb25745418ab4990332041738c928b671c340df85b2991b323413382591ecd32367a882611e8910d66b7843481e300d4573867101e1229e01a867123ca03c690a88a680230044078419f8c16067a617ce9d081a3a5a569c26b0b0a01648f692dd15a530b6759840d1d4d30ae28684ce9853032c9d5462b8d7e15043154c27808e55b2611cec51f2a22747ab435b86b616c254cca9917fd2cb670d8b2d1cad2fe612f8ad0976b) (q (ReplayFast.packedGroup 6 0xe62f8823b0472026c2f9857f0822050c7298eaf1d1a39942a18cc516021e7c18c94af22b600fc01c8ea4828710442f88239013615fc0a1904f006a00fc7e2903c828708ec2f98143224a405417290e48287104497685f70be208ec14b857b0be615fc14d80770bc6050c09b880521d243542c2838d191e11b43a9826727b212dc86e8b1d00c24f2c0ad84a729222e6c705836722364aec6d2414388224bb42fb85f1047608e404d857b0be615fc14d80770bc6050c236860f133214e42c1838d12de0d0c580438da1d63fc408f90e886870a6ca5781490686270453a843f14dd0d0e1898d5f18ca47820a1c23b0be6050c807912121ba0b962a19406828711ec30d857b08220a6c03b84b70bee17c411c8297013615fc2b3814321aa129c55e8a9b0cfa26ea0a1c57b053601dc23d871b096e4bb404d85f30afe050c97886410de212242ce8a69066a01848a9414380ee25345208089160254f40a1824f1a4d047e2a189530d7a334204dc29b00ee046428e8fcb2a16026c08f962d07fe104420683fd029a11e4673823b28a60ee477e8b5f1591047e0a6829b00ee0464a85847508f2339c11d851d01360ee45af83d081370a6c03b81190be60a6c03b809b25e21cec0a6847508f21baa04dc11f0af617cc14d809b07d60054172808d1bea0532172c57b023e026c1f3829b00ee4204201950b0a3a104455d85f3053608ec1dc82d912a9026ea85851d0af615fc1a1809b029210341fd88d1029a11e41724343853601dc84085ab071a0ff407f92932c59047e08f81bb0ccd047e0a6846f1f9647ec08584750a3a15fc0a788c9023e420c1a183b9218d199e0a6810b0afe14742378dd9013611e423a8239053601dc0de804701fe05b446882e584760ee417242c1853601dc50440cf819e57841604469838606ec0e5962d08d115ce79b8edb1e5a333444d8ec68a0f1674a6c44918f4a14a43aa433185ce1b12020c03d00810b160f988c885734a141bc428f91ee4b6a024c6e70dca1b447e9860d05fa012416280170db61b9436882b9053626ac2b9829524c101260248ce906660bf437282b9053626ac2b9404980921834104922f2aad012617e91590db61244373924d03e24d8414d89ab0c1a0bf4a4c86e50412318c11e8331051e141c3c4929716d60122248c46d232101267f890e521d23c5c02490d48817291c51d834d146d0ae617e82b905860eba15cc6d90c1a08243ae8cb719d2183417e94990dce1dfc07091850572037400b801b0db218ec104842109221f24333852d14ee102a248d23907fa124265bc60d0412555a3bfc60d0db21b9c36d820908421dfc91783c3196d1dfe30682092aae183417e82c506ce33a419993968ebb48bc1e190d2880b101421046d985fa1b6c36882c30c1a12b4162848928720a743bf83bf0119194e3ae8a23069a26da244c6d90db608243298ce90912174c97d4c23a42e2722329c2c30da21b642568f270c1a0bf416283670412194c2088d268a0f1b6c36882090a0e0ccc2c992fa8db3183417e82c3095a0b1a161c6d90822181c1d586d9241618341d682c71a0e006c1618c6b0dce34a4a0081bd184633a41998293053a32ae1e1823c984718341048c6327412e76142824e8db3181c30683ad07560b1c68382c30242006c36d86d10c76082436c83331a4e093c14b876b04791b66306820919d20cec917828a8c0f181c39d84f5295a1b64ad993d68db313d4303873b295a31ac6dd860d04124b84a118b9c8c0f13d4303829d082210dc277939e8d9f1b8c3728c23228a1b3c22a83df22ce0a7436786d908aa120437280132731308e36786d908aa12041ef86e50026022c9cc829c88ab1b8c37284550c0f11e40d3445588f216ec37186e517be16e404580132472181c29c863b1a36370422a829d184657ac99b821704792eae14d8077245d29deb128caa872309d44708baa834307141c886e703411b264f2844306a20d3453b445b88b61b2242fc45b10bd031e22d80c699ef116c9d24cf588b64c2a3cbc45b0f2d06de22d81b68eb3116c3ac470388b61c0a430c45b10c1216e22d885a99d31b6c3688480980b0eb46024ce78be6477266fc6a71b65336e39c955499b316ec9cf4cd78c0a47a2664d0f11fe60b7484f4cc1a1de179c8764cb9a96e0ee265bc40f0bf12b9e4aa829b1b0d1e1654183b48e371d4c29c458d8f0a1da40008ae689ff4e442c084ff0a7115de2bb87070b1914d66b98535050e35622c6c7050e3513fe2c684fe996b48e49ad4bf58e82252a58cc841099925ce34d8bf48ac3158458c460b8c162b0a020c041045a25ca3c5c6bd0f1532beada91b899574d5414e456d884a15b2654c1d9134d329622684b299430fec6c54c9f99ae22b22b6d42d006e15b22dac6e5002616d264ec54324f20842145c28b053932663138ab915a130a687b8f8721463a4c8798c2921d1141670e8e2f1c3238ac71085051c45324e7838ec31e3630a478f4c8b9d76098c1348f44990b3eac76382691e993206a2f823c9107220cad6802b1c4531f60de8c5f98460a724b6cce712da00c416d800292db0b744b64c238bba55e25ebd48905392a36ad6802715192a7e2ea93148013002454f474b80121d2a5cec00917390b2600482c88f2700243c945b5801216d23c0c0090f010196004806485ab002416a4b9b8012) (ReplayFast.packedGroup 6 0x186c23d45f1840608240098077240636ac189906315a9137e231841b1d850fce2318ec3083a3e1c2318ec308223df42c2841b1f063e1426f8f490bce38e411e8583191e3d7c13385e927963de41b383f31936342c7bd43f38a76179c43188670e920fcc3a884232bfe3dea26fcf851f0e14ec2f384631d8608d48ac8f5514f2219c439841108363df47c185850b521af4361917a88c738e42318f8709be3d242ccc2690a51137e2f8859888c717c47c280b90be6103c7be805904763d2401182391eaa00d48f287630ede118c03d8f5f0dba209426f84192552284c7c184c5142917c605c85670be23e1c2fb8f49047a14fc32e8ecf1ef634143038f5f052e17bc2fa91ab258d19762f186078bee3d2429f85670be23e1c6828f5f0dba17a414e45f7817208d47aa85f7114e3e022fbc2351eaa02e401a91e50ebe456ca1982750ec61dbc2f88f8722b2008c037803122f611cc6838f83157231bc03d8f5f00aa4ce22f8c0b90046179c1bb853b1e922a2c11a8f548b3308ec7c243f38b0a206c4078873088a0fcc26185a882b707c403b852d0d2104861b38dc700c236142998b9d058e526456181210f12056a2c9c751084a59ac40145838b12097448d457f875231ea2bdd2b3077115ce34185930e3515462a8833125e915467268e511c6114a605c85432a062f643d3800b1a39122611a833487df465c1f7855f0fad11565478351178d100e5498bf6873f10fc4ae420587360e041a88c0c83430cfc526416182ba116a0afc15f0c7613bc0b085bb0b72068403b829d192a0c942be85030bbe4e7a0d0c1610b72057c31d81a1192a4ab44d441a182be004c1d682050412204c1a0416189ee057c31d8739118a058404592ad0342545c21041a182be13dc31d8cda82c301dc66d415f880613dc0af8089011601dc8a9816103421c1c38b92e1167e012419a82390bf250e20d0c0890116058427b884d1b2208e4a1c82c3195d058603b85bb1a3615420afc40302be058468d85b9041201dcab2890082c313dc201845502be2cfc0248161044e0cd423c93ba82c3057c27b8b3f02c20a740f6916708f206820b0c0390b763c9a0afc40309ee539c1cf84030a52057c4e084ef09ee11541d58a75053a50e419b804902c228b42ef86c9136d05866e29489241610820afc15f080611540b094e717f505860b0801b25ee539c1d5852909ee0ce4a3c8049058e1854b13829d03da027c3bb8cf282bf100c24481ed25ee539c0af4489880612242a8d4391099122697b8455109a539c27b822f091206ec0af44898b761ceca7383390092266222ac4f7002611548a381a725ee0cec8f184f702c24e5424494388a5313dc1d6845525ee47d404495588a0b55b4abe44bf8bde47c222ad2e108aa48d2244c0770e7616ec37895b725c21a8c30392fb045e0cda209c22d0f79100e53483ad09ea56cc20e955884ef0eb413b43e793ba338c53143d382aa090441d43c3a6ae0e9c83f439f8b764a5401c87b681db1c9c1cf889301da19e445287011c2d0e7e393887f114659221c6c5b9193d0d0e49e923285df150435e856f10d2219c43d88730b5214a4a378624800b0bbc2a285fd2c56129c443888f10421ea4002845685cb2ecca50815715c5052638487171059050e5958bbb0b4a2eda08fc1e527f5040e38786591651033e7168e1b04ce389204dcc930a0900e611d80cf0072026c2bd85f30afe0a6c03b846f2cd24d8408f841102861aa48c18061020624ea08fc03908de026c2bf80cf2cd24d848c8857b0be60a5c2f885f721be0b946fa40cf8072026c2f9857f0bc6033c14b823b08ea11e46fa8ae5252e523c97440cf819e00e414d876d0be6178c23a847921d23a347f890e521d6009c3bc8945218a352c9ec40cf853615fc2f9809b007208e42bd80772cd217dc237847508f2104425b89991f8a11e423a846f05361aec3b6814907ce2554795890522361cac45e839b0d32445c3f9888b019e449480a911d224e4144755911f22f2168c0fd8425006a15441e940cf898629d408688d08073033c01c809b0af617cc2bf966926c208ec14b82390be217dc86f83c3295e0b9408f8b010c4d0b9632e839e823f0a6c03b842108ce13cc278811f13061aa20a1c29b00ee536c8d283ff023d033e11d80ce823f536c24981cb2c59033e01c809b0af617cc2bf829b052e08e42f885f70822106cb3486bb26c2437c6ce94af1602047c5b38d8f00c2460c0d2859917be2e3c067911b120a0c5c1cd846d218228fc863411fa1be4d8420d8411053601dc1be9491079212fc3f887e3023e4f2c8c188091a1e0d9c4bb896d295a501208fc29b00ee4244354850d1906558a01cc09b0be615fc14d8239047617c401c8e3f1eb23e0408f84111f3e2c0418c94af007e104c7cd411f9d8e32141a140398bee17c411d8239013615ec2f9857f0536178c01c841b08ce11cc08f858302860b941c6929711ee13c42798982871b15cc1a1c0b913ad0b967f890e91b86323a08fc0770a7219144758df9062629a47468f171b8602e44e940398bee17c411d8239013615ec2f9829b00ee178c01c8cab133211ec30785390b06050c08f838d21c9047e09b896f023e405c8298f35225600d405c85451f8d047e14d85e3023e3b6c80a901901721af44e1411f95663cdc08f8f308287389c7298ab31d5d)))) (q (q (ReplayFast.packedGroup 6 0x120c2d08547061221741b7823c8efb0b2c0908e7705b60edc6a581f10f011de632d884c8eef2a1c4ae843d12bd040e39c81032a8d1bb631e86ed17dd1dae3958c3322c11d76a8e915889d307bc274464395be190a12cd3ad158a09641328f0087bb0394260817707b910d6219843501b2484a2a5c5fd0f310fdea8392bc850b004c8c18061030e063c4d9802118ee0a1406a432f862e299c34683f6839f24cc4a940339e4a14f4788861b14d60b2c3ae8ed5061e0a7c7128141027a009c0e793930a221e9c3d287a10fb6152c01987670fba1d3402883552c0e079419787cf24d11d763ae8e25033e3c44792853d004a273c8b6475d85963c4417f8f091c4a001c8b6400d8f8e456c18d8a2b001a066a3aac19f2a4a0b9c1688fd88e2b4a7437492a320411ba61338ef8800f050433a831b06aa1f643ef87c70ece001c578465d8aae1152327c7970f8209fa2b6c479033d0b1e9099456825f07c403b812f2c59036e06d922920f90a9600d82a5058d0a9e5a693f515f903a61998de880b7016c746407b81f24e7a02dc07b00b6439c11d8ff1004e104420e841b0472435487490e5207a16142a180e90422323c64e879f0d7a45bc875846d21ba36bc220936681d301ec20e90e900b6439c01c841104763fc49ec8267040e018496590c5007e03a4a25871913420dbc56a40e9a3060326940939e807f00fc32e407b80b6439c11c903d019201ec7f88f1701d2103c29490e881d33c5c03d8ff1017200d406490d5126a03a43b883b70f4e458c2a2847921d5032603d8ff11e2e016c8738dc304b642342f9906b1ace247203dc05b0476439a02dc07b21d2179c02d903d046a3fc41bb8f17082243542c28583191e41ac13380610506431412783671a16433c3a89169193501ee20e8f170172008c2b3805b207a08d47f8853f00f641ac45a85e90dba43544ec856d211a433c49c8d0a80f7341478b405b819201ec02d841d21d101eea2780c907aa00d40fe8f17004602e402c804d0ebe1d8c3a3876f00f60a9c872847508ce1d541db42a782ee05ec1db945f2189032686a840f21aa43a405d84111e2d016e2c2805a8177008c29d86e880b7153c01a8c9710d61d9c02d96111e2d016e2b38219047a153c64b91590a76179c43388730b52167c02d8025076e11d4185945f0df5016e2b38219047a153c3ae8c9710d6456429d85e710ce21cc2d48767293609d443187ab0b3e00d40fe8a8b009e02cc05d81130eda0edc064805500b60234835841b174e50549e587150df503268b7864f07aa1d1c1fa82a70192355c3ea475d87aa14ec2a781fd2ca11d5606690dc895312a4726457789a215da38dc52d08a91c2e359870a8de326740d346c18e621cac63c452399163aec7a8825b1ecd04fe09f86c10a451b6ea7d92c88db34a1425d46d18e0a146a042c08522a62a0a364c02d04ce0bb4a0f46c5846a309a348c2fb2909026e04d8f1686670ba448840df8666037a1d2c3a5169519f653d83172a9a2ee233ccbd309ca17cc95485bd104a145c333c1bd0b030a7411c86cc88ab00e42c0440388aa100a283c6e108f5123e7b28f4f04ba3eba204c03905390dbe208836f007219742048d5b043510261b784110072197403b8d5b007d0dbe204836f0476107420882cb00724d3411c876b0b021c1c2ab805d2a7a123c05981f12896141c58093d11bc21efcac395908a0f106c1b780390b02017424792f91b0d123e9cf92810119102620e823b06de1c1424784090e1e106c01c934d0b02155c28381f1010e4934a9e91ff1b0e448c9ec450784760dbc247841b0a0e00e402e85808a0f01dc387808d1ada0e9c189847b2a7a4f6a02ec08700c2017462f436fa57e00e44b0848f06fa199c95f893f010e1ff4891803903e2022c5f68a4507921fe43c792090afa08ec20e8411083601bc66d83b524de351c1b780e511a2060a1b7c31306de141c23d46678e121c5c01c868b1bf9123e333857d007208ec18b846f0aaa155c11d841b062e51ec086848f0cf24be428b918318f919e620e8d87273e4d84a258e108ccf00e420d841d0de6160495f939f2782021c37d87fd224500fe2199171007e048c6b7465d9bfa4a242c04607804a0c6c09b80cb01e917de551847a81eb03d425c877c8be312e43af4537805e561226fc3e92a6d12e68ad87c71c1a4cba008c7710f0605dc0084463827229221f9d3c50f4e003429b43b788c63b0c1db84111ef90ede1db8f7f08da00c426f8f8308c63b0c20e8f870d7a0fcc2f886071f02143425c8423084a3dec2ab96450b02122caf18af518a912e61db8f7f08da00c426f8f8308c63b0c20e8f870d7a0fcc7c0850d09722044406916f108a206443784cf088e05cc059823b2306556c7a444b9876e3dfc236803109be3e0c2318ec3083a3e1c35e85851f0214341f88de307ea3d7c02a84b9103a211426781732596023410d89468973118c76184df1f060fcc1db8f810a1a10747c38f7f08da00c435e858507ea015425c888907e2111c059823b1e9202343c592811ed62a8c61b44b99036210c22384cf016605cc04643b789be3e0c2318ec307e617dc0188f810a1a129c22683f1083a3e1c303865d0aae160427e95e30c7e199c25b84b9076e004a333cc6d18e1197626f8f831f0214341f888cd27ee4c24624460780720fca2fbc4df089a) (ReplayFast.packedGroup 6 0x19cc29e856f10c621a4006887b1d02384c1778adc81df008c01a80b910de00c40018201009901ae11a829722b20b7c078803b0072466c79382cb053601ac75a80b901de444418282f91f6642e46ba820181960c6c2f840ef81de3ecc9a78337131e27e462e89c681df04dc0ba8ce11ae901ae11a829722b20b7c078803b0072466c79380b100d603bc74f826b04023904568927b12160cec6c1420186164d3c75b833726ca39fa077c305060e0be47218eb71cfe00a44818eac80d708d414b915905be03c401d803923360a6c05c806b012f542c4fc407381960c6c25c406b8072466c793829b295e1574948833725ee0cec15787db13ae0be40dd81cb04d62d240358f0321fa01cc87c403b8072466c793829b0076399c82c80b9012e4a4419b89d705f209ac8244097a0b2399c05c919b0536263c4fc826b26da412201dc03923363c9c165803b012e14ec14d80ef1cd602e410089f913ae0cdc13582f9209908062f1812d00a21da4436960720a903be0588d07042e1ffc19b80ef01723984912826b1b0649ec56840ef8536263c4fc826b025a398402885e301720a6c3b18769103621b422584490aea142c2118669029a0e7a04bd05b1cd2341c10b87ff004602e482590351eb605d4065813701dd00ee79385e30c3619cc8d7803b1cd202e42ba886b0ece1194829403b8a7a19cc16585e30aea218c435886910ce1f1c8b78767103e21ec439829923460f5c7308e5b19120c1417c8ae51c66397473180290402032c2ff8a2b07aa0164a178625063e0c743a38097084e109435c86b700761c0a1ebc29b0bc602e45198a0b00a2112c35e8141244d03c616f9159046a03c425f4291819617fca7840bba08a02ec74a40f1816203c4683863f0ffe11cc4a18ab92a16016cb348ef681e30b2c01c80b10bc603c4148802307ae40fc8209043208a1af429e854b076e05dc07b84632065152e01c810d1902488c81c43d78bc600e416580f1052202ec2f18039059602c4078829100460f5c87690f30d7a15042a583b7292a03dc850846385f2542c02d81a708c5152e01c810d1902488c86443d790de0a467498e8f1d223a5472f854f05de19c402d40f18bc6119c23a805b01e23a4474a8e8b1cbe153c338854a81e30edc014813901e24104821903b208a14ec14840f1876e02ec20680f0817743dc05d90f481e300d40fe802901e2438486c83d7019a22ca25fc2df22b208d401c80b10bc63c6c7748e230a9e12fc78f86e908ea016c07883b68dd33c7c78d8f1d1e32332c17744bf9c46341c3ff847312863c445ca8403829a28d216fd159007219046578467053601dc869933f226d02c601c9159080602c416f4403853601dc39f930d217d02c60589159007212fa1f3d2f723e90b7e05886e901124b148ac803905361db403b8411083a106c4ca8f2717be54f4b1682df26c2469423687ec85bf01dca9e839f00b502c63748089258a456401c829b0eda01dc6838195074e0be41d68235083a0a5c4ca8f27174e46bca9e80b126c2016c1f38d83080609048459061211e095c81640b1a92201dc8aa86f90f0a012c16f80b08dd30a6c639918300721ee43748d8d083a56d2374c7b91a0e16ec37447b9a2b200e43dc84bf8b7612fc86947b985360234639918300721db411a841d08363c9cada931d06f20c54976945b029a1ee49b094af11a22c0486346e9a2b20dbc20d8cae8c231ba4ab5400d85a600321eec06f07b9037e30880de8fb7175416045358be614d2298c3ab0fb508c62988230914b012473d42c38d9e0b0a416c1c510591cce0e287329147007c60f489d860a0c1c01844eb8cd213aa44dc99715a9223e00e8b7a801316e4004487f964e0752437c023113920d615788348ddf004c37748438a164de20c5c18b28e920ee1658bce905b06e458f473383721cca1cfc9f9073e2a1a410c2af0669207616982eb1e8d2046018800305a225b225ac077273e0fec0b484b52821039e19384c110220fec98b84b512fa039c98481690e22116459480192821204614d84c10a164f042649209021a418a193c6a509821904b13850b102207c422f897d27ca2914286832710330d4402d48118d4a01dc9cf84b518c63572193c45f12fa258419388f08db3116436c441f883e3fda3bfc97906661dfc771480d87e201bc401c4e508411fae2d280ec885321540ee87ef0f1e075c6d08157250604cc21481b68fbf1044ab247dd8cb2331a3edd33705360b0c6dc47d7873201d413847d582720eda132ce1f1b9204dc29140cf819e2cb413482651d411f2600d8061116d1efe320810d075a0c423dec3b705da432a3dbc2eb05d23d42300c08903d618022c8c59128ca0942360d14b24d21b023ccca4706962bfa3c5cf3b04b6424a118c52d046237e23bfc2d31da1120632d8502864b1ce419284808efb1cfc46045478c1a2eaa1e9c7bb0fc60f4a074c0e919910b7e0e28d6f08ba4aea11bc05b1d26082c13393d11d0a1df43bf8e3905be00b4abf87a7108e01842a1841b011a3a3c0b9850d099e353c35e80c501963a5411b8e7685bf3a4c10593d104ce3a143be877f1c7200b4abf879f0f8e053403092cb040e016c05f80c1052a20244ef93cb0a8e14b41ac83671cee106c16f915518124be474a93610fd608f23bfc20b27a23a4c1338e851a96065c05f80c1052a)) (q (ReplayFast.packedGroup 6 0x21c42684b906820fe42b9821a8d43365c61a46138c7e01dc23b857d0d0610243098595273e49241dc908308051a2e70f929702823722333c57d0d0a081c55a847e88ef15f434186610ace11dc33382950a164f94556850b11de299454b85f1255a171c588866f24461782333c4770a16198447e45f1ac0a140a23bc66108ee2aac92495e30dce247a23bc68b08ee02cc2f88ab50cce4e122f8c0130afa17c223bc6a10afa08e434186610c7e1a8ca8f84768d4718fc35082390cc21a8c23bd45908ed1a8e55a89591026070c968899a8d431984162945924922ab44dc844101722a949548def1b351a2e3308aaa8cff0b143ea805a8cc311e40a6462f8c9a181a312c3031aa5184e31783910a05181e83488972379180e708880911ed01f6005807c8b9b32340cf41c5838a06f436884ba8b9303f494942c584760a1c01c85c900b608e42e684731d1e14344928603058a00e488c95011b0e437c04581272a19180e01c8421058a4464a808d8721be55941fe86610be31a1423f45cd807208e472f805b08e6578c97c865d08da0a747438e8b04ea184a2e4ce4d046e37aa2a6c23b1c9908568db82148a7b5814674452b9ab61a2c6fd8325167d13ae3c3882b112605fe275928d006e14aa075c6990e5607840ab839d098e091496f84b301d605fa1e9c3d30fe114ae39583bb0cfe121ca96864b0a7a4a9c2a6861d10c61d343a4879d0a5621942e487028967091425984a7258102a605680a91131162e54b8363152115e657c8b0f25822c1a29ac90f17c513d625a88d089df2914904839d278106bea5a83b4820f1a8c3508dcb1751040e277863b0e72041c9cf84f719be0a74af385df26aa08ac1148102820f01dc27a85bb020d06161a581850a1a06ba27fcdcf07690fbe1f78d10850f15e401c82870a6a570422a863309fd14d629a80128af314d401c82870c861a14341858b002615f423f4287807216d43728013050d0fce2a1813907e655fa2b7c6a91a4e3702219c411086508160ec81dd23b208122a5c4c323cd03ae0759179239113ae0f093a72379138660c839d161912fe62a849f1032306a25cc919122a0d144744465819a129c3c68b1888c727e44af844112b9112647b8dc71c2110b64a482691849109e2a191308807310458e43ebab7236321ebc31520f6420a178c4f105e2016c0f8870724960f5c59f898d0abe4bec38b83eb014a4b9a1f5c70724960bc402d83d703e22cfc3208977131a157c1f58719263236f41db43d783e21c1c92582f100b64d844c6855f0e2e0022191c55508a90c7662b8351182d0bc6178831d063f13c491a431d85de07c4383829b0e1e2c04a7f8d1b123a293a178c64105df07c47ea413f83e229a2035c1f10536348a026d159009a3b24185806a809b3c6c16580e5027e3c2c0268f32827f0c04035cf4100d63cca026cec9019604ec11a8e2b1dde0094026406b9e3619d41778ec902760b2c11a8e2b1dde01ac792813f1e72119c79782f108323cfa177c2ff1e163c6c33a82cb046a38ac777814106360d5423787d91e5e1f1c21642df89c249c2162c1f12a010aa64b6881105d22072018c031026e3ae20dac9bf138626b44da81b5135d095e8fd8fcb05890916945883d2505081626485cd00ea0602100d18318e60dea0cdc1f10372070c3ba9200820f18ec8dc8579195d03d61cd8a6681e351543be40ef91be1e2c12e82691dfd025e9b88b9900b500ce79480331e41003605885e3046a456416f80f1001a025c0778305060e0be465d819b0a76041c10282571d7a4edc77640ef81621d7407792231c4903be04b85e3016203bc100853b0eba091410b950b199a28d477580f51e1109162f180b10072025c077820123361d741549223187e0912100c19b1c5903be05885e306161a1c07782011c5903be18582011c4a03bc71742458a762c6c0128031033e19cc35f824485533bcc7758ebd0ce61afc09b8245874a49ec56342059dce3b0409b80251635066e7658ef1026e009401a804f16361d7c29e915b1e86066c10b944084030c2c9a78f0d0a76041c0778eeb04ae3c22077c6730d7e03bc5b98c31040a0d147018bf0820f3bcc00180f586361eaa077c6730d7e0e940838ac6812f00e40588e2b1dde01ac792875d062a380c04b803901623c9418a830b269e1a1c08584752c660e9479c966909d5025e3ae8f251c563b2409b840280d70b2c18282f91d92181c785404d863603d201dc26b0489003607882df22b20a5c11a803905363c9cada919b007601ac0068023006a02e4026875f22b6509c18c8096801b03bc16580b10bc6003410082ef05523ae4722821708da00a40ba8e811d520c6c66b42a98162178c29d82a885df067c7518029042e11b473c8e99063637743e5878319f23a6a154c26b05520c04018802902ea0f743018c2c85530c4419b8d83240249ec191831484030c2c9a78ea31d720cdc001826b0636360c59c8b3318ba4532006c54f0ce614f42b7886310ce00344398201269e39e48d18e80840314f42b7886910f60b2c70982011d523a841d28467034d080629e856f10ce21cc8d182ef184103be2a782cb0bc60c1418382f901de080444e8e370ce614f414cc00d162d08062f1820100063ae4065831b0a7629e4001886310ce1f1c43982a905320d6473a83b509e64a3a100c54f0bc6) (q (ReplayFast.packedGroup 6 0x404c806860501a6129c22b878d1046218c4078a210a4245d2025c29b081e17cc20e85b700ee03c40258437105e2c4ca0e404ba27a0b2c2dd83b901e244f415485f303120644025829707de08f2078d13d055211bc14d85f301e216ec2db807720224b1408482d50345052e2fa85ef059616ec4a640038296107476880031fca392c11c8fbb006a1b747e180b323ca1d7c3b18419081e45bc3b78fe31fba350422884a71e8e11bc7ef414b9c96000c7f285f3029e16f47f0871b1fae050420c814b2bc63d1c00b88fc829f000c7f2816d081e053c1c6825f061e44f40c9425f8dbe01dc0018fe504be47543a5438d84be4aac377425f9fba01dc0018fe50a5e15542ac85530aae0cdc5168fdb18ea20ec1878425175d000e7eb8567029e12dc2dc840f255212ec03b825f071a325400184f90a5e19cc36f86d51446156c63a44bb883a3b4425b92a9081e053c7eb81f10dba057c7e186a10dca12ec5fc8fd88d43159c00186730d4223c439091228d43552c21b821b1a161c5c2469455066e04fa1c6c4b72552103c0a785671fae01dc1c6825f000619cc51185d1886e0a7212fc41d1da212dc954840f029e1b3c37284bb1fb22b444e5825f086e2efc7e144f98026159c001830f227a3254a0444b78d42053cae08d130ba23f5c00186730ace1064207846f096e3f8c7ee8fdf0d1a13e2350c5d10006159c7eb8f4706261a349c645d18ba211e47a345d19c96053c7eb8137029512ee37186e51fc605ec7ec414f9fae107476884191fc6392c05c814f0ec601440a08fe0829f02e42f1881b089614347f0414b904a3f0c20e84191da23f8c05c8a2708a1046e2f19615288a26242e84017802e11e46fd81b90d421a3423784bb03e201dc142810b1ab607ac0de8dd100f6064c27a917108220fc411d81eb03e23b740a580b90235052e72a8e8f05d23aca08dc9c91406286c1228a12802f1a846e8801702361c5c38493bd0299005e0f880770036005c0a5411b83e201dc9cf814f023628220e7c545039d109e2a284268d4311d40a6468595da0d1452146838f9e544a0d5c1ab17c519feb338bb08cfb08fc1384667874e4832330c3131a0235ec659464383e2360a22ac71b08aa4b64534462f86960eda309c6f10771181e1dc867c8c0737b432d816d271516d6084815e88ab156422a459b88ea1bca2c6c5550aa628b4ae0458babfe10dc685457380de02e470f456f94ce100c557452b8d02535c63192e6894353cca0143f7814a0fda205c5150a2e1c1ca8d43f9827212842c68838870f24bc7fb434f85ce0b3c7ba42858e7214aa020c285008208f215ec01308de469424993e727710a3e2cd86cc84a72b84205834f0f3105d62c58ab082db05d40b683f9007208e433082bd052a4a9411d871b08aa16d44d5855704a612e41c394af2a72180c14744b980b6363c86f43878c8229a215ec66102ea4aa435d807702da0fe411c864108f21c6c8c68a6907f2198430d85670cfe2abc54b862f150105d60ba803907f2190c1848dab0472229438d8df906fa198430d8567160219fc5568aaf15621fac5294287a6c21ddc02d41a3a6c2016a0bac16d07f211b432e8013070e24ec23c817509720a1c0d1871b05790a1e0b6808d04760fe414a8287051e1c6c30144b982da0fe4236865d002624ec239866109724be49b044b9897205b40468386897305b41fc846d0cba004c49d86610971068e2398dbb07f219740d182392a9105d60b683f908da1974009893b0cc2016c0ba84b9a5024d820bac05b058a11e41db813907f219740b6846d002624ec23980390cc2186c9b0963f02e910060d38c98870f0fe433083870c4a53a4200805b076e0b1409c8473157228f2200c3f9002605b433082390e364634580438788f200e41fc823b061a190a0b6c3f902da08e41c3866116021394200416d87f200e42b7874500720fe42b786430972006c00e8dfd19fa08e422a871b070e19843bb8df9055e1c2c239846d02d915be33083870c820fe47ea43878ade4a0495484b90cc200e41fc861b0ace11542aa84790cfe28f454b8aaf02ea076c303935b0c962a9a0baca3d155a2aa454b8ab103b605d451c94cb070d05d66cd8aa9152e2ac40ba81770ed515be02d84b9003a0fe433093610e3611b416a44b987f2197215ec23b050e0a3c11c83f90cc20af496c8df9037622946a984731c06145c9b08448857b00e414e935507f21984231428f851e15bc33083f9168e360c5b5820700720af457284090ae612e495e956529a915ce5ab843d168a2d8452c42bd8cc20fe45a3803916ae0a5415e456f88e60fe43308d830472100628a85170e0e554a147c03907f219841478401052a2dac6c194df0722302c5eb81bd129d100601c829d051e11cc97c428f8cc20fe401c8b57051e0a545a382bd8886275a147c28f0cc20fe401c829d16d6360c49480c1047202fc92b83f9010e2afc045918d2a7a0af43c48821080215ba25cc03907f202fcb11428f80720fe4330828f0b2a08e414e956512b2360a147c66107f2295c01c82390972276cab28b6b1b060cd44528303051d12e601c89db07f219844948b6b2aca08e401c877706765354206856e87f300e423c83f888ef0b3c7b843f98cce08ec23b8805050e19fc62285430afa08e434186850cc2184c05994590d4209746c39199199a) (ReplayFast.packedGroup 6 0x3240b4936f25161fe43c7839d160207c44c984c916da01d49c08182829f58e44a040c981922dfc0a78297182d052e6488b42819305a40a78c1700722c040f880c90e76052c4a081af80da46cc483414b81924e1c58040c995f22c040f88993021e053c60b803900da30645e6864d29c250fc39280c9182a583460785cf02960f1c60940c9829e305c01c806d160207c40648c13120e56d40c4c5d51ab9032657c943f160207c44c98c190e4a043c5b692230192269c33a925882d32c040b484f311b105a63008b00829f2c04959814f1685052e34c81570295053e57c8b0103e2264c0a7943f08824b542218c0f182637bc60a414f960207c44c99387088625020a5c0910e06217c3e283211141032664880750e1902a611392d880db01b414d96690152016c03b85b713aa4cec0a585350bea17bc0648f2b1f7a3fb2036c06d081e362a054c29b00ee59a42db89d50bea17bc03680a90872072c414849726c102a62078419083a16ec14d80772cd216dc4ea85f500da053c9b09539160232d416a8497015211bc9dd88d0829f16ec14d80772cd216dc4ea85f50bde0464a8580c922b20ee41e8894d2431052e14d83471e5504fe50a8a0f0e6a278a087c1d903ca2be2085c72f143503d62a78298812702440498b828193056c669406d8bea106428a829b00ee16dc4ea80c9250e17cc11e91592a16068c03683e9073d01b68ac85ef019216ec2078c070a5e106414b85f500da0a6c03b8bbd07ca50445038169159d032603680c90be624842fa85ef053601dc11e841d0b76103c8ac950b2a3a16dcb348419143a48e434988a301ea2b04a089223021611b42b7410b88f6186c0a740f580ee1ffc9a7846f058e4cec482895501ea3caa036c29b00ee17bc2fa8297083a103c087945f046a341c0a686870b6e1064036966908f6042c074410f8be608f406492868217122c2dd94af0be6516c2cf810f07c208f420c846f22b217d414b83df0a2a05343498d0308b21acc1d38b010215043e2f785f50c1e0cf2085c29b09fe308c4828f2b11a20f32064c5630bde17d414b82cc81533a3c86890d7079e3c62036cb811a0633c201fc0172552062466c4017881e53bc2de8017007e4afc38d40178832570494d94ef01521074207807700da4e7c27a84372822572c8b8845d002e4564414810509420be415a80c9062a431a064c31526023a740cf81370369005e20794ef2b824e7cae5929b00ee50440918419015213d4a808825083a043c7918479114a005a036c4190152103cb1c92bf00da0ee48ac8d1f17b6042c0ed406da57e58e42858419104a570494d94ef0152107420780770a2e14540dc81bd0e0e01b48b8953d06862c0402d92231e7a0324665927714e219c48c740c988f211b40e883b71572430c8638f1108ca4302054c41d081e01dca778419019202a48b8403f80ee00fc9cf410f881e4a6c20c8095021e17dc9cf410f80ee0364a08939e81e3388c736825b1c99025604a814b08ea000c237840f01e2042c0c983d10be6362c9fc823c821759a494096390a2e1454aea9319021e06f438388a3283503c60a5840f08de025403b847529020414086810b058e04fc954966901e104fe1be840f0b3e336448286bb1e560ed4937911b11a24b0204ac14b08ea000c2cf829b03e21074237840f17a604fca40810d091a086c9f29209250a55940eb8a45035e28942dc86df1202448c02d822f0d1a0a144a58567012a23d2117c1f105364d849a682f1092d04fe0f8829b11ba552c10d93f90e2e356c19b8977027e016a0a5c1bf045e005c18980030b72052c5dc89371929052e0df814b0cd2000c00b831303e213c49d88ced1faa016a0a5c1bf0b76005c1898003029508be20e81bf002e0c4c00185f3045e07c436e84f127624a14ab2905f04a636ac4bb845500b5094e6fd9109243d08be0df801700ee08bc6fd8d5b064908be2f981bf002e0c4c00195af06461b4c9778192837f06fc00b8313045e17cc962868d0c0d08be0df840f0b6e005c18980030be60f442ea8d8b086e58b44038469180e02b448087d30479076e20e81a715c627ac8418ab926fe38a445f819f0a8a04dc5cb41bf881e005c18980031a264a6c20c81bf257a4be446e41bf802e0c4c00195d50313103c2e84117868a045a0a7c59f1e56241498981db0d7607940f491f71399005e20780170bea17bc3a985f3053601dc23992ed0b6e0cf44ea846d053601dc0a6823d0b1608bc16a80e99602068a00bc017000603a45b2814ba552064a074c46d002e11cc0748d1f290203c403b840f253612849cf40f1a502145c0dc81ae81d3005c239863f0006578c0c940178006005ca408b651a261c64025c41d250a06ba00bc47325f207c420e80170dca1b3c31d897700b63e9c129401788e64be4207801700264a6c95e88dc802f11cc20e86128007005c15482cb0006012c3aa86e51a862a54a1a401788f2005c2378003083a103c89e82cb183a08f4527858b086a4e7c36e92850e32442200bc003059603a423c913d081e11e423a8567183a163448e8dfb002e359ca1a8d5b0b3e29fc1428659003e572c0878a450b6a23cc04a88f500b503a60b682a881a71d54025c1bf076e0bb416b8fd680070a6c03b8003260e052a001c5f30bc60aa423a846f01d2103c20e877f00960ccc00182d32046))))) (q (q (q (ReplayFast.packedGroup 6 0x4dea0a5c1290296056c7ea81f10262142c4058a0282c3056c06481290a163f540f880830cbe089c916811d03d6182c057865282b70324113850b02520a540ad81610312579c9cf4189874e380a0b0c50b01920a540fb91ef044e05841578e0300f208c419b89570e2e04a40b48a771e550586285812902d2579c795415b8192089c2ae91ef023a056c04188210e2e230c9ae920b02c2095438d823d180e1b120b0c0c9044e142c08e882102520a548f78015031210ec9cf414b82622dfa094c1d90372058442580c90296056c08e8129007201b414d81311e563c9c60c8c11182a1754ae5800d2522126486988b5238615cc1fd922315f2496460941d982622d0a0dcc29b0262280a0b0c51d02973f54094803900da0a6c06481311832280c54b8c1103be127408a814b10963fb421f8c0f052e175451495b51e4e434c1e08091291e306c0dc8af9255e53b4609897317e62f9c0b041b98536280c4b3896b0596178c102917717e6304c41a8ca0829704a46088a97022a0a6c50181df1faa00e403680c9052e5834ada8a29181e173c006814b1aae1f0ca2688a082974b1457c815302ae05546098bf309a60abc1bd8ae50db504a60648a85025217540648fd5232e0ac4a57822d058104a60648129007201b414d91d7109604c460c8a03182a241c2ea90d31836470c57c814b244606e460992590cea32a20dccfcb2481052e14d814a815b07c403b85d527d610e405685c883134a1c1f6855f252104c60648169023a07c4098815b03124e7c9a8834d032606e481794c1055e20843878717250e089cae5843915ca548a0dcc13102d207c40c49351069a064c064811d109606d40f481db13fe06e450d83850d36452c3fc87f310aa222c0ec8d51139106e60f88a1729a64e7c0ad807703722724a80822f0d3e284c1fd9305168108be0d68e0913c608fc8f7938e83b707c41a6819308862ffc0ed88ed2b9e31641c181b91615076e22181f1069a064c3fc87f310aa222c0ed8c59070a1a6c0ec8ccf1615076e22181f109e254046028b0b0d3a1c7c8158327189506d60f8884b036906e627b8c04836b31445fe8a15273e5404af887f10f764704a988b86831305a4064811d03e204c4425806d00720a5c79392912542086414f91c3031255c40dc81db142a2ff45848b55170e06d4ae741dbaae228043f887e303b627fc4f189c92a6a27620edd57100da10fc0ed8ad1169e2cf41b185d521a62d6a0edca010fe6222c3f887bb0ff21e3c42a834d03b62dd456d8b7d0c720d8c38f9253171a0c9c5c241db80da228404886ff0b7e09ec869824118062bcc0ecc4c90d8e07720dcd57118a6300450c8b5917162c3450081b581220f4a0c4c169019204748e1806d1e4e56d40f88131205e450c0c48c5326762c34a3985d50e3e07620c4c169019204748e1806d1e4e40bcada81f102620d341e887650baa35741724169826203247ea8fed03120abc0ed835102d22ba447e843f00da00e40da8aa482d3076c0648fd5031253041a88aa70c960abc2098169145204c4588829b155a4f94a4780a50372506c55883fd16e1076e0648fd503120abc209813129824d840b48fed03b60a6c62b88f1291e0294a0d8ae507f613546268c5b0b4a27a20edc2af26a24cec0368039036b175479388352bd20ce20c4c169145204c47f68fd5019206241a88c01036a4d4499d806d00721754ada948f268a07666ae8c4c836b0a6c47881b5189a4d145ac41b5814a22144be87170e121c4422f92f716524abc62d9197161a0a7c1b1418982d204c45888fd5155e2a440c4829b036a4f94558845f12fa4d0a0c4c16902623fb45888ae911fa10fc0368039154a56d40c4934282d304c47f6829515d2110c14b954082630eec06492a92c7204c41a88731156207644dc81db15220e1434d88ed0fe21f8c0b48a6523de08bc553829f0c9605d48e6836119ee28f4554823f0b7e496c383948882d31eec064809102d22ab42e3828110b6086432594af154d05a60b48aa51792523a0edd63902620d4495481d913722ac47ea80c929820abc553864b045e28a40ed948e845f089c19a93ff066d076eafa87f10f7607941a881b9155a01b401c81691e4e2a949cd8336837309d41cd85a50b8e06e20ecc35115623f54064829b03ea0a545568a290b8e06d454894c1055e2a9ca47866f0c960e6c0dc956902c604341e141b98e620d441dd914b0bc21fc43f9867310b6222c33d8699098210ac55441b586a20a6c556829514525714a474131ac724aa462d813114323f54064829514520a6c62b872b155e07840da84e1161a452c3fc87f10fde06e460082af291e16942598c4d09a610aa0dcc7e3259a2d620dacfd5052a28a414d8c5703ea022c2768667291e57146004131a552316c098839b16b104c6b1c8aaf01664aa462d872b03c23f54064914b0fe21f8c0da92331bde313434c8131238e4714383870929da300494c815d047e33d4a448091145104c66268c5b0e5607848a587f107762c34a588157098e02d48ca81310eb106d63f187bb0166316c064806d00720a5c3a192c502d256d42fc8a29161a523c8f99263259a21f411f8c0102de3bec1bc416980da00e4b06414f955a110455240c9960207c44c980c9029e05a49c3894082d3110c21f957326fa01b401c873b2365053ea1f8b01029e) (ReplayFast.packedGroup 6 0x1af42868c552bc658045ea8fea80e740242cf85672786179c039847520061bcc35e8c5b02363162039c567065d00f601e846f033d00f68008e4f01ca04e4236900908ce400c01e80731da900f601e832e80e7167c26086bd02ee1bcc0d38b0e807b05b480490010836530c801850d0d7a3154b008ab0805f393c76a840d1ff60f3c7fe402385b20f72003c023005e001c01f9110800f00f4003823c807b00bc0038023007a01cc772403d805e008c01e807385060a7201ec007200a150c74f802704221e8c43987a70ece1e7c01e907d22de3a7c864841121fa378c8d38441024a014201ec007200a3c943088528805f00bc74f800700da44442f19005052e00f483e8ee5256900f603691110bc640140118ae521fa16146478715298e460a017c06d22223a7c14b802f0b0a161c87e8ae520f900be011806d2222001c80285430bc6009c6478ee50e2a460c01e92cf1f9205cc10996150f46106c439910b0b521af4889862508da067ca6490fe800f008c0da800d005e1ffc889934f21523a7c11a904922b20b2c8648007220900be0118e9f046a41248ac82cb005e3c9405c90c9033e35d43af807321520c048899105029a1a348be402f9d3e43240118411046a4124017829d086e09d43b6819f026e009420d80352bc6053402784630ebe033618c89bc805f008c208829d086e4e7a011c02f00463c94864841d08364564ad991111d3e44140a0866e805f008c792841d200a008c7928e9f0166444406080bf019a067c06a802f1dca00f429b85a0805f150c74f80231e4a02cc0098bd9005e24aa066d0051d3e009c06d8ee5007a55fc3d387671d3e02cc066805081b7150c74f80b328ce033609b90c8804701bc01180db0359008e03790c91d3e008c05981b9033e076483e82350dba412414a81fd006a35d4572875f21fa10841ea80590e8e03345c941d98372067c8648e9f016608d48248d750ec61dbc44a84512222106488541b9837201bc0ec907d21924a14ab281f1046a4d3c14a904921520cd41b9831b14fa29341208a6083b31b7414a8ae51be906e674f81252191036e8028e9f004601bc864806d081e43f402c803f01721b7483e825901b616244d182e705d2000c1ac819f18d6444a0dac06d007d06b68888f25200a1c542948e9e824b0504882403d8c22018480282cb035a432416782e92152444c4d98733229204943c4918310620b0c91d803d0ef250120d6d005033e0b9c8644189978a2f0421f89f6830f434c27b929482df01b40b741759fca3c2c13490b882df13c4284416b80da58520b4c4f108e6260a0b3c06d010637220afd0df00b505561be8315210628d44fe89e127c102a633083168083063c02040a785fa31a204ec1391635020e036800c80cf13047958a9f24fd019602381290c5a011c0648a29291e04742e38169014e2f540af8065010604c418c8a9715f2075c5f9824102aa019c14f93410fce1fa441587c104fa4b5c10c8a6d295e121c60840678482465c2098c11022a019c607809d0122280c22f9625250e0fb42af8336813b0f043274067878202745e487c10f2d01960538bd500ca011c06482af09aa4ddc1d49527082616440e1816b02ce4b840338504814f0474023948f02d21cb451485c70782019406486b5065616940988a9717e6530415794ed18222be4911864b10a630540538c130d32131c8f58860814f05bc6778ae509a612f2032c04701921c3c349871100ca28a405394c1055e1a9c41a8339066e2f540e58219015205a60988c18823b04a4aa040a98e4a04c4608864b159610e460740a794520f04a47869302520324053808301520c741a885c70e5a2fcc120832b17aa1a9460992990fd21f943e08861118e192c10c94af182102a660c8c57171606b460040a7952e2ab40d68a90810755dc0af8be680cf032403382ff0911019e09480c900ce4d340418789018202fc02f818701ae35541f380210e2e198c116953709be25f441089e68107020c0328067291e029c9428129269a03240868105271242747f680a926c23bf40b48af918322a5c60b885315d6306a054cd5524ea2a12053c1690d162a5a041c067008e032436e8ae51bea02fc06094b909be1682033c04702520a72032c047025218b2023c0830192089c023871b00ca019c13a814b1fda029c701408384ea052c06480470e3601940338fed014e02a2033c227023a020c46188210e2e095460540658192089c13a814b0252101c0338fed036a3052023c0c929be089c13a814b11c2011c4ad8391231a01947f640478192089c12685d90a5a15748f7827511c208f4ab691530156011c1478c068153032413a8067044e1c6c11d816d04aa0acc18740a78192089c2ae827500ce029c054823c829f053c4dc40a9844e09d4470871b1bf2546415940a7aada0be42094067819223840a5815b29be0e44032c0c9044e093403281bb01510196064822700ca101c2ae8b2f24161f2412680a7002a537c8f78cc300ce08ec1df856528360fa2033c0c9066e05d4033823d02da0c5c0c486cb1abd062639e86e10a3505d614f806705fe0bec9ac948f025214642de8449019e2c140a0817480cb089c2ae811d010607cc38b818900ca2cba0c4c0830e2e089c08e8821245a16cc9ae82ff04aa1c6c11e415b8192089c7ea8083245a1c5c32f82a52a0a)) (q (ReplayFast.packedGroup 6 0x23c896809b18a209e40ee84c92706315c24d8183030206c4621813b02722ffc26e8459228219443ef8a168137023c35a912d03c21cac9e7914b0fea224c41587870ff6261c4c5857709a2310caf1809a811f078439586b5279e452c3fc87ef161601bc04f808f18964a0c25983f10b3e200a047c09f00de078439586b5279e452c0508c39011e285c05c80a3257e315a051c6b5279e0e8c2bb8c42811f134c252850b0fe21eec3fc88150fea20ac059909d014627cc225808f038a2e2462b8817089a173c96b922b0e9245bc2428d41237e10ba04fc06f03c21cac35a93cf22961fcc44587f910aa2c2c628827903ba315c24d8c43016a027c62584dd014255949cf40b583c21cac35a93cf22961fe442a8b0b03ba126c621827918ae01bc1dd8075142e0284ab28c3909ba10a462540a183c21cac35a93cf22961fe43f78855161602d403780a100ea285cab295a518a209e40ee8c570936310c26e8ba3194a312a05ac1e10e561ad49e7914b0ff21e3c585912d1bde3144264818109b249c45ff40a18846078439586b5279e452c3fc87ef1616028462884451bde205c625916f250650bc25940a183c21cac35a93cf22961fcc44587f910aa2c2c13c81dd18ae126c6218659013e312c1fd933108b2379204fc85503ba1fbc3c781e10776055c6d380eb026602d40db409b98ae0c740bf404b82c61b2a01fd565250a00fc025823d0dba0a6c0b68959091a026c56f871b25e6483c2de409b802615f445491510a664bca042c16d0479012e025803f2aca4a140c5823d02da0c5c0b684750de6488a025c03f2aca07c4059804b047a05b4255930f279a0192025c2d9007e08f414a816d15ca37d418b404383e2437a01fc2950096559401f804329aa07c40098d0b2bfe0abcad2821d15b2019425c404b847236d2021c2951a2100fe02580432aca4a140c5829b01660b2c0098239007e01e46c39209148a448c57d4079a396589201fd565250a062c05982cb00f2073406d803e80f30a6c6c380792411012e0219565250a062c14d801329aa27b411c8d872412012c03cc0790732291203cc0b30596019483b404b8536482466e8ce51b02291414f93c106c62a62021d2852aca004c0fa80a30472010c55b804b10fe0abc3b9404baaca4a140c581f1053602cc165803f005e33743a08ce50cb6490c34483d705b20c0c00388ab0bce2d5a021c1f504724a1442e80a3213a55940c5829b01660b2c119828d007e010c064856105b1010ea2c8642807f550c83b4009a2b20a540f8804b04760024683803f00860a6c101845f07524f2c03c92a50822086c3bb81a30096080c00480431a0e0eb414a83a927961044043841b22aa1e2459f8203198e1ecc0b84079820e336c20a8c94809708d48ac83070476012c11d83070d1a002411d8307060a01e405d83b705f20b2c0fa80430d6a080c02d8c290136021403580290a8233042f3817701ee4282042c05b03e207d49b0845f0dc2287c91c4079a50a559402180c30142027c11d9159060a0c1c17c956d01c61a3406d80790e0e1cf40f8805b11464d8203cc0c3013e0544021800900f21b5c3528917084101e623386ea809b07c41a0403f846a013400480bf04060304683803f009a02fc1018085075e01e45fd8788809b55940268043046a0492026d5650086002411a94bb0675010e8ac8307008608ec025c68d01b5010e11d945f076e341c00480b3046a010c87b8e9521ea411429d85e71f71010e11a804328be0edc8ac82cb2c3e002403784110836022c1da835924de012c85090f31a6243b2025c0b30096410c74990a3004a00d4148404b8536179c8964043801255946839159046a517cb0f829505960edc0218ae500960ed41ac80bb02b201342f38bd300b636d4035404d876e013474890a1115e410407490d882b33c748218e932146436c01480e983fa00d40658bcb07aa070205dc0bb1e3d012e0f683a70ee5010eb0f945f250a55941018043076a07b482f88cb08ce038a021d1590596587ca2f8d07250a002410183a719de2ddc1bd87051752499cab281f10086119c9d781a280870a6c61488d121da5094633400980960a6c00494ef0b7a163c10d93c10086075c3958a448097010c004804a8087080c38c400980120eb48ac4009a8be080c0ac915909e24ec436f86d503e2080c17c848d144a589410d80430ab6163c4568009120203a20acc4f127621b7c36a81f1053629142dc8159091a2bac50e8325050d05660f8829b27ca056431788dc83af0a6ca7785bd0b1e086c0f893e52412075c6c386dd0b3e0df410583eb148a4a14037925e809751dc17c804a83e71a1457e41db9b6a036a0ecc2350aba55b20dcc3070d1906b6a2c912282b30a6c502412580920cd2025c29b0095015e02b819e81b707c4017409d9d7e1082039c01329d6321c8b3403f8aba022c0438bfb109a075419a88210e0e23ec76b403d9392110c585402f80ca3f52011ce4f2002008c803806d1fd6050401f81f1152e04c4a2c8aab08322832011c02f08e6400c017816d000e14ec23c819f007a3ffc2cf90011c9e179c28681591ff601cc9fc91a108220a0c0118ed480e7393c0128007200202747df402fa012150401e8fff2002393c039800701b6106c23a802f226a067c32e81390cd229ec23040dba012167c80090030de6) (q (ReplayFast.packedGroup 6 0x31c01c806d052e0e9c9e5819d00de028400681290e560e6c1e587f30f6a09cc136823d21224f447fa86bd1ff20bf468588db0b2610447f7407f818e067497f803900da0a5c1d393cb032a065c0c6817301420034094809f0e5602b41cd83cb0fe21f8c3fa88931e4e56d416585e3131208f484883b710ba1044044953d197e008403f80c522ad01feab184c30a1a2f8403f8c4c818f031cb3480a1001a04a404f872b015a0e6c1e587f50fa200e403682970d6a0a6c0d1823d0432039c6e48d8f00de113c1da94c11a2254ac2198c23267614d496f864d065218a488d40e7807202b411e80a1001a04a4b3480c703460a6c0fb809f0e560e6c1e587f50fa201b414b86b515ca039c074862681cf08641da836d06ce53042c5828d039a075499d832d0a69031eb34809f001a02b41cd806d00723c9c14b86b505960284094829b025a08f410c80c701ce189c5778deb208e34440e68c23027e01d47698a8d1e25039e14d9182818f00e4056823d043259a4050800d0252027c395839b07961fd43e8806d1e4e56d414b86b5053637246c7844f033633fc1da904725260dec688952b08720a7c99d95130a6902b6006809f0e560284094829b13b22d6447f87f910aa02b452980b515a209e4b348b54816b003414d89d90e560284094803900da23fc3fc88552b6a4b144ec8b5521be2b9c2a592af16a502b601c8297015a4a0408481eb15ce4a4c8b9823d0baa344421c40ad801a0a6c4ec809f0e560284094803900da23fc3fc88551e4e178c4c48ad10a3a2d5457381dd12ea2354414852a813f027c056806d0072434c2f1898909cd02b604f92c500da0a5c01c960d01420034094829b16de286c5c68c3d0b9e5134975409f801a00e4036829b013e02b450d8b5b18aa2c3c03a89050e3e56d42ea8d5d189d02b639d803900da56d4a7f409f84ee028400681290072316c62a806723a204240f587f522e6051c3e8823d17d2044410c937280cf316c25f8ab0801b2d0c073829f0536019c01c806d016a02840948297001a031c22795b515f2027c60d8c19047a03a41da82af179a34449308743182a3cac42c80ad152d03a6036829b2306363a073c03900da0a5c00680c72b6a027ca4080b500ce0a6c10083b4818f02d403380c7076a0284094829b1922027c165803900da2bbc04e823d1da637ac0b38883081a0d9c3cf8f151a161d243a88f12818f02d4033829b19222a8405081291e21019e05a829b013e00e403692c501ce0a5c00695b500ce031ca8e8b43074e087427980ee818f02d460d80e70536280c07192c516860a5c5bf8091007201b4ada92af18261a640338f27001a17540b9809f0596028460c81290bc62624b07953d179a043427980e906fa0e9c6878bf3091e406c0ae845b0482031c0898c611f9d03a627986f50a022e3a073c29b258a3caa071c1e7021e4a0460a409f8536280c071809f2502043a04fc0e3052e027c05080b519f6306460d872505364b145a195c915f20ee464889a709ca4ccc60940e3814202d45d28c1b18320a6c5018129007201b460a81e72b923cacada8f2700ce213ca9980bb914616ac3ed409f816a306c05088f9017630545f98cfb007201b414b8b7f168609041de8c1309b2027cada8a9e817702d460d8bf3007201b4b068297181e2dfc5a18fe7258a2be205ac29b0e7600e495481af1829028601c806d0235027e14d8f2a813707ec0ff826e811f05b43474071811e285c60b8071013e314405d80a1016a040c5ab829d02c247443f887e3087e30e405785df01362ffc99b83ab01860b0c20b409b8136312c1c0869f02ba0d948e6823f053e302c3df8be5264e2eda061d33707560b0c37940a1811e285c04f8c51182e1cdc04d8c4b0142023c05d81030186305c098805a818701c404f949711b22ab205dc08f142e027c6288c170e6e07a4038809b1896262462c86990986038c05d80c32b9e4b0491387f90b3e4e7c3f7842111b20fc41fe83ff155a12bc24d9497089a310caf691a481c7027c628809b18963164261808f182e2624037912d01122d5c1cd9227273e0464556849b292e310c8aa865902464c0c24a40c386fa0e5ca8e8bb68177027c628809b189631642618c1703d201c458593cf048a4b041f89362816b023c50b809f18a2305c39b809b189602865858b6302ae44a45ab408f982e01c404f8c51013626240f88aad01422d8c0478c5916ae2da4913806b0c760a12050c9890e3101c62788c5900e207c45568c1709e6023a038c09f18a2285c0f384f118b21ca4260809b189613cc5858157182e44b49e79129048a01c4960876b0b0a150421f91a722be0fd204fc09f182e4a0404796391559027e9548c588137026c05a80a118b24f3c04f40a1a552026a04fd639013e026c2bb8c43257e028205ad2810135028662b8725155a077c4c3898b182e0474ae787f50ff613aa04dc09b013f285c60b80a118b24a9404f40a387f62c844be40a1942e07c455689890e32023a04fcc511312136c35280a1182e027c1be8857026254a40738719176e0e54585409f982e02846288989244e039c38c8bb7013e2c2a050c1f1155a3144035849b0fba310a04fc1f1155a078c39b914b0ff21e3c3fa87870d4a136c0c283c500de1b64621409b8166136425a408f83c21cac35a93cf22961fe43c788551616) (ReplayFast.packedGroup 6 0x3fcc747895121e240fc17985452b11028e942847919e6265a04ec05b250a2f4c14d8d5b012a11bc1db8cf3017e027427e8d8701462a7205fcbd303e20a6c36e840f0436361c9f2813901e1025602d956517a607c45d1847b22320aac04a809c817b0bcc0e740bb85364d340f88bd30346022cab2806b052a1c6402d94fd21be02ec04e8dc908ea05a205dc1f117a6016c6ce829b269a068c1be891d15b208f49f288f110862a140d5408b80d60a545e981f10536107406080bf0116068c9a69167010e10445f691550f12277c0a9829b269a07c45e981a300b653f486f8d9d257a4f441dd8b2527ca210c3fc813529a206da045c06b017e459c20e889b132e0dbc6da406b80d6004c14a8bd3053602ec20e80bf0836022c043841100b602f46c78809297206942968a4524121e4c1cc88d1218d02f65e981f10536361c88c954b22aa0f8c1fb40bb807e55940358bd303e2016c05d862722322ed45d182bd08ce100205dc05b250a55940098bd303e20a6c36e8419272a02ec6c3911929fa2b6205dc03f038e41d2035cbd303e201ac36e841d08324a1401f939500b6437c6ce89772a9e41d2035cbd303e201ac313815e80d702fc009829517a607c414d805b0972437c6ce806b2972512c38c8ddf227502de3c88492811f023c5fa40ad99620d3c1c340a18bd22b92049c5d70bb618c2048c9fb08822f72020c0911d0a010472780a101263a82050ce85000e02840568e790082393c29d80b71d4619cc11a80f51cc102de05080071d0a3a6c33b857510da1d6c0568e790082393c11a8e61063645643ff82cb08060d5205ac00d00e102860208e4f0122001c2f380a11d4102b60208e4f269e02b402091591c9d02b604880411c9e0c040a6868d0add02867428093836a4564246841d046a103cab2821b01b64f340d64091808208ec72740418082082c04880931d4201b40da8e8503e200fcab2823912b20d02049c04102da024c751409f83e21c64a3140938122389413485430b3e00ac10580a1033e224417987a72312024c61740918082082c20e8ea1013e3924030816d1d460dbc05691830822106ca618e9d01221af40cf8bdf05e611c44fb818917824b142208070815b0a6c020841d1d4205b41b78ea32986022c241819f05e6050a04fc04102da027c75140a18082082c048c0911d09027e2a1841b08223a7474b86bd230221dc43c88470f5222440cf846f1d363a6428684a7099502660b184e9273d0106742820b015a001c04f80a11d42179c11e85e9116a3a5c2c28ab31c4a106c8c18e9d298e010404c40ad800e027c0508ea10bce0a6c5ab800701423a842f3820b019e02fc060806103e20a6c10580131d0a0a5411e8809279614b460488cf06e2104c4af919d1511028636e81b4813f39bc003809f1d4206d4059841d2ace389204fce6f041639242c3809f000e14fc2f385ad10f21ea45e1856c813f001c29f8e6f0b0e179c1058e490b5a21c43a68ea325ca19c474d407d804e02e403e88b88133067c173802d2afe1e9c41b80071d36100c28686770945024e06789651c49024672785430b3e3a6c23a8e9d0a1a024c23c846f1d463a6433a86bd1c2617f4446820f108e024406784cf06de05cc3d7409385d205b47514091829a3f2c0f881b5019e143c7384083a1ee0b74851407f929210b41af405393721274508400d81060a5c03f80a1001a04a401c806d0536178c048837d01ce1fd43fc87f10fe61f34449877b0f76222c04c95b51e4e02b4063812d03c24b1402980bb00ce03a405a8093013e02dc05e80ea816f06cc05b8144813f4b14096809e81d70a8426b889f0e02192432385a70b4609fc2b889311259024e09680670c4207841be809301d602f413f92d70e0230dc0fc811e817b18841be823f286a0a7c17a82f704ba096c1c48139017903ae4868b86817702ec04c40c7815a01b401c95b505360284006812906fa039c3f887bb258a031c4f189d901d2286c39d85312366244c5e48a0e81d328544f586210eae51a40b28a10818f4b14056803900da56d4050800d0252031c0298aab087e2a942ea92af21a62aa4aae8066818f178c4c48118817701b401c85e31312061a056c0a106fa178c4c489e5076202b408c8aae815b028403689e518b60a6c50c80391e4e003409480e70ff2215409692c52676314c16f8c4d0a96027e05d93608133024403f803900da56d479383b921a6174c0b7409180fe003403680912b92071c056853107262e82048c0a1025201b40638d8f013e2024a72823f05360284006812901ce1fc43dd803900da001c03f85e31fd608f4742853f004e08640488b8b16ea434ca028b3b1719024613d827d012202642a48dcc81cf44cc1e481e51431031e01c8007013e01bc050800d02520a6c4ec8b591646079439891bd01221fc48a087bb047a54fc0368feb2196419c2c184112181027e03f80a1001a04a403685e3013e0b640568f111fd6432c5669066815b2cac03695c9038e0dfc2988b3c813f2b9404f807f038e0284094806d0bc63c447f590cb124e430204fc06d15ca551203fc07f018e02b40368297014204a40b38627074e094412784f3080901fe063809f001a02b41cd803900da56d414b82cb014204a403f8007047a3a146c78feb2b5a2b949e5879f218253b43a4875113a101fe03f809f015a)))) (q (q (ReplayFast.packedGroup 6 0x30ac02d405980523a3c711817b02ce3a4c13586c3058a016c74a850d099e212442288470f5221d444688bb0c5651bc726403b8082059c749802901ca388c0d3803a805311cc23a841b076e059c7498e951c4600a40c9840d1d120f542c2805915a60104b0f8e7702ce3a4c2a082350476397c748821f0a9e379a0c9c3b71d2a059c7498e4d08ce3a2c413805a831b482c744404b8772012c1d8411b80f20aec08d4165824605920a8c5e9014904ae084812a81c7079407140c382ce030a0a1c143077100460148010807300e40a8418b828e33fa0c4ce590951055609b8b3082a715f40aa40eb8a8646a4248927c80db2c2403a8056802f01b400b403f81d62d3401f8152830f110c03941858e5a17aa05fd349017d060e8fd8109221104160828cb88303110c262806682ff202c03b401d8bba00720bbc6fb14f6363c3138199015105c630486af00f105be7e182631da1024617682e7218d00fe0f2803e8013002404841698012248a00ec01d05450266004809880a7002402940c38012030a01ec0090079059e00481b48217002408541658012317a0b1c01d2101056e00e815a802f002400b4161801223f203dc00900f5053e004814e82bf002427a415d80124d42081c00902050566004846282ab0074240415380120a9a0a8c0090b0105260048408828f00246a5414580120a2a0a1c01d03a104fe0049500827700744674135801250e2099c009160504a6004876c824f00241564125803a351a091c0092ac103f600e80fc823f0024ab7411d803a478a08dc01d1bf10466004948a821f00240c94107801212b207fc009192103ee00e8cd481ef00246b640f5803a330a078c01d08fd03be0048c7281d700249fa40e9803a372a073c01d2bd9036e00495e6819f00244e040c780125242060c009273d02fe00e80fe817700743b040b3803a4752054c00923050236004808c814b002414e40a3801207da04fc00911ad027600488d2812b00244fb4093801227ba045c0091361008600e8020810f00244ff4079803a14e203bc009140501ce0048a1a80d700244dc406980122762033c0091425017e0048a0e80af002450a404d80122862021c009138900fe00489cc806700244e4401f801227c200ec00900ed006612e82150b95005684180408027267ca35400980d600cc01f804d007e004c004837d00662f4c0f89123255a2fb400a82070412293c4b4816d0626039400c894b2aea05246fd8723076a542410d837b22960fc40a981c3250a1fe45d1806f0f1e1fbc2268087030612c44844019802a293c0b68bd3003e006400e803f0066448c1b48d5b2c49005601f8bd30066448c0098009002a1c5c32c86550cae086c1a983fd1b9608f200ac295002600fc5e980332246005417d8309255a0294004837d008615f44b88069076a351c033807315ee33540a9928500be01bc495823900ae049c299861908d611fc391808700f242aa043cbd311a101e60f880790f360724844407983e207cca09922715f101ce57294b91be9019e00d8b8f057d0056956803f0026002400a8295008615f44b8816d1971005614a8067002a4ab401f80130012010c2be8971076a015c29982b71959015e63193bf00ad019e01f8013001224ac9428295008605b401080a924e9015e4f680732579010e11e8d1100f100feb338719007e599c5fd801300662f4c0438d81076a33ac33f403facce2fec00992ad00ae3374b33865b07720ebc39c853d05761c7439085d71b95004ea668043007e00cc5e98067010e0bbc32d9347002615f428185f129c5019e021803f006607c422f867f005d010e01f80330086036c026863d17d5010e019801301b6013431e86ed0e7215f418f87b0807f00cc021808b00ce013401f816d06dd019e045806b0086019c009803303e20a5411e8d1100f20d02045c043006608ec0f881db068101ae06d8032808701ac021405797f653549618ab68087019c00980330536010cae0929b05de015c034c29b290617b410d40578126586c10d404380ce108c021801300660bbc334809500d2001c04585e717f608d402b8cdc812b00cc177865b002608e4880408b816603ec2ba406780662f4c033806b010f07c414d859680af010400980b3200e027c02b406b8066036c0348235007e021c3fe40698cb6004c880406780662f4c891404397a60a6c2778315210600cc0f880670086055438b821b16ba0a541578ae506e9010e0f88a3517a6297c1d2849f06920d4402183d90536138c18a908317da004c35586af0d620e3c28988511056121c29c856307c2380c5e84067862a420c00980670e1e1c146a3940c80cf420c18a806b0086019c10d80690026527414a8a0706ea0abc688807387fa372c29c823d07ca55b2035c533056e0a54a32406780261c4421885d70bbe519415b92bc80870c54021954b2c4a073420887110571010e5e9829b09dd00ce0359159059600245e981f100b600cc18583b700e618fc23986410346488c23e8041218e14341fc403380d645640048bd303e201cc019841d06de106ca618db50df6019a019c05b00122f4c0f880b3046a08ec6da80431b3a3bdc1cc8007008200cc86688a7207101ae5e981f100d6022cab280bb00b6025420c847508e613c423384f313062e8c6e49118812b0a5405980a30d1a025404e8239089a) (q (ReplayFast.packedGroup 6 0x2b205fc239023203040448093017e34bc3469205229250d205fc09302ce018411a8dc9023203940608009017e29a2060c0890126059c0308009060a0c246e480e5023208e434680db269203f2044c08901270a0c04c408982ce018411a82d880f70c34069801e80e31104a15406180c208d4004841d08e601ec038809902320a0c0a68d8f1c2210dc04995e3026501c6063806108e610740048099024608ac14184370112050c31a807081134bf4052407b88f2018611a80090472018404c8119050610746c7868d0132106c21b81332c020292030c239046a03940758061032e2a0c03180dd01120082030c099001201ec07b80ef02ce10dc05292a900c101ee0a6841b046a01ec95483b900120264141822b0232048c20e80c080f7059c04c8283045608d411c80eb0232048c004807b08360306031815d08f653641b5859c80f7028c031811902460ee40d480df0a0d018e18982a9003d002611a816708220022022c19513e9002645a80091b92099470f8523029a01ac05a82390ae6375c2f38cbd1dc1002645a806302ce00241ff807b05b2026407280fb2abe047402280d501b2035c05180fd2211011600483ff013201149aa407b811a026407280fb0042063c03d406380120ffc45a8063011a026407280fb004207bc03dd55f01a9018e0b388b51b92018c943808f0232475c580406380124d5404c400981ca22d40b3800900c60474046400982323724064800900f6051205bd2a9002d02561fd80a48127173473881390181022e53d8317003d010e3359436803f02d400f8bb9257e032a00fc0cb02be007c04986692c72022c067849d00b5007e0af80cb2552025433496390aee13945d280cf2502007c28a851700861c1c0dd80b682bf032cae98def17662e94954800d02ce4a0457192df101a09120aec96308f504b604c9355250e02c208acdc905ce148a089c66925c9044627b80c3241503ee2ca809880c30264030808900ba0ed41dc80fb06d60adc1c8805880e718dc038402b801a169405a400d801a31540159639156100ae015812d001a315460d8bd526420d2c32d94f7177500ae0068c5525022c3c03980b5183658bc3fc878f0fe2016c0ef8b5b00ea110461e80990222044c0d8802b02b9044e1dd875902ae10dc1fd8c4e82230444089811517d2311c332947882bb2c3c911817c801b061c05a4009801a0022014c00d00510546006815082b300340b2414f801a05fa0a3c00d02d100f6006803c80f7003403d4145801a053a09fc00d02bd04d6006815c826700340ac412f801a2d5a094c00d0d810176006805c824700340a2411f801a04fa08cc00d0269043e006813281d7003409140e5801a047a06dc00d0231032e006810e818300349f240b3801a2562058c00d01b5029600680c0813300340524091801a1d12038c0b300b3167403c403b801a0582016c3310f6e4092000c001009d009600280251fe602441f94015a4920ee400a402b82720012004c07102d20d14004402996ae2d3c220806880330bcc1db4005805a001400c803b00b239340b38e931d22179c0148e8f028e388c6f5802b128a0662016c03b00b239340b38e931d22179c1db802d01322acc71184111d1208dc050c53b194d02660b38059003200ec749858501423a2202cc1671d2600ec74885e70a76006400280291d1e517cb0f8d07076e456473b8e95059617fc06592b71162221c44487c710e62f2c2d483590b0a063201dc54d02ce00a41628e95256e00640028e93041600ec71180eb03120d9c90582c50076388c02c81671be90166105816700523a5495b8e930aa203aa01dc20b02ce00a41628e95256e3a4c00c8005028e10441db85511d1200b411b93ee803300a474781671d2639b401d8e4d27a2150c02c8e2300320edc2088e8901320b1474a846f256e0d5c745409980b2388c0028019076e10440b3803b27a239347498e6d0b0e00a474885e710020b2c3c08b572c0204bc573401982ce00ec9e88e4d1d2639b42c38005005a00641628e910bce1f8416d8b571cee151c0b588a4803300ec726802d01ca059c74985431cda00a474a8551256e006202cc03b1c9a059c7498e6d0b0e00a402c82c51d2a4adca544059807639340b38e931cda161c74885e7156500ee73680050076517c1db403b800a00a40b3803b256e026201dc0050076016404ccd071d2901660b38e930b0e15042d485e704763a4201dc00500523a3c43b8875108e21ec02d850d1a66388c8ac8d0706de0be474a8e911a9a39da002c0291d1e059c74980410d8605ec74a8541000a04a401d83b71cda05e4130874f10ee211c0c9400582f63a540b38e9300b23a240148e8f008239343648267076e00142378e8a807700a40b3817b0de601647478e9300821b0c09483b7033600ec03080a917be36ec058847101324f049e584e9238e0a0c971882c825301640148167025210820cdc17b062245620bdc1671d260164744858500523a3c02086c3058a3a4429d85e70b5221c43a6842108f20edc3648e4d02f639b40548217298e0a0c53c8e5e82f7059c74980291d1e010402c8e8908f20edc3648e4d058a3a4429d86c306b609842d883571cee0d64745830101c229ca02cc0410822388c02c817b1d21066623c8e9482f7059c749826b00523a3c2f385af10ee211c0bd86c30327) (ReplayFast.packedGroup 6 0x3e05a80150cd2006c018962f0fe6222c071802b04ea059c004800f0026007482993e30066467c7574013816a003c2f280150ad215ac0188443005619a400d962f0fe61ed404d87fb08820eec396866d0ce21c0c00986950d321a5c01a879d108200e461b9273189100e626080090a2a145c38481bd052608fc3eb84cc806b26144bd8def1301003e01580b5002a19a400d80312c5e1fcc3da809b0fee220413a81670012061407685c30c3a187c019879f22b617040078223208500ce00a861f0c4200c405a8669003658bc3f987b50ff21dec3c7802b01c61cb40048033006a08fc83c80a52502043a01ac2710e2609ba019c0751dea084c4a98027247d00c601580150cd2006c05a8077013e02740188057255200341cd91330fee220402d8033030a03b42e2861d0c3e170440b8446806744cc3fd92a9001a0eec05a872d0cda179433887030026042c26085150a2e580438381bb2662014a018c077016a002421e805f20f202bc018839907360e04019800d010e044412484708063002405a802b00ee0054334801b23a210f402f9079047e1fcc44587b504e249cc01b806714620032015c02b006200d401bd2a9001213c401b80c30162029201bc16700de0054334801b09e21084954806d006e02d404a8181007900de05a80150cd200242218453014a127c0939079015e01ac34084fa806b00ac95480a5006200ac95480150cd2006c0049079086e4d549398111006a015c033871f006500d605a802b2552044401f95210fe61ed43fc878f047e002405880150cd2059c2218c4915ae2c240ab826d02fa082c2f384110cba001ca2483a902ea0b6c00f4031805600b6954814e803b1bf4021401b84ea052c023815a802f542c00f4015802e4aa401580b5002a006c1be801d009a3064071812908821fcc61d8131000a02e43da867d01f500760b6823b255200ac0b3801d003e0ee42bd80190072018401b401d8afa1d040b6823b01324aa40049249020a03c473e83b4803700540b6823b002e4aa401581670012022c00d9007219601048259115006a5084883401b8132005c954800d0012488c1cd934b2b8e3064a8881011cfa03a200ac0172552003400a92230736492460c4015801208f400b92a90056059c4198009047a082c05a801725520034393802b002a006c0268c1901c602e492f401b801208f40dc801d002d0056004823d01324aa4015850b02ce001475a801b002a056a00dc305060e006a00ad2a90029007695492490771005e09a801d0206005c04c8275005605cc0b38009005a05b4032801900c6022c00f83a700e600c40029043076e43dc01a80bd12a6438c3cf80cd27b500c600e8173026a040c0158017005a05b40328167003201cc04c8275001201e475c905b006200d4288851f07b501e600e8173026a040c0158017005a05b40328167003201cc2a280791c8a33143d38783188a03ca03cc545013209d40b38009027a1e7c8ad80791eb604dc0e9940680f302d401a95890a2208841a28443182901ce0b380190012395c7e08ff71ea200d409b93d280cb040c00b810900ca043401cc16700563fdc2be80092b920d04803881301660ec463481cb0072046a032c16d0206005c006802b02ce043400f95c9006e01840bb82e92229018600f8167032e31a46e482e900fd00de1998082805b007409a8103002e0162010c2e7033d007609a801d002e059c27e401d80b205b4010801d08ea022a00ec059026a0084016801d05f6059c27e809902da0ed409280a501f6092c07380e908d6186200ec09902da002400e8983006d00760b680630132059c39c857f003a05340a9864501460b2405780a4805b2e7c0104019805a3fdc00c90f680b3002411e4037a0f20292010c135001208f40b3816d14b600ac0109223027e4432010c37d016a0034393802b02ce002401f83b507720b2c01088d10af240747589057225e00d42a291bb088637dc6244021812a49ba00dc56702ce00ac7228eb905d6007c3468064802f0294006802b041602d40048099015e177c83c823f002e053c221914f073607a46b08066802f02d400687270056305402b839b24ba573a004c01b2552005c0498061046a3724004861b003608e46eb86730d1a1a2c55782570191002602c8061046a0084049807f02da26946e4801b2552387c00488e3006e00ac23c8ee1280e3b2a004c09900122eb2010c23500364aa4030802102ce024c03f8dc905b20c2404c80e502320ee4144812b0212023c0174059816e006a010c093046a0184010816700fd00860108093046a0184004816d0c1a056403c805902ce0b6202cc167044a2292010c01b255208d40df8061029a026414182650ae601aa000c7830ece000200dc0210126059c03082351b9208e46eb807300fe19cc70f80bf0a460344031913501320a2408c80590112002400d888f23261ad42fd861716f23b62010c167012608d403080bf047201cc6e48dd700fe387c29180d1212a03940488ed902aa03140104091846a02fc039806301ca03840104073813208ac09180590126059c004807300b2048c06087530c660242060c099045601e4049816700c208d46e4823900b20024112804680b302fc044809302ce0184004801f0132048c08c82350456372429182d105d6030403f860d0d5a0162060c11502de))) (q (ReplayFast.packedGroup 6 0x4ba002c0310d1a000c00281190109001600e80230341000e018800d001608ec0088d83000a294c5ac805b007200cc00c800314cd00460058235007600441f48fcd004204b2008c235004e00a40128043047654dc022802d002600fa005c03525520034018801116b6006c0b6871b2c9e002a00dc031025e08f410c81191686294c59a8b5903c254843e79374802300bc006c00d047600f2006c031006a4aa4047800d16b600440b68679001713940054011806204bc0a8801b01d608f401b8219168601a45298b3500822d42006c0350062180c987400b801a002c35e801080070264001801e8037026400d801e808b076400f40018002107a021c391013100fe1df8098807747bc04c403798160262016c24d013100ae1658b6a805302ac04c40278aba007a012c09929be007a011c2cb29650086157801e80330c1400f401180023fca007c0011fd500360008ff6801700047fc40078002008a001c00d000e4aa4086922280030054105823d000200140018db52a1600b2003cdb521bd00060b3800108f200543468007012e082c11e800916b1001e1058015047a00242cc8029023e4aa49408def21550006007800b004e000c165820b000e018c0428009041a1e9c3c18015000243cc85c87951f6500060078001001700e463f40018002009c00182cb0416001c0318085001208343d38767001e013c005814d00d614fc3d0874d0ee21e7c8b783b71f5619dcb03807d145e11048bf852507ea3e8a007c00f00220006105800700c6082c013800305960214004820d00021e9a008c039026e016a007c011076e150c01380030596082c0038063010a002410687a70ece1e7c8b780151f52003c01c8a4b08220144005812f00e23e82008c02700060b2c105800700c6021400480110419003e01380030596082c0038063010a002410687a10e9a003c01b40118f421d34007c0030596179c64b85251001000e00f8007002a000c0218479000e0ccc92740038416007c0038003227a11e403d4003803e001c1058003000a396416782e708f238da001c20b002a08f4004801f000e009ca3087a70ee2000c04c80e501d604642f481830f02149c8848173032204ac05d847900aa02043bf40038416005411e800928c21e843a687a70ece1e7c3a49165004e14fc00f8007000602b400c814d001e00e4171804f0022002c13a85e9044e4fb45288a4d067e417200cc2cf05b60eda008c20b000e007c00180ad0226001c00f801111ce3444007814d04160aa4239840b26c100460038f6f05ce426a007c00711ca11dc02d40078056003c0088479003e00541058019047a002420e8015004200141db87bd004e0bb400384110142430200cc011001e00540224011802a082c008823d0232082c045800f0056007c813883b0a66185441f923d06f247eca314011801e10740158015041604840638411013208f40ac868d0012089c09189910d5a001402d859d00220364651818b02c60d72008c14d007210dc023400f805600640b3820b08f244d400f800f004200141db805b0f7a189c01c82ed0a863c4410887a7002211cc012400f8056006423c860d009200ec23688a51722003c00a801f007e082c0b38115029a012c88c403f80b60b9c7d4403b803211e41058167001e00ac00f8115114a00543068049047a11b45c8814d0cd244d4a1d87a10e9a0134301803f0076001417392e51c8900ee01c803a807f1e9c3b8879f22ca082c00f8115226a016c01f82e706b23d8c7638b15076501361058479226a00ac00f811528761e843a6879f22ca14fc9eb8359007e1eb402680051c7a0b9c6888e191c6a09d4903404da8761e9c41b80390946142c88c403f80b60b9c7b18ec7048e3eaa01bcec90b323eca00cc20b003200ac00f8015047a02642f482270452409c41d813b27d10066015801f02ce006400a868d08ea082c11e80090132046407282750bd21a449928991136617ec1ac800500b6015401380370f3e1e948b2887b048641cc836907120de19c43114019802a082c00c8331076e0bcc78f837721e900ae0158099001a4a0408f402b80a6023404c805d01de02a4083804d002a082c11e822700560c0c346950b083a00fa015c317005605c41bc4053809a082c029810d12fe069a029c015041601346da950b047a00245688053060611cc0168ab880a7059c026820b011600546da950b047a00fe23a803f001200b437d8b5a809b082c00a823d00120bf417d837d053e1a340a6804d000a0edc02d813914ba0024097821902322944526868328d501360a680150d1a082c11e802d801200b2022c20b010a012417e83b901d60464022404780d6295405a402185c20082021c20b0dee491a020c345022e1f3cb17403f82ce11e42cd403d9b6a007a01cc1410fa9005600a814900624d5401440158cba19a400a92bf023d00de2138210806b00c408f40338616007a018c00d013100ae015808a805b04646c1402bab8601ea00ed50f14a1006ea6e8390802703d42b2400f8092029a006c031001e004c1cd800d0702006c95480b508862ff427b80c280370e6c00692a9016a110c56b4013805a003c9119281029d003e007803101c600ac00a8147029e10dc95483fb250203fc1c5400f806200ac00a8669003602d4004962f0fe61ed4007800d2552029483c80370cf9) (q (ReplayFast.packedGroup 1 0x401a928125520e848088257047a003c00480f9166d0016a378003802e000600a800328de001402c800302ce04bc0158000800b00140b380310002) (ReplayFast.packedGroup 0 0xc01a928125520e8480880010476001a000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35885 : (runProg 6 (evenMask 217) (s35885,get4 s35885 0) p35885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h84 h86 h88 h92 h96 h98 h102 h104 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7243 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4847,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),(R (R Z5670 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2927 49),(R Z6684 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3829,Z7443,(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z4981 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2197,(R Z5958 u68 68),Z2197,Z2197⟩,⟨Z3097,(R Z6816 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z491,Z4142,Z7721,Z491⟩,⟨Z1323,(R Z5147 u96 96),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6150 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6943,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R Z4571 u36 36) u100 100),Z695,Z695⟩,⟨Z1502,(R Z5462 u96 96),Z1502,Z1502⟩,⟨(R (R Z2694 u100 100) u114 114),Z6342,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3417,(R (R Z7113 u92 92) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3697,Z7290,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z938 u20 20),Z4879,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5730 u96 96),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2978,(R Z6718 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7575 u92 92),(R u79 Z331 79)⟩,⟨Z1236,(R Z5010 u96 96),Z1236,Z1236⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6008 u68 68),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),(R Z6837 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4290 u86 86),(R Z7835 u108 108),(R u79 Z550 79)⟩,⟨Z1349,(R (R Z5316 u86 86) u96 96),Z1349,Z1349⟩,⟨(R u49 Z2510 49),Z6202,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z6987 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4706,Z719,Z719⟩,⟨Z1518,(R (R Z5522 u36 36) u100 100),Z1518,Z1518⟩,⟨Z2757,(R Z6464 u92 92),Z2757,Z2757⟩,⟨Z3489,Z7149,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R Z7340 u92 92),(R u65 Z128 65)⟩,⟨Z1025,Z4916,Z1025,Z1025⟩,⟨(R u40 Z2040 40),(R (R Z5775 u36 36) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3010 106),(R Z6744 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3973,(R Z7635 u92 92),(R u88 Z393 88)⟩,⟨Z1282,Z5052,Z1282,Z1282⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3196,Z6888,Z3196,Z3196⟩⟩,⟨⟨Z585,Z4418,Z585,Z585⟩,⟨Z1397,(R Z5362 u86 86),Z1397,Z1397⟩,⟨(R u49 Z2546 49),Z6242,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z7035,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4749,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5565,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2808 63),Z6532,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3540,Z7186,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,(R Z7418 u108 108),(R u65 Z226 65)⟩,⟨Z1085,Z4953,Z1085,Z1085⟩,⟨(R u106 Z2116 106),Z5833,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z6768 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R Z7675 u92 92),(R u65 Z452 65)⟩,⟨Z1299,(R Z5104 u96 96),Z1299,Z1299⟩,⟨(R u102 Z2383 102),Z6092,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3219,Z6915,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z646 79),Z4502,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,(R Z5395 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2635 113),Z6288,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z764 15),(R Z4797 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R (R Z5612 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2855,Z6620,Z2855,Z2855⟩,⟨Z3587,(R Z7222 u108 108),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7247,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4856 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z5704,Z1913,Z1913⟩,⟨(R u113 Z2943 113),Z6696,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3845,(R Z7479 u108 108),(R u102 Z282 102)⟩,⟨(R u88 Z1161 88),Z4988,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2215,(R Z5965 u68 68),Z2215,Z2215⟩,⟨(R Z3119 u92 92),(R (R Z6821 u68 68) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 Z498 106),Z4170,(R Z7726 u108 108),(R u106 Z498 106)⟩,⟨Z1333,(R (R Z5153 u36 36) u100 100),Z1333,Z1333⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6162,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6960,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R (R Z4578 u36 36) u100 100),Z703,Z703⟩,⟨Z1506,(R (R Z5470 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z6428,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R Z7117 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7295 u92 92),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),Z4891,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1981 40),(R Z5748 u96 96),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2989 u42 42),(R Z6727 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7585,(R u79 Z341 79)⟩,⟨Z1256,(R (R Z5016 u36 36) u100 100),Z1256,Z1256⟩,⟨Z2302,(R Z6016 u68 68),Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z6872 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4306 u86 86),(R Z7846 u108 108),(R u79 Z557 79)⟩,⟨Z1363,(R (R Z5329 u86 86) u96 96),Z1363,Z1363⟩,⟨(R u49 Z2518 49),(R Z6214 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z6991,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,Z4726,Z723,Z723⟩,⟨Z1533,(R Z5539 u96 96),Z1533,Z1533⟩,⟨(R Z2774 u38 38),(R Z6478 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3496,(R Z7164 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3749,Z7350,(R Z162 u20 20)⟩,⟨Z1063,Z4920,Z1063,Z1063⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5779 u36 36) u100 100),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3023 63),(R Z6749 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3986 u86 86),(R Z7640 u92 92),(R u1 Z411 1)⟩,⟨Z1287,(R Z5074 u86 86),Z1287,Z1287⟩,⟨Z2364,(R Z6054 u92 92),Z2364,Z2364⟩,⟨Z3201,Z6898,Z3201,Z3201⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4430 u36 36) u100 100),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1404,(R (R Z5370 u86 86) u96 96),Z1404,Z1404⟩,⟨(R u49 Z2595 49),Z6250,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R Z7041 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4758 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),Z5596,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2820 63),(R Z6584 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3559,Z7193,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3797,(R Z7425 u92 92),(R u65 Z238 65)⟩,⟨Z1095,Z4966,Z1095,Z1095⟩,⟨(R u106 Z2168 106),Z5857,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,(R Z6777 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z462,(R Z4058 u86 86),(R (R Z7680 u92 92) u108 108),Z462⟩,⟨Z1303,(R Z5116 u96 96),Z1303,Z1303⟩,⟨(R u106 Z2387 106),Z6102,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3223,(R Z6920 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,(R Z5411 u86 86),Z1479,Z1479⟩,⟨Z2652,(R Z6302 u92 92),Z2652,Z2652⟩,⟨Z3359,Z7081,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z4815 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5616 u36 36) u100 100),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u40 Z2876 40),(R Z6654 u108 108),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3594,Z7226,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z7281,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z4862 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u113 Z2953 113),Z6706,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7483,(R u15 Z308 15)⟩,⟨Z1171,(R (R Z4992 u36 36) u100 100),Z1171,Z1171⟩,⟨(R Z2237 u108 108),(R Z5980 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z6826 u68 68) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z512,Z4186,Z7730,Z512⟩,⟨(R Z1337 u92 92),Z5167,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2467,Z6170,Z2467,Z2467⟩,⟨(R u127 Z3254 127),(R Z6971 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,Z4630,Z709,Z709⟩,⟨Z1510,Z5494,Z1510,Z1510⟩,⟨(R u113 Z2733 113),Z6440,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,(R Z7123 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7306,(R u1 Z89 1)⟩,⟨Z961,Z4901,Z961,Z961⟩,⟨Z2015,(R Z5752 u96 96),Z2015,Z2015⟩,⟨(R u106 Z2994 106),(R Z6731 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z349,Z3885,Z7611,Z349⟩,⟨Z1264,(R (R Z5020 u36 36) u100 100),Z1264,Z1264⟩,⟨Z2317,(R Z6024 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R Z6879 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z568,(R (R Z4331 u36 36) u100 100),Z7852,Z568⟩,⟨Z1381,(R Z5340 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z6222,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7027 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4737,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5545 u36 36) u100 100),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2778 u38 38),(R Z6486 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3517,Z7169,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3760,(R Z7388 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),(R (R Z4941 u86 86) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,(R (R Z5783 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u63 Z3036 63),(R Z6755 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4006 u96 96),(R Z7656 u92 92),(R u1 Z423 1)⟩,⟨Z1291,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1291,Z1291⟩,⟨(R u106 Z2375 106),Z6068,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3210,Z6904,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4462,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1413,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1413,Z1413⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,Z7051,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),Z4767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),(R Z5602 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2834 127),Z6594,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,Z7199,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z249,Z3811,(R Z7432 u92 92),Z249⟩,⟨(R Z1100 u24 24),Z4973,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2172 106),Z5865,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,(R (R Z6788 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z481 u42 42),Z4102,(R Z7684 u92 92),(R Z481 u42 42)⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6112,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3227,Z6930,Z3227,Z3227⟩⟩,⟨⟨Z669,(R Z4538 u96 96),Z669,Z669⟩,⟨Z1490,(R Z5415 u86 86),Z1490,Z1490⟩,⟨(R (R Z2670 u20 20) u36 36),Z6314,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3378,(R Z7102 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z789 79),Z4821,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨(R u88 Z2892 88),Z6666,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3614,(R (R Z7233 u92 92) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7286 u108 108),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4866 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 (R u98 Z1967 98) 102),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨Z2961,(R Z6713 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),Z3866,(R Z7567 u92 92),(R u15 Z317 15)⟩,⟨(R u88 Z1218 88),(R Z5004 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2248,(R Z5988 u68 68),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R Z6833 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4270 u86 86) u96 96),(R Z7782 u108 108),(R u79 Z539 79)⟩,⟨Z1341,Z5187,Z1341,Z1341⟩,⟨(R Z2503 u108 108),(R Z6186 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),(R Z6978 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4646,Z715,Z715⟩,⟨Z1514,Z5518,Z1514,Z1514⟩,⟨(R u113 Z2744 113),(R Z6450 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,Z7127,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R Z7332 u92 92),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4908,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2028 u104 104),(R (R Z5765 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3001 106),(R (R Z6736 u68 68) u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u40 Z366 40),Z3927,Z7630,(R u40 Z366 40)⟩,⟨Z1273,Z5045,Z1273,Z1273⟩,⟨Z2343,Z6034,Z2343,Z2343⟩,⟨Z3188,(R Z6883 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z580,Z4390,Z580,Z580⟩,⟨(R Z1390 u92 92),(R Z5351 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6230,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨(R u127 Z3291 127),Z7031,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4741 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5549 u36 36) u100 100),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u102 Z2787 102),Z6512,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3534,Z7173,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,Z7395,(R u1 Z201 1)⟩,⟨Z1081,(R Z4948 u86 86),Z1081,Z1081⟩,⟨(R u106 Z2110 106),(R (R Z5787 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z6763 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,(R Z7664 u92 92),(R u65 Z440 65)⟩,⟨Z1295,(R Z5087 u86 86),Z1295,Z1295⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6082 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3214,Z6911,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),Z4482,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z6280,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7063 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5606 u96 96),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z6610 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3581,Z7216,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z268,Z3817,(R Z7439 u108 108),Z268⟩,⟨Z1142,Z4977,Z1142,Z1142⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5872,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3093,(R Z6807 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z485 u42 42),Z4118,Z7702,(R Z485 u42 42)⟩,⟨Z1319,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1319,Z1319⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6935,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,(R (R Z4558 u36 36) u100 100),Z690,Z690⟩,⟨Z1497,(R Z5432 u96 96),Z1497,Z1497⟩,⟨Z2678,(R Z6332 u108 108),Z2678,Z2678⟩,⟨Z3395,(R Z7107 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z811,(R Z4827 u96 96),Z811,Z811⟩,⟨Z1897,(R (R Z5664 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2906 u104 104),(R Z6676 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3618,(R Z7237 u92 92),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7244,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1906 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2930 49),(R Z6686 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3830,Z7459,(R Z273 u38 38)⟩,⟨(R u88 Z1156 88),Z4983,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2198,(R Z5960 u68 68),Z2198,Z2198⟩,⟨Z3099,(R Z6817 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z492 106),(R Z4146 u96 96),(R Z7723 u108 108),(R u106 Z492 106)⟩,⟨Z1324,(R (R Z5149 u36 36) u100 100),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6944,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R (R Z4574 u36 36) u100 100),Z696,Z696⟩,⟨Z1503,(R (R Z5465 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2700,Z6344,Z2700,Z2700⟩,⟨Z3418,(R Z7114 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,Z7291,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4881,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z5743 u96 96),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R (R Z6719 u68 68) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z7576 u92 92),(R u79 Z334 79)⟩,⟨Z1247,(R Z5011 u96 96),Z1247,Z1247⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6010 u68 68) u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R Z6838 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),(R Z7843 u108 108),(R u79 Z551 79)⟩,⟨Z1355,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1355,Z1355⟩,⟨(R u49 Z2511 49),Z6204,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z6988,Z3264,Z3264⟩⟩,⟨⟨Z720,Z4710,Z720,Z720⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨Z2762,(R Z6472 u92 92),Z2762,Z2762⟩,⟨Z3491,Z7150,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R Z7341 u92 92),(R u65 Z129 65)⟩,⟨Z1044,Z4917,Z1044,Z1044⟩,⟨(R u40 Z2050 40),(R (R Z5776 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3013 u114 114),(R Z6745 u68 68),(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3974,(R Z7637 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨Z1283,Z5053,Z1283,Z1283⟩,⟨Z2351,Z6043,Z2351,Z2351⟩,⟨Z3197,(R Z6889 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z588,Z4419,Z588,Z588⟩,⟨Z1398,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),Z1398,Z1398⟩,⟨(R u49 Z2548 49),Z6244,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),Z7036,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4750,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5581,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),Z6570,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,Z7189,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,Z7421,(R u65 Z227 65)⟩,⟨Z1086,(R Z4955 u96 96),Z1086,Z1086⟩,⟨Z2121,Z5835,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z6771 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4042,(R Z7676 u92 92),Z455⟩,⟨Z1300,(R (R Z5105 u36 36) u100 100),Z1300,Z1300⟩,⟨Z2384,Z6094,Z2384,Z2384⟩,⟨Z3220,Z6916,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),Z4506,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,(R Z5404 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R Z7077 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4803 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,(R (R Z5613 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2859,Z6622,Z2859,Z2859⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7263,(R u1 Z8 1)⟩,⟨Z864,(R Z4857 u96 96),Z864,Z864⟩,⟨(R Z1923 u97 97),Z5705,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2946 113),Z6700,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3847,(R Z7480 u108 108),(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),Z4989,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2229,(R Z5966 u68 68),Z2229,Z2229⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6823 u68 68) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4174,Z7727,(R u106 Z501 106)⟩,⟨Z1334,(R (R Z5154 u36 36) u100 100),Z1334,Z1334⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6968,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R (R Z4579 u36 36) u100 100),Z704,Z704⟩,⟨Z1507,(R (R Z5471 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2727 113),(R Z6430 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7296,(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z4892,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1989,(R Z5749 u96 96),Z1989,Z1989⟩,⟨(R Z2990 u42 42),(R Z6728 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7586,(R u79 Z343 79)⟩,⟨Z1259,(R (R Z5017 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2303,(R Z6018 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R Z6874 u68 68) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,(R Z4310 u86 86),(R Z7848 u108 108),Z562⟩,⟨Z1364,(R (R (R Z5330 u36 36) u86 86) u100 100),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R Z6216 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z7007,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4730,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R Z5540 u96 96),Z1536,Z1536⟩,⟨Z2775,(R Z6480 u92 92),Z2775,Z2775⟩,⟨Z3498,(R Z7165 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,Z7351,(R Z163 u36 36)⟩,⟨Z1064,(R Z4938 u86 86),Z1064,Z1064⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5780 u36 36) u100 100),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3024 63),(R Z6751 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R Z7641 u92 92),(R u1 Z414 1)⟩,⟨Z1288,(R Z5075 u86 86),Z1288,Z1288⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6056 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3202,Z6899,Z3202,Z3202⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4438,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1406,(R (R Z5371 u86 86) u96 96),Z1406,Z1406⟩,⟨(R u49 Z2596 49),Z6260,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),Z4760,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z5597,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2821 63),Z6588,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3560,Z7196,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3799,(R (R Z7429 u92 92) u108 108),(R u65 Z239 65)⟩,⟨Z1096,(R Z4968 u96 96),Z1096,Z1096⟩,⟨(R u106 Z2169 106),Z5859,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3073,(R Z6778 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z470,Z4074,(R (R Z7681 u92 92) u108 108),Z470⟩,⟨Z1304,(R (R Z5117 u36 36) u100 100),Z1304,Z1304⟩,⟨(R u102 Z2388 102),Z6104,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,Z6921,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,(R Z5412 u86 86),Z1480,Z1480⟩,⟨Z2658,(R Z6303 u92 92),Z2658,Z2658⟩,⟨Z3372,(R Z7095 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4816 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5630,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2881 u24 24),(R Z6656 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3595,(R Z7227 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7282,(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R Z4863 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1958 102),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7484,(R u15 Z309 15)⟩,⟨Z1181,Z5000,Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R (R Z5982 u68 68) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,(R (R Z6827 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4258 u86 86),Z7731,(R u15 Z518 15)⟩,⟨(R Z1338 u92 92),Z5168,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2477,Z6172,Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z6973 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨Z1511,Z5506,Z1511,Z1511⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,Z7124,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R Z7320 u92 92),(R u1 Z90 1)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨(R Z2024 u104 104),(R (R Z5762 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2995,(R Z6732 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z353,Z3886,Z7622,Z353⟩,⟨Z1265,Z5030,Z1265,Z1265⟩,⟨Z2318,(R Z6028 u68 68),Z2318,Z2318⟩,⟨Z3175,(R Z6880 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z569,Z4374,Z569,Z569⟩,⟨Z1382,(R (R Z5341 u86 86) u96 96),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6224,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7028 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4738,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1549 u96 96),(R (R Z5546 u36 36) u100 100),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2779 u38 38),(R Z6488 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3527,Z7170,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3761,(R Z7390 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R (R (R Z4942 u36 36) u86 86) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2102,(R (R Z5784 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R (R Z6759 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4009 u36 36) u100 100),(R Z7658 u92 92),(R u1 Z426 1)⟩,⟨Z1292,(R Z5083 u86 86),Z1292,Z1292⟩,⟨(R u102 Z2376 102),Z6070,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3211,(R Z6905 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨(R Z1415 u20 20),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2621 113),Z6272,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z7052,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),(R Z4785 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),Z6596,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3577,Z7200,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z255,Z3813,(R Z7433 u92 92),Z255⟩,⟨(R Z1102 u24 24),Z4974,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5868,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3086,(R Z6791 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u42 42),Z4106,(R Z7685 u92 92),(R Z482 u42 42)⟩,⟨Z1308,(R (R Z5128 u36 36) u100 100),Z1308,Z1308⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6120,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3228,Z6931,Z3228,Z3228⟩⟩,⟨⟨Z671,(R Z4542 u96 96),Z671,Z671⟩,⟨Z1494,(R Z5417 u86 86),Z1494,Z1494⟩,⟨(R (R Z2671 u20 20) u36 36),Z6316,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3380,Z7104,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z791 79),Z4822,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5653 u36 36) u96 96) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2898 88),Z6668,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3615,(R Z7234 u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7287,(R u65 Z28 65)⟩,⟨Z934,(R (R Z4867 u36 36) u100 100),Z934,Z934⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨Z2965,(R Z6714 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R Z7569 u92 92),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5007 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2249,(R Z5994 u68 68),Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R (R Z6834 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4271 u86 86) u96 96),(R Z7787 u108 108),(R u79 Z543 79)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R Z2504 u104 104),(R Z6188 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6979 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,Z4682,Z716,Z716⟩,⟨Z1515,Z5519,Z1515,Z1515⟩,⟨(R u113 Z2745 113),(R Z6452 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R Z7140 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3733,(R Z7337 u92 92),Z113⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2029,(R (R Z5766 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u106 Z3003 106),(R Z6737 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u40 Z371 40),Z3955,Z7631,(R u40 Z371 40)⟩,⟨Z1274,Z5047,Z1274,Z1274⟩,⟨Z2344,Z6036,Z2344,Z2344⟩,⟨Z3191,Z6884,Z3191,Z3191⟩⟩,⟨⟨Z581,Z4402,Z581,Z581⟩,⟨(R Z1392 u92 92),(R (R Z5352 u86 86) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2542 49),Z6232,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z7032,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4746,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5550 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2793 102),(R Z6514 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3536,Z7175,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,Z7397,(R u1 Z213 1)⟩,⟨Z1082,(R Z4949 u86 86),Z1082,Z1082⟩,⟨(R u106 Z2112 106),(R (R Z5788 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R Z6764 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4026,(R Z7665 u92 92),(R u65 Z441 65)⟩,⟨Z1296,(R (R Z5092 u36 36) u100 100),Z1296,Z1296⟩,⟨(R u106 Z2380 106),(R Z6084 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3216,(R Z6912 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z632 15),Z4490,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1452,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z6282,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,Z7066,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4791 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R Z5607 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6612 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3582,Z7218,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3823,Z7440,(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),Z4978,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5890,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3094,(R Z6812 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z486,(R Z4126 u86 86),Z7703,Z486⟩,⟨Z1320,(R Z5143 u96 96),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6937,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R (R Z4559 u36 36) u100 100),Z691,Z691⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨(R u84 Z2680 84),Z6334,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3397,(R Z7109 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4828 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z5667 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z6678 u108 108),Z2912,Z2912⟩,⟨Z3619,Z7239,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7245,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4851 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z5685,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2932 49),(R Z6688 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z3832,Z7460,Z275⟩,⟨(R u88 Z1158 88),Z4986,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,(R Z5962 u68 68),Z2212,Z2212⟩,⟨Z3108,(R (R Z6818 u68 68) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4150 u36 36) u100 100),(R Z7724 u108 108),(R u106 Z495 106)⟩,⟨Z1331,(R (R Z5151 u36 36) u100 100),Z1331,Z1331⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6156,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6945,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R (R Z4575 u36 36) u100 100),Z697,Z697⟩,⟨Z1504,(R (R Z5468 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2706 49),(R Z6404 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z7115 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,Z7292,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z4882,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1978 40),(R Z5746 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2987,(R Z6720 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z7577 u92 92),(R u79 Z335 79)⟩,⟨Z1248,(R (R Z5013 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2295,(R (R Z6012 u68 68) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u86 86),(R Z7844 u108 108),(R u79 Z555 79)⟩,⟨Z1356,(R Z5327 u86 86),Z1356,Z1356⟩,⟨(R u49 Z2514 49),Z6210,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z6989,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,Z4714,Z721,Z721⟩,⟨Z1520,(R (R (R Z5532 u36 36) u96 96) u100 100),Z1520,Z1520⟩,⟨Z2768,(R (R Z6474 u92 92) u108 108),Z2768,Z2768⟩,⟨Z3493,Z7151,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z7342 u92 92),(R u65 Z130 65)⟩,⟨Z1046,Z4918,Z1046,Z1046⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5777 u36 36) u100 100),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3018,(R Z6746 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z406,Z3975,(R (R Z7638 u92 92) u108 108),Z406⟩,⟨Z1285,Z5054,Z1285,Z1285⟩,⟨Z2352,Z6044,Z2352,Z2352⟩,⟨Z3199,Z6890,Z3199,Z3199⟩⟩,⟨⟨Z590,Z4422,Z590,Z590⟩,⟨Z1400,(R (R Z5365 u86 86) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2550 49),(R Z6246 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u96 96),Z7038,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z748 79),Z4754,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5583,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z7190 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,Z7422,(R u65 Z232 65)⟩,⟨Z1093,(R (R Z4956 u36 36) u100 100),Z1093,Z1093⟩,⟨(R Z2135 u97 97),Z5837,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3063 127),(R (R Z6774 u68 68) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4046,(R (R Z7678 u92 92) u108 108),Z459⟩,⟨Z1301,Z5114,Z1301,Z1301⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6096,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3221,Z6917,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z5406 u86 86),Z1471,Z1471⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3355,Z7078,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z766 15),Z4811,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R (R Z5614 u36 36) u100 100),Z1810,Z1810⟩,⟨(R u40 Z2865 40),Z6624,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3591,Z7224,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7271,(R u1 Z9 1)⟩,⟨(R Z885 u20 20),(R Z4858 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z5707,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u113 Z2947 113),Z6702,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z3848,(R Z7481 u108 108),(R (R Z294 u66 66) u86 86)⟩,⟨Z1167,Z4990,Z1167,Z1167⟩,⟨Z2235,(R Z5968 u68 68),Z2235,Z2235⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z6824 u68 68) u92 92) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4178,Z7728,(R u106 Z504 106)⟩,⟨(R Z1335 u92 92),(R (R Z5155 u36 36) u100 100),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u40 Z2465 40),Z6166,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3252 127),Z6969,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R (R Z4582 u36 36) u100 100),Z705,Z705⟩,⟨Z1508,(R (R Z5472 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2731 113),(R Z6432 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7302 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z951 84),Z4896,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1990,(R Z5750 u96 96),Z1990,Z1990⟩,⟨(R Z2991 u42 42),(R Z6729 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z7587,(R u79 Z344 79)⟩,⟨Z1260,(R (R Z5018 u36 36) u100 100),Z1260,Z1260⟩,⟨Z2304,(R Z6020 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R Z6875 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,(R (R Z4329 u36 36) u100 100),Z7849,Z565⟩,⟨Z1366,(R Z5336 u86 86),Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6218,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z7022 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4735 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1545,(R Z5541 u96 96),Z1545,Z1545⟩,⟨(R Z2776 u38 38),(R Z6482 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3500,(R Z7166 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3758,Z7352,(R (R Z164 u20 20) u36 36)⟩,⟨Z1065,(R Z4939 u86 86),Z1065,Z1065⟩,⟨Z2083,(R (R Z5781 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z6752 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R Z7642 u92 92),(R u1 Z415 1)⟩,⟨Z1289,(R Z5076 u86 86),Z1289,Z1289⟩,⟨(R (R Z2370 u38 38) u42 42),Z6060,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3203,Z6900,Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4450,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1407,(R (R Z5372 u86 86) u96 96),Z1407,Z1407⟩,⟨(R u49 Z2597 49),Z6262,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z7048 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),Z4764,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1629,Z1629⟩,⟨(R u63 Z2824 63),Z6590,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3566,(R Z7197 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z244,Z3800,(R Z7430 u92 92),Z244⟩,⟨(R Z1097 u24 24),(R (R Z4969 u36 36) u100 100),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5863,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3079,(R (R Z6781 u68 68) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z471,(R Z4078 u96 96),(R Z7682 u92 92),Z471⟩,⟨Z1305,Z5123,Z1305,Z1305⟩,⟨(R u102 Z2389 102),Z6106,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3225,(R Z6927 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z659 79),(R Z4522 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,(R Z5413 u86 86),Z1481,Z1481⟩,⟨(R Z2668 u36 36),(R Z6304 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z786 79),Z4818,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5648,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2886,Z6660,Z2886,Z2886⟩,⟨Z3596,(R Z7229 u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7283 u108 108),(R u65 Z24 65)⟩,⟨Z889,(R (R Z4864 u36 36) u100 100),Z889,Z889⟩,⟨(R u102 Z1959 102),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,Z7486,(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5001,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2240 u108 108),(R (R Z5984 u68 68) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3125 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4262 u86 86),Z7732,(R u15 Z519 15)⟩,⟨Z1339,Z5169,Z1339,Z1339⟩,⟨(R (R Z2501 u104 104) u108 108),Z6174,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),(R Z6974 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,Z4638,Z711,Z711⟩,⟨Z1512,(R Z5510 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2739 113),Z6447,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3462,Z7125,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7330,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4905 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2025 u104 104),(R (R Z5763 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),(R Z6733 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u40 Z357 40),Z3895,(R Z7626 u108 108),(R u40 Z357 40)⟩,⟨Z1267,Z5034,Z1267,Z1267⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3177,(R Z6881 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z574,(R Z4378 u96 96),Z574,Z574⟩,⟨(R Z1388 u92 92),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2536 113),Z6226,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z7029 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4739,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5547 u36 36) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2781,(R Z6490 u92 92),Z2781,Z2781⟩,⟨Z3528,Z7171,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3762,(R Z7391 u108 108),Z194⟩,⟨(R Z1074 u86 86),(R Z4944 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),(R (R Z5785 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6760 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u36 36) u100 100),(R (R Z7662 u92 92) u108 108),(R u65 Z434 65)⟩,⟨Z1293,(R Z5084 u86 86),Z1293,Z1293⟩,⟨Z2377,Z6072,Z2377,Z2377⟩,⟨Z3212,Z6906,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z621 15),(R Z4470 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1418 u20 20),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2622 113),(R Z6276 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R Z7056 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R Z4786 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),Z6600,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3578,Z7201,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z261,Z3814,Z7436,Z261⟩,⟨Z1129,Z4975,Z1129,Z1129⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5869,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3087,(R Z6792 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R Z483 u42 42),Z4110,(R Z7686 u92 92),(R Z483 u42 42)⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨(R u106 Z2393 106),(R Z6122 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3229,Z6933,Z3229,Z3229⟩⟩,⟨⟨Z688,(R Z4546 u96 96),Z688,Z688⟩,⟨Z1495,(R (R Z5421 u36 36) u100 100),Z1495,Z1495⟩,⟨(R (R Z2672 u20 20) u36 36),Z6318,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3392,Z7105,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),Z4823,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R Z5658 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2900 88),Z6672,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3616,(R Z7235 u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,Z7288,(R u65 Z29 65)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5728 u96 96),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2966,(R Z6715 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z7573 u92 92) u108 108),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5008 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2252,(R Z5996 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3139 63),(R Z6835 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7808 u108 108),(R u79 Z544 79)⟩,⟨Z1344,Z5190,Z1344,Z1344⟩,⟨(R (R Z2505 u104 104) u108 108),Z6198,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z6980 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,Z4694,Z717,Z717⟩,⟨Z1516,Z5520,Z1516,Z1516⟩,⟨Z2750,(R Z6460 u92 92),Z2750,Z2750⟩,⟨Z3467,Z7144,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7338 u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R Z4911 u36 36) u100 100),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨(R u40 Z2038 40),(R (R Z5767 u36 36) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3004,(R Z6739 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R Z374 u24 24),Z3959,Z7632,(R Z374 u24 24)⟩,⟨Z1277,Z5049,Z1277,Z1277⟩,⟨Z2345,Z6038,Z2345,Z2345⟩,⟨Z3194,Z6885,Z3194,Z3194⟩⟩,⟨⟨Z582,Z4406,Z582,Z582⟩,⟨Z1393,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6234,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z7033,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4747,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5562,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2801 u86 86) u114 114),Z6520,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3538,(R Z7176 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,(R Z7411 u92 92),(R u65 Z221 65)⟩,⟨Z1083,(R Z4950 u86 86),Z1083,Z1083⟩,⟨(R u106 Z2113 106),Z5824,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R Z6766 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4030,(R (R Z7673 u92 92) u108 108),(R u65 Z446 65)⟩,⟨Z1297,Z5101,Z1297,Z1297⟩,⟨(R u106 Z2381 106),Z6088,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3217,Z6913,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z634 15),Z4494,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R Z5393 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2633 113),Z6284,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3349,Z7067,Z3349,Z3349⟩⟩,⟨⟨(R u15 Z762 15),(R Z4795 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5609 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3585,Z7219,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3826,Z7441,(R Z270 u38 38)⟩,⟨(R Z1151 u24 24),Z4979,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R Z5954 u68 68),Z2189,Z2189⟩,⟨Z3095,(R Z6814 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z488,Z4134,Z7709,Z488⟩,⟨Z1321,(R Z5144 u96 96),Z1321,Z1321⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6941 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R (R Z4566 u36 36) u100 100),Z692,Z692⟩,⟨Z1500,(R (R Z5444 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u84 Z2682 84),Z6336,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,(R Z7110 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R Z6680 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7246,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4855 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5701,Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3842,Z7467,(R u102 Z277 102)⟩,⟨(R u88 Z1159 88),Z4987,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z5964 u68 68),Z2214,Z2214⟩,⟨(R Z3118 u108 108),(R (R Z6820 u68 68) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z497,Z4158,(R Z7725 u108 108),Z497⟩,⟨Z1332,(R (R Z5152 u36 36) u100 100),Z1332,Z1332⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6160,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6959 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R Z4577 u36 36) u100 100),Z702,Z702⟩,⟨Z1505,(R (R Z5469 u36 36) u100 100),Z1505,Z1505⟩,⟨(R u49 Z2707 49),Z6416,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,(R Z7116 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,Z7294,(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z4890,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1980 40),(R Z5747 u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2988 u42 42),(R (R Z6726 u68 68) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,Z7584,(R u79 Z340 79)⟩,⟨Z1251,(R (R Z5015 u36 36) u100 100),Z1251,Z1251⟩,⟨Z2300,(R Z6014 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6862 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4302 u86 86),(R Z7845 u108 108),(R u79 Z556 79)⟩,⟨Z1361,(R Z5328 u86 86),Z1361,Z1361⟩,⟨(R u49 Z2515 49),Z6212,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z6990,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,Z4718,Z722,Z722⟩,⟨Z1532,(R Z5538 u96 96),Z1532,Z1532⟩,⟨Z2771,(R (R Z6476 u92 92) u108 108),Z2771,Z2771⟩,⟨Z3495,(R Z7163 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3747,Z7349,(R Z139 u68 68)⟩,⟨Z1048,Z4919,Z1048,Z1048⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5778 u36 36) u100 100),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3019 63),(R Z6747 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3978,(R Z7639 u92 92),(R u1 Z408 1)⟩,⟨Z1286,Z5056,Z1286,Z1286⟩,⟨Z2358,Z6052,Z2358,Z2358⟩,⟨Z3200,(R Z6896 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4426 u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1401,(R (R Z5369 u86 86) u96 96),Z1401,Z1401⟩,⟨Z2594,(R Z6248 u92 92),Z2594,Z2594⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R Z4757 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5587 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,Z7191,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3795,(R Z7423 u92 92),(R u65 Z237 65)⟩,⟨Z1094,Z4964,Z1094,Z1094⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5855,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3068,(R Z6776 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z460,Z4050,(R (R Z7679 u92 92) u108 108),Z460⟩,⟨Z1302,Z5115,Z1302,Z1302⟩,⟨(R u106 Z2386 106),Z6100,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3222,Z6919,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4513 u36 36) u96 96) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R Z5408 u86 86),Z1478,Z1478⟩,⟨Z2647,Z6299,Z2647,Z2647⟩,⟨Z3357,Z7080,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),Z4813,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5615 u36 36) u100 100),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u40 Z2871 40),Z6628,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3593,Z7225,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R Z7278 u108 108),(R u1 Z11 1)⟩,⟨(R Z886 u20 20),(R (R Z4860 u36 36) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u113 Z2952 113),Z6704,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3849,(R Z7482 u108 108),Z300⟩,⟨Z1168,(R Z4991 u96 96),Z1168,Z1168⟩,⟨(R Z2236 u108 108),(R Z5970 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6825 u68 68) u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z506 u66 66),Z4182,Z7729,(R Z506 u66 66)⟩,⟨(R Z1336 u92 92),(R (R Z5156 u36 36) u100 100),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2466,Z6168,Z2466,Z2466⟩,⟨(R u127 Z3253 127),Z6970,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R (R Z4586 u36 36) u100 100),Z708,Z708⟩,⟨Z1509,Z5486,Z1509,Z1509⟩,⟨(R u113 Z2732 113),Z6436,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7305,Z88⟩,⟨(R u84 Z952 84),Z4899,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2003,(R Z5751 u96 96),Z2003,Z2003⟩,⟨Z2992,(R Z6730 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7604,(R u79 Z346 79)⟩,⟨Z1262,(R (R Z5019 u36 36) u100 100),Z1262,Z1262⟩,⟨Z2316,(R Z6022 u68 68),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,(R (R Z4330 u36 36) u100 100),Z7851,Z567⟩,⟨Z1367,(R Z5339 u86 86),Z1367,Z1367⟩,⟨(R u113 Z2531 113),Z6220,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7024,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4736,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5543 u36 36) u100 100),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2777 u38 38),(R Z6484 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3505,Z7168,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3759,(R Z7365 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z4940 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,(R (R Z5782 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u63 Z3031 63),(R Z6753 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4002,(R (R Z7655 u92 92) u108 108),(R u1 Z420 1)⟩,⟨Z1290,(R (R Z5077 u86 86) u96 96),Z1290,Z1290⟩,⟨(R (R Z2374 u38 38) u42 42),Z6066,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3208,Z6902,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4454,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1410,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1410,Z1410⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,Z7049,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z753 79),Z4765,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z5600 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2826 63),Z6592,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,Z7198,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3810,(R Z7431 u92 92),Z247⟩,⟨(R Z1098 u24 24),Z4971,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5864,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3080,(R Z6782 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z480,(R (R Z4082 u36 36) u100 100),(R Z7683 u92 92),Z480⟩,⟨Z1306,Z5125,Z1306,Z1306⟩,⟨Z2390,Z6108,Z2390,Z2390⟩,⟨Z3226,Z6929,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),(R Z4534 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R Z5414 u86 86),Z1482,Z1482⟩,⟨(R Z2669 u20 20),Z6307,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),Z4820,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1817 u97 97),Z5650,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u88 Z2889 88),Z6664,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3613,(R Z7230 u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7285 u108 108),(R u65 Z25 65)⟩,⟨(R (R (R Z915 u66 66) u86 86) u114 114),(R (R Z4865 u36 36) u100 100),(R (R (R Z915 u66 66) u86 86) u114 114),(R (R (R Z915 u66 66) u86 86) u114 114)⟩,⟨(R u102 Z1960 102),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),Z6712,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7488,(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5002 u36 36) u96 96) u100 100),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,(R Z5986 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z6831 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u86 86),(R Z7771 u108 108),(R u15 Z531 15)⟩,⟨(R Z1340 u92 92),Z5186,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6176,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z6977 u92 92) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z4642,Z714,Z714⟩,⟨Z1513,(R (R Z5511 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,Z7126,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,Z7331,(R u1 Z92 1)⟩,⟨(R u84 Z1000 84),Z4907,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2027 u104 104),(R (R Z5764 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z6735 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u40 Z360 40),Z3903,Z7629,(R u40 Z360 40)⟩,⟨Z1268,Z5035,Z1268,Z1268⟩,⟨Z2342,Z6032,Z2342,Z2342⟩,⟨Z3182,(R Z6882 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z579,(R (R Z4382 u36 36) u100 100),Z579,Z579⟩,⟨(R Z1389 u92 92),(R Z5350 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2538 113),Z6228,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z7030 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1551 u86 86),(R (R Z5548 u36 36) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u102 Z2782 102),(R Z6492 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3531,Z7172,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,Z7393,(R u1 Z200 1)⟩,⟨Z1075,(R Z4946 u86 86),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R (R Z5786 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6762 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4011 u36 36) u100 100),(R Z7663 u92 92),(R u65 Z437 65)⟩,⟨Z1294,(R Z5086 u86 86),Z1294,Z1294⟩,⟨Z2378,Z6080,Z2378,Z2378⟩,⟨Z3213,Z6908,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4474 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1420 u20 20),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2623 113),Z6278,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,Z7057,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4788 u86 86) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5605 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3579,(R Z7215 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z264,Z3816,Z7438,Z264⟩,⟨Z1141,Z4976,Z1141,Z1141⟩,⟨(R u106 Z2181 106),Z5871,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,(R (R Z6806 u68 68) u92 92),Z3091,Z3091⟩⟩,⟨⟨(R Z484 u42 42),Z4114,(R Z7687 u92 92),(R Z484 u42 42)⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨(R u102 Z2394 102),(R Z6124 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),(R Z6934 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R Z4550 u96 96),Z689,Z689⟩,⟨Z1496,Z5430,Z1496,Z1496⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6330 u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3393,Z7106,Z3393,Z3393⟩⟩,⟨⟨(R Z810 u96 96),Z4825,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1896 u38 38),(R Z5661 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2903 88),(R Z6674 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3617,(R Z7236 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,Z7289,(R u65 Z31 65)⟩,⟨Z937,Z4878,Z937,Z937⟩,⟨(R u102 Z1970 102),(R Z5729 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2976,(R Z6716 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7574 u92 92),(R u79 Z328 79)⟩,⟨Z1235,(R Z5009 u96 96),Z1235,Z1235⟩,⟨Z2261,(R Z5998 u68 68),Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R Z6836 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4282 u86 86),(R Z7833 u108 108),(R u79 Z545 79)⟩,⟨Z1345,Z5192,Z1345,Z1345⟩,⟨(R u49 Z2509 49),Z6200,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z6981 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,Z4698,Z718,Z718⟩,⟨Z1517,(R Z5521 u96 96),Z1517,Z1517⟩,⟨Z2753,(R Z6462 u92 92),Z2753,Z2753⟩,⟨Z3488,(R Z7147 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7339 u92 92),(R u65 Z127 65)⟩,⟨Z1023,Z4913,Z1023,Z1023⟩,⟨(R u40 Z2039 40),(R (R Z5774 u36 36) u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3007 106),(R (R Z6743 u68 68) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 Z382 88),Z3971,(R Z7634 u92 92),(R u88 Z382 88)⟩,⟨Z1280,Z5050,Z1280,Z1280⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3195,Z6886,Z3195,Z3195⟩⟩,⟨⟨Z583,Z4410,Z583,Z583⟩,⟨Z1395,(R Z5361 u86 86),Z1395,Z1395⟩,⟨(R u49 Z2545 49),Z6235,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z7034,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4748,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5563,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,Z6528,Z2806,Z2806⟩,⟨Z3539,Z7177,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,Z7412,(R u65 Z225 65)⟩,⟨Z1084,(R Z4951 u86 86),Z1084,Z1084⟩,⟨(R u106 Z2115 106),Z5825,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4034,(R Z7674 u92 92),(R u65 Z449 65)⟩,⟨Z1298,Z5103,Z1298,Z1298⟩,⟨(R u102 Z2382 102),Z6090,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3218,Z6914,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1468,(R Z5394 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2634 113),Z6286,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R Z7070 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z763 15),(R Z4796 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R (R Z5611 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),Z6618,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3586,Z7221,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3828,Z7442,(R Z271 u38 38)⟩,⟨(R Z1153 u24 24),(R Z4980 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R Z5956 u68 68),Z2191,Z2191⟩,⟨Z3096,(R Z6815 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z489 106),Z4138,Z7720,(R u106 Z489 106)⟩,⟨Z1322,(R Z5146 u96 96),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6148,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z6942,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R (R Z4570 u36 36) u100 100),Z694,Z694⟩,⟨Z1501,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1501,Z1501⟩,⟨(R u84 Z2691 84),Z6338,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3413,(R Z7112 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4839 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z6682 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35885 ok35885)
