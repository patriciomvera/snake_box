import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 127550328635404) (lf 57349)) (node (lf 1482885) (lf 138546786926616) (lf 1482885) (lf 1482885)) (node (lf 15101190289) (lf 105565330604086) (lf 15101190289) (lf 15101190289)) (node (lf 16712114419) (lf 122607894986794) (lf 16712114419) (lf 16712114419))) (node (node (lf 900799099506311300) (lf 3424633) (lf 1098969576328478758) (lf 900799099506311300)) (node (lf 100617462112403) (lf 1135024762163740696) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 13826064462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 14965833788) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 8560118010396182773810) (lf 14161240211)) (node (lf 35737953542169) (lf 9150566931048665137180) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892547) (lf 127558314950719) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 115455096979538) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 8043591143241168617488) (lf 1099005860212703292) (lf 8043618171440365453450)) (node (lf 614467) (lf 7084387489496965791790) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 127558314950668) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408159) (lf 828737104132898824) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3293529) (lf 1044956066809085964) (lf 1204363)) (node (lf 126455515504774) (lf 981883680853491736) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698602707) (lf 9150666024534118629430) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 14966161450) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 91265371242534) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 1008892084880736284) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 1080987069293920352) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 134148203995196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147925139) (lf 1080977167783411779) (lf 1044932977064869938) (lf 12147925139)) (node (lf 136352328261814) (lf 12080021544) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986815079) (lf 105012487749640) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 134153237332056) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1008916277358231568) (lf 1098999263142838360) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 8265069182209072152622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 105013293056020) (lf 16040943823) (lf 16040943823)) (node (lf 3326251) (lf 74774039166984) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 6789203541226405904404) (lf 1543577607)) (node (lf 1433647) (lf 12482723864) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 138550948364346) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 1004418177570586674) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745222795) (lf 113262784528408) (lf 909828284765110314) (lf 11745222795)) (node (lf 1098979476296319124) (lf 100066027552796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 131956025983066) (lf 1826911) (lf 1826911)) (node (lf 140754468896988) (lf 127550328922180) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12282159239) (lf 819734300642705424) (lf 101160975892536) (lf 12282159239)) (node (lf 35738222026781) (lf 1080969471201902632) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 105012488142856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 828737101985054728) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 9150566924451595370512) (lf 1826977) (lf 1826977)) (node (lf 15638012041) (lf 8264979113515059462196) (lf 15638012041) (lf 15638012041)) (node (lf 1974505) (lf 1044916484390510612) (lf 1974505) (lf 1974505)) (node (lf 3408183) (lf 1044926379994693644) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 81371108704276) (lf 13356032135)) (node (lf 1974465) (lf 119860189937688) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 119859653066816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 891817741928415288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 327715) (lf 945866977925742634) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9298023790048298139676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 9150593984532266614870) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 1044943978019749958) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107194376) (lf 9150287701274697891856) (lf 120952453627964) (lf 84628054252200188107194376)) (node (lf 1564855) (lf 1117010363385823272) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 14965768204) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227925) (lf 747672310840082440) (lf 3227925) (lf 3227925))) (node (node (lf 2214797329) (lf 981870486713761816) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 136351522422836) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 91265841004582) (lf 16577880275) (lf 16577880275)) (node (lf 3522881) (lf 990889780730806284) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3490127) (lf 127550328700940) (lf 548869)) (node (lf 30239724216359) (lf 11677319192) (lf 30239724216359) (lf 30239724216359)) (node (lf 123159128375440) (lf 13423263798) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980582645) (lf 6375899178) (lf 16980582645) (lf 16980582645))) (node (node (lf 1006739467) (lf 3539321) (lf 828753594928267302) (lf 1006739467)) (node (lf 133603213631667) (lf 1080987063388209176) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 16107765872) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 122609640030268) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 13087801408) (lf 891810587452342322) (lf 15944596496403)) (node (lf 66524279119897) (lf 9150666010240467468316) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 122604673400840) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 1044950569250971730) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143888187405) (lf 8043600150440423374864) (lf 115455969345604) (lf 18143888187405)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 134153237331980) (lf 1957999) (lf 1957999)) (node (lf 3522847) (lf 891787497708158984) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1099005860212703244) (lf 1089541)) (node (lf 57728185999399) (lf 1135006070465789976) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092909203) (lf 8043645209526441345082) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 134155384815658) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094371930116) (lf 927848735286345744) (lf 1044926380263669798) (lf 1206980094371930116)) (node (lf 64325524299797) (lf 7084333436405832597532) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567305453124927516) (lf 1135043458961997944) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68726792364093) (lf 122608834625604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147925125) (lf 1008926169741606947) (lf 9003056040948131495986) (lf 12147925125)) (node (lf 67624059232307) (lf 864791188308672552) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986798663) (lf 74773166587912) (lf 7986798663) (lf 7986798663)) (node (lf 3252619) (lf 120953527591004) (lf 3252619) (lf 3252619))) (node (node (lf 120957017759892) (lf 123154966773776) (lf 9003056064037875679324) (lf 120957017759892)) (node (lf 113812943986823) (lf 9150593962542034059310) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 81370236354580) (lf 16040714415) (lf 16040714415)) (node (lf 3457327) (lf 1098953083654602760) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 8560090972305744085012) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 1116994970222805016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426781003847) (lf 9150593969139103825978) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 1044940128856637490) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 131948912074776) (lf 101162317971498) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 7084387479601361141788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 136354475212896) (lf 778319) (lf 778319)) (node (lf 1056831) (lf 14966161476) (lf 1056831) (lf 1056831))) (node (node (lf 48929945346069) (lf 963849490866044944) (lf 990893079266000952) (lf 48929945346069)) (node (lf 68723570860061) (lf 123158724870184) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 105013292728332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260685) (lf 990866690986311688) (lf 3260685) (lf 3260685))) (node (node (lf 1826971) (lf 9298167898639304491024) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 105565196386356) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255348851) (lf 81371108990996) (lf 8255348851) (lf 8255348851)) (node (lf 3522871) (lf 4026875916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541129293831) (lf 3408241) (lf 891794097328144404) (lf 22541129293831)) (node (lf 32439284441139) (lf 138551887888408) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 138551351017536) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956185273) (lf 1004418177973239864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 131954482479144) (lf 111057922768938) (lf 5570207763)) (node (lf 1515577) (lf 1008916278163537948) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 9298276023513268551766) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 1099000917913403462) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 9664004112) (lf 1098987168514752572) (lf 6107144219)) (node (lf 70922862567481) (lf 1135030259721961512) (lf 70922862567481) (lf 70922862567481)) (node (lf 1117024664621449416) (lf 108858027065356) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375385) (lf 74770817564680) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 1134992876326060056) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 8265105214304626065460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1004418176765280294) (lf 16309182643) (lf 16309182643)) (node (lf 3227973) (lf 101159096745996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 111057922768908) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1116988373152940056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429357200) (lf 123157516910646) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980549861) (lf 122609103093802) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885804043) (lf 3391869) (lf 9002839861568947552294) (lf 2885804043)) (node (lf 1089973376486105234) (lf 1135039055815114776) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 120410684874907) (lf 981897981886939214) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 122610311200828) (lf 16846250203) (lf 16846250203))) (node (node (lf 83417800140907063963435012) (lf 14631329882) (lf 1044932977064640562) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 837765192095219752) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 1099000918718709842) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 8043618164838932889616) (lf 134148203937860) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 1008916279371497518) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 1004393986301149204) (lf 7584210991) (lf 7584210991)) (node (lf 3326247) (lf 1044909887320457224) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 747678907909849108) (lf 1409392645)) (node (lf 1333122668064743462) (lf 12214255640) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16443400341) (lf 9298023806540972556346) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 97862910705714) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 107214061027352) (lf 97860561813546) (lf 5301739535)) (node (lf 12416622771) (lf 6862999529118679597084) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977949) (lf 136353267253326) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 115461539381316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910023) (lf 1080987068958376032) (lf 909828284765143096) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 1116992771199516712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 1004413776705437704) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 127550597431391) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 8043708236831480463376) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 8043600170231632674868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186217) (lf 909808494965243924) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227955) (lf 81367887151116) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8117396136133673811988) (lf 9597689991)) (node (lf 16040452263) (lf 963875879145439256) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 9298276008120105762874) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 1098983324385181746) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143082815497) (lf 85766403588124) (lf 5906071594) (lf 18143082815497)) (node (lf 101717107957911) (lf 8855274910680699322396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 138555109113976) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 909835982755938374) (lf 909407) (lf 909407))) (node (node (lf 48929945329673) (lf 1134986279256260624) (lf 8560280143281303289912) (lf 48929945329673)) (node (lf 68723570810909) (lf 14630469672) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282160193960349040680) (lf 122606686879756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408145) (lf 6567707497755597504520) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 85764591550488) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 963880283500363828) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 122606686912550) (lf 7986896947) (lf 7986896947)) (node (lf 3506491) (lf 7248101388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79790579942186610048679940) (lf 3506545) (lf 81371108933652) (lf 79790579942186610048679940)) (node (lf 32439284424723) (lf 15033171992) (lf 32439284424723) (lf 32439284424723)) (node (lf 12691900407449987498008) (lf 8855401031261475225664) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1121531563521933496) (lf 1004423675531460664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 82814444134824463330082835) (lf 1080971124630487086) (lf 7248478250) (lf 82814444134824463330082835)) (node (lf 66524279136309) (lf 113260167282716) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 9298276029010826690656) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 990902975072010314) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 6641611572038928285712) (lf 120952453791804) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 6862999539014284247086) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 122609640030220) (lf 7315742763) (lf 7315742763)) (node (lf 3490073) (lf 6789203534629336137736) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 13422100504) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 9298239976024551850036) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867109) (lf 1044940128051331110) (lf 68727597867109) (lf 68727597867109)) (node (lf 3162439) (lf 990893079265738764) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 120952453791756) (lf 1597573)) (node (lf 127005338427527) (lf 864790088797028376) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668972421186) (lf 8265105215404137693238) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 122610311200810) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 3383707) (lf 990883183661121574) (lf 13624369291)) (node (lf 31339638579221) (lf 837755296490520604) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 1135024767264325718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 7248273468) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931262867980292) (lf 16913031292) (lf 1044932977064706098) (lf 10182836931262867980292)) (node (lf 136902151184565) (lf 819754091852234792) (lf 136902151184565) (lf 136902151184565)) (node (lf 1908965) (lf 828737102455177224) (lf 1908965) (lf 1908965)) (node (lf 17248952513) (lf 127558314950744) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 8043645186436697161744) (lf 134148204101700) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 123156980039726) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 1004400583371014164) (lf 7449731119) (lf 7449731119)) (node (lf 3162411) (lf 74774039003144) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3440993) (lf 81368424202260) (lf 1122437)) (node (lf 58827831894059) (lf 1116992771199516696) (lf 58827831894059) (lf 58827831894059)) (node (lf 134155184259220) (lf 117660227125306) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781943) (lf 122607492431922) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 13422059544) (lf 97863783039018) (lf 5301985295)) (node (lf 134702322573461) (lf 8264952078723155656732) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101304989) (lf 131955757547606) (lf 15101304989) (lf 15101304989)) (node (lf 140754468946164) (lf 14965997636) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 1135043453861691459) (lf 1044936275599523896) (lf 5838659603)) (node (lf 137451705688242) (lf 1135009369000722472) (lf 137451705688242) (lf 137451705688242)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 134155384815724) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 8855401004873196158992) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 9297978767246163886132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723048) (lf 122605479329812) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375413) (lf 1098959680723648524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 891794094777925652) (lf 11208351879)) (node (lf 1433745) (lf 1135012667535654936) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951430) (lf 1117002671636545600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 122607895019576) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971768328) (lf 1008913529384468508) (lf 5906137130) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 105563585773596) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517664) (lf 9150593980134220103758) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 108858027212870) (lf 2105591) (lf 2105591))) (node (node (lf 84628054144109948558278664) (lf 7084252365015470014480) (lf 9003056044246666379320) (lf 84628054144109948558278664)) (node (lf 516151) (lf 16912449576) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 122607492284428) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 8117233999950018412552) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 864776894657298456) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 117659824472116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 1004403883113906214) (lf 16577896691) (lf 16577896691)) (node (lf 3408193) (lf 97861098684428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421958) (lf 3277173) (lf 1098959680724369428) (lf 9740061028098951421958)) (node (lf 92487031319406406334308386) (lf 1008919572671741976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 67626206978123) (lf 9298167925027583557696) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 1098983324787834936) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 13087719478) (lf 134148204101674) (lf 14161191059)) (node (lf 31339772715033) (lf 131951865233436) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 12818571332) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1044957722653294666) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 6862999522521609830416) (lf 1044956066809086012) (lf 12550627475)) (node (lf 17248559265) (lf 9297969756748374245422) (lf 17248559265) (lf 17248559265)) (node (lf 137454927306954) (lf 120952655151116) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473693) (lf 9002812823478508863496) (lf 3473693) (lf 3473693))) (node (node (lf 1008911880453062800) (lf 119852807553048) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15101190345) (lf 8264979114614571089974) (lf 15101190345) (lf 15101190345)) (node (lf 13724918087124272316468) (lf 1099000915765919782) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342663) (lf 4563894284) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 7248248844) (lf 90117)) (node (lf 1876149) (lf 810743593928343576) (lf 1876149) (lf 1876149)) (node (lf 16175079625) (lf 8855301946572114755638) (lf 16175079625) (lf 16175079625)) (node (lf 136905641320629) (lf 12818284586) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 109960827576454) (lf 3449251) (lf 6789203551122010554406) (lf 109960827576454)) (node (lf 133602945179827) (lf 1008926169741606936) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 14362935382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 122608834625596) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 828760195219259442) (lf 14161436819)) (node (lf 66524816023605) (lf 8855446047466539712540) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 134155384815679) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 122609640079442) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 134148204101692) (lf 1286173)) (node (lf 680003) (lf 102266258800686) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 12818677772) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440927) (lf 828737105475076104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3359067) (lf 120953527566348) (lf 1597579)) (node (lf 126456052375686) (lf 1008905279020367896) (lf 126456052375686) (lf 126456052375686)) (node (lf 16309215443) (lf 9298276005921082507318) (lf 16309215443) (lf 16309215443)) (node (lf 7986896983) (lf 134148203733034) (lf 7986896983) (lf 7986896983))) (node (node (lf 1206973497100812292) (lf 3539327) (lf 91266713419814) (lf 1206973497100812292)) (node (lf 33538930286613) (lf 1116978477548240924) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 1117015866312949856) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 134155384815676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516339626117) (lf 1117005970372755534) (lf 97863783350322) (lf 99516339626117)) (node (lf 136352328261812) (lf 1008905279020367912) (lf 136352328261812) (lf 136352328261812)) (node (lf 7047274567) (lf 74773166522376) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 134155384815704) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 1117002668415320080) (lf 127550597431384) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 9150512897748741242926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 81370236289044) (lf 16040943791) (lf 16040943791)) (node (lf 3359023) (lf 990866692060708872) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 801722101559345172) (lf 2617319431)) (node (lf 25841409253391) (lf 963872580610506776) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254355) (lf 9150548933142830039098) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440295513) (lf 105015306551346) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706443) (lf 119859854393368) (lf 101160975794218) (lf 13892706443)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 136354072559706) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 127558314950724) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 864770297587499024) (lf 1044936275599589432) (lf 14429642887)) (node (lf 68723839311931) (lf 1116998268757737512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 74774039224328) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 74770817318920) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 127556839325832) (lf 8855274923874838855732) (lf 127556839325832) (lf 127556839325832)) (node (lf 2105585) (lf 1044957719029415956) (lf 2105585) (lf 2105585)) (node (lf 3424567) (lf 1098969576328445964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 1098959680723976212) (lf 7305658333200028598407)) (node (lf 1974417) (lf 123158724870168) (lf 1974417) (lf 1974417)) (node (lf 66526963769431) (lf 123158187999296) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 1004411580903374904) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 548904) (lf 111056580591658) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 13423050780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 9298167937122211463254) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 1044943972181205062) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 127550328700988) (lf 1269787)) (node (lf 1564847) (lf 1008926169741606952) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461640) (lf 12818350092) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277077) (lf 747672312182259720) (lf 3277077) (lf 3277077))) (node (node (lf 4362346521) (lf 1008892084880637976) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 138550545711156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 122606687125542) (lf 16577880243) (lf 16577880243)) (node (lf 3547567) (lf 1044932977064558604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 7248314380) (lf 90119)) (node (lf 56628003282983) (lf 927837185984806936) (lf 56628003282983) (lf 56628003282983)) (node (lf 131955221397648) (lf 1008916279908368438) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028021) (lf 14965833770) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1812045835) (lf 3187075) (lf 828753595465138214) (lf 1812045835)) (node (lf 837769598330101906) (lf 1117015860944044056) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003542139083) (lf 16644636792) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 12818513980) (lf 16980598971) (lf 16980598971))) (node (node (lf 29138736029715) (lf 1638595) (lf 909824986230259762) (lf 29138736029715)) (node (lf 35737953443865) (lf 9298239962830412316700) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315726437) (lf 860268901815189512) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1044957723190165586) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477269) (lf 8855256889685120040976) (lf 1098993765584617540) (lf 33537319477269)) (node (lf 178127595151426) (lf 9298023799943902789678) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211051) (lf 134148203995148) (lf 7584211051) (lf 7584211051)) (node (lf 3162407) (lf 945830694041911304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3490139) (lf 134148204101644) (lf 872488965)) (node (lf 57727112241161) (lf 837769590141796376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 8265006138411358617658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 860288695843356722) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 981891930814890000) (lf 9003056034351061729318) (lf 1140973579)) (node (lf 11363716799950966136882) (lf 95667980976156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846489067548) (lf 117661569302606) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658419804) (lf 111063492804676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 1008926176385433690) (lf 1098976173398786098) (lf 810733704834072708)) (node (lf 32439015923739) (lf 109963377033256) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798631) (lf 122604673859592) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 122610311331932) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 131951059927056) (lf 1098999263142969436) (lf 270359)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 122605479165972) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506479) (lf 81366679191564) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 801722104780570644) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 1135009369000722456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 9298167921729048674362) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1044957721042681906) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7600842263877932630150) (lf 131954482479128) (lf 1098979471933243434) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 900822190524940316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 138553498501216) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 134153237332036) (lf 1007727) (lf 1007727))) (node (node (lf 48929945346057) (lf 981863889643962384) (lf 1044936275599753272) (lf 48929945346057)) (node (lf 35738221977629) (lf 136352864600104) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454227497) (lf 81370235961356) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293453) (lf 1044909887320064008) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 1237135) (lf 1237135)) (node (lf 58829174300683) (lf 9150449850652492824628) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852679251) (lf 122605479493652) (lf 7852679251) (lf 7852679251)) (node (lf 3359035) (lf 4563746828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 945837292856688660) (lf 13745036271621)) (node (lf 30240126951443) (lf 13825064984) (lf 30240126951443) (lf 30240126951443)) (node (lf 1549304248956297302) (lf 8265069192104676802624) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284712) (lf 105015709204536) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422740499) (lf 13087653934) (lf 1098989367538040874) (lf 3422740499)) (node (lf 35737953558581) (lf 1080973872201596956) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 9150593986731289870426) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1004418179181199434) (lf 2023647) (lf 2023647))) (node (node (lf 3959644179) (lf 981863889644093456) (lf 111056580591676) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 1117024657037197352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 122608834625548) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 909801896485928968) (lf 3408153) (lf 3408153))) (node (node (lf 6510092321) (lf 98959536488472) (lf 6510092321) (lf 6510092321)) (node (lf 13893198023) (lf 9298122882434240004148) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 122606687289382) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260741) (lf 101159633616908) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1098989367538040844) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1135002771930857496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 131953610063926) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 122609640030250) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885902347) (lf 3416479) (lf 91264028999718) (lf 2885902347)) (node (lf 1089973376620322962) (lf 1135043453861691416) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855771) (lf 1117005970708299854) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 127550328660028) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 97863783120946) (lf 10182728842672787832836)) (node (lf 106115288719541) (lf 864786790262095912) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 105012487602184) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 120959097602136) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569877) (lf 8855274904083629555728) (lf 120953527566404) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960527) (lf 105013292908564) (lf 7449960527) (lf 7449960527)) (node (lf 3375401) (lf 74774038937608) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 747678909252026388) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 963870381587218456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443482261) (lf 13423296570) (lf 16443482261) (lf 16443482261)) (node (lf 16577880279) (lf 122607492366386) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 107214463729688) (lf 97861098684458) (lf 5301723147)) (node (lf 134702591025331) (lf 7084360458003596869660) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 138552290541646) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 115455096930372) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 1117015860944044067) (lf 945857082320977976) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1135007169977434152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 127558314983528) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 8855364976076177129488) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 8264961099116549947444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 1004413777510744084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277107) (lf 81368424022028) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 828743702544842772) (lf 10134560903)) (node (lf 16040452239) (lf 1008911876090232856) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 13423345728) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 1099000916571226162) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224988445433233416) (lf 810733699330375708) (lf 127550328635434) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 9150422815860589019164) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 909375) (lf 1004413780866187334) (lf 909375) (lf 909375))) (node (node (lf 48932092846101) (lf 702640709391581200) (lf 990893080339775544) (lf 48932092846101)) (node (lf 1564735) (lf 15033172008) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004648) (lf 12818137100) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440913) (lf 6789068426640514777096) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 783712100156669976) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 1008916279774150708) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 860285396503117862) (lf 8255332435) (lf 8255332435)) (node (lf 3522875) (lf 134148203560972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 1098959680724205588) (lf 9739988966106397196292)) (node (lf 63225610002451) (lf 16107044888) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549304248956297240) (lf 9150548936441364922432) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1153058410315186360) (lf 1044957721445335096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 134148203937834) (lf 10134659219)) (node (lf 35737953558569) (lf 117658213859356) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 9298276037806919712880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 1004423676739420234) (lf 1827007) (lf 1827007))) (node (node (lf 10537361547) (lf 95667175669776) (lf 127550328864828) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 98967723868206) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 12818513932) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 801715504489578504) (lf 3375389) (lf 3375389))) (node (node (lf 12953329809) (lf 327704) (lf 12953329809) (lf 12953329809)) (node (lf 13893165199) (lf 7084387493895012302902) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 105014501408806) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211591) (lf 1044936275599491084) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 127550328864780) (lf 1138823)) (node (lf 127005875298439) (lf 109963242799128) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470404365078690807826) (lf 8265123229802647207990) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 127556167467050) (lf 8121147507) (lf 8121147507))) (node (node (lf 111061010333835) (lf 3408255) (lf 1044926379994873894) (lf 111061010333835)) (node (lf 64325255864371) (lf 864776894657396764) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 1008926176720978010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 12818677820) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931263069331460) (lf 963883583041880142) (lf 97863783186482) (lf 10182836931263069331460)) (node (lf 105565532897460) (lf 837768490630152232) (lf 105565532897460) (lf 105565532897460)) (node (lf 2007269) (lf 860288693024784392) (lf 2007269) (lf 2007269)) (node (lf 17248821441) (lf 12818677848) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230805) (lf 13422952464) (lf 1098987168515063878) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 131953073193006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110620845065368920025317422) (lf 860288693830090772) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244331) (lf 909801897425715208) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3473761) (lf 909808493555695636) (lf 1220741)) (node (lf 10994736881380318601250) (lf 1135007169977434136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376283284) (lf 123157785346106) (lf 16376283284) (lf 16376283284)) (node (lf 16577650871) (lf 891817741525762098) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 286744) (lf 1098976173398310954) (lf 9731956875)) (node (lf 12416622741) (lf 8855247889082935050268) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 136353804124246) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 120952655151172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838921751) (lf 702640708586242064) (lf 101162318004280) (lf 5838921751)) (node (lf 1126004372998078618) (lf 109964048203816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781959) (lf 1004423672310235144) (lf 16577781959) (lf 16577781959)) (node (lf 3227913) (lf 666607512983797768) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 9150548910053085855760) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 7084387492795500675124) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200706664) (lf 990873288258060308) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3391797) (lf 828753594659684364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 909808493555843092) (lf 13355835527)) (node (lf 1974447) (lf 1638424) (lf 1974447) (lf 1974447)) (node (lf 999917328870719638) (lf 1135017070146060352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955257345633878072) (lf 105015709040696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1187983) (lf 1135014318951071772) (lf 7248314410) (lf 1187983)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 8265123247394833252438) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 122608834773062) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210772) (lf 85771570872336) (lf 1098979471933669432) (lf 84628054252200188107210772)) (node (lf 516143) (lf 1008919572671741992) (lf 516143) (lf 516143)) (node (lf 136904835899593) (lf 105015708942348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391763) (lf 666607518889443336) (lf 3391763) (lf 3391763))) (node (node (lf 2214830097) (lf 109961631989784) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 119858847760436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 105014501015590) (lf 16846332147) (lf 16846332147)) (node (lf 3440961) (lf 891810587452260364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098951421956) (lf 3309941) (lf 828753594659717158) (lf 9740061028098951421956)) (node (lf 92487031301390908245950482) (lf 1117005965339246616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398212635) (lf 9150666030031676768320) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 1099000916973879352) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 828760191998033970) (lf 12013723795)) (node (lf 66524279136297) (lf 136349911810076) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 122609640030271) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 111057922941002) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 900818891184701456) (lf 120953527566396) (lf 14698111123)) (node (lf 1153027620231119008) (lf 6863008546213539004462) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 122610311200780) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490077) (lf 828737102253850632) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 123151745089560) (lf 319523) (lf 319523)) (node (lf 16174932169) (lf 9150422830154240180278) (lf 16174932169) (lf 16174932169)) (node (lf 13724936101522781798452) (lf 105015306240042) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3162443) (lf 108856349261836) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 134148203708428) (lf 155653)) (node (lf 15302295684) (lf 819750793317302296) (lf 15302295684) (lf 15302295684)) (node (lf 15101141137) (lf 9150449851752004452406) (lf 15101141137) (lf 15101141137)) (node (lf 16443662517) (lf 14965768234) (lf 16443662517) (lf 16443662517))) (node (node (lf 109960827576452) (lf 3473785) (lf 801731997163995174) (lf 109960827576452)) (node (lf 102816485367955) (lf 1117012562409111576) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439179) (lf 14631370842) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 111057050353724) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 9002839868166017318962) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 9150593952646429409308) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 105012487356424) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 990907373118521426) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944730714125) (lf 9297969740255699828752) (lf 1098987168514752580) (lf 15944730714125)) (node (lf 1630403) (lf 9297996778346138517550) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 7248535564) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473695) (lf 9002839845076273135624) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1098999263142838284) (lf 1597587)) (node (lf 1035927981531652230) (lf 1080962874132037656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 900825491073138746) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 134153237332010) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094371930122) (lf 107212047581200) (lf 1098969576328691750) (lf 1206980094371930122)) (node (lf 64325524332597) (lf 1134992876326158364) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057693) (lf 1135030264822464608) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 108864469516356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 1098976173398622258) (lf 10537312389)) (node (lf 1531963) (lf 1135006070465789992) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 122604673794056) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1044956066809110620) (lf 3219847) (lf 3219847))) (node (node (lf 120957017759898) (lf 1135017066924834832) (lf 1099005860212703320) (lf 120957017759898)) (node (lf 118211393167559) (lf 8265105211006091182126) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 122605479100436) (lf 16040911055) (lf 16040911055)) (node (lf 3408175) (lf 1044909887589253128) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 801722102096216084) (lf 4764803079)) (node (lf 61026049810471) (lf 1008908577555300376) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 9150566947541339553850) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 122607492595762) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11745222791) (lf 123158389325848) (lf 990893079265738794) (lf 11745222791)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 138553095848026) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 12818677828) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 109960826650640) (lf 101162318069816) (lf 14429905047)) (node (lf 33539064504349) (lf 1135012667535654952) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 1098983321566609416) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 74771354189832) (lf 3195149) (lf 3195149))) (node (node (lf 1269903) (lf 8855446040869469945872) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 81371108728852) (lf 1990771) (lf 1990771)) (node (lf 3473719) (lf 97859890659340) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3285391) (lf 81371108769812) (lf 1122313)) (node (lf 131954281660560) (lf 131954818023448) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348761) (lf 131954281152576) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283577) (lf 909832140437930040) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 1597480) (lf 990902974870536234) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 963880281889751068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 9150666042126304673878) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 108858899685446) (lf 2056415) (lf 2056415))) (node (node (lf 1946378259) (lf 810727101253877776) (lf 7248314428) (lf 1946378259)) (node (lf 1581121) (lf 1135026961187029032) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 6375899148) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293461) (lf 9002758780282980319240) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 1080949679992307736) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 8265069185507607035956) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1004411579695415334) (lf 16846315731) (lf 16846315731)) (node (lf 3178821) (lf 97863783038988) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 134148203773964) (lf 155655)) (node (lf 30239321546759) (lf 963865983540641816) (lf 30239321546759) (lf 30239321546759)) (node (lf 131956429406352) (lf 1117002670965456950) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114405) (lf 111055640977450) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885787659) (lf 3219847) (lf 828753596807315494) (lf 2885787659)) (node (lf 1089973376620331187) (lf 1135030259721961496) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 121510733373595) (lf 16913072252) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 6376063036) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004465171) (lf 13826023502) (lf 97862440943666) (lf 29139004465171)) (node (lf 66524816023593) (lf 9298275991627431346204) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 666607518017028104) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 115455969452114) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537319477261) (lf 9150404794865009737744) (lf 127550328864836) (lf 33537319477261)) (node (lf 178125514752004) (lf 13423198254) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211047) (lf 134155384815628) (lf 7584211047) (lf 7584211047)) (node (lf 3227943) (lf 74772696760328) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 6567788569145960087572) (lf 1409359877)) (node (lf 57728185999369) (lf 864791188308672536) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482323) (lf 8855301948771138011194) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 1004403883919212594) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 1008913528579162128) (lf 1098969576329019430) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101305051) (lf 119860592590926) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 111057050353732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 101159633649720) (lf 1237015)) (node (lf 67623924949035) (lf 12214255656) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1004411577682149384) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 1099000919389798492) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 136349106503696) (lf 1099005860212736104) (lf 270351)) (node (lf 118210990497927) (lf 7084369478396991160372) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 891794096455729172) (lf 1974385) (lf 1974385)) (node (lf 3522863) (lf 801722100888010764) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 828743699323617300) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 109964048203800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003799) (lf 9150666026733141884986) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926621024345) (lf 105015306715186) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1187857) (lf 136352529055768) (lf 4563894314) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 102265050841116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 136355548954736) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 134148203995204) (lf 1007679) (lf 1007679))) (node (node (lf 48930482233365) (lf 1008885487810838544) (lf 101162318233656) (lf 48930482233365)) (node (lf 68723839311925) (lf 13825065000) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642281) (lf 122605478772748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 74774038544392) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 9298239956233342550032) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 9298023803242437673012) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 1099000914557960212) (lf 7852679219) (lf 7852679219)) (node (lf 3391803) (lf 111055640805388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 990873288056700948) (lf 22541129293829)) (node (lf 32439150206995) (lf 14362001432) (lf 32439150206995) (lf 32439150206995)) (node (lf 1549291054346977304) (lf 9298086860234290741312) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445854497302812360888) (lf 122607895248952) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422773267) (lf 927848737299611694) (lf 1098993765584617514) (lf 3422773267)) (node (lf 31339772813353) (lf 1117002669220626460) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 9150666047623862812768) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 111057050468426) (lf 2023615) (lf 2023615))) (node (node (lf 3959644171) (lf 1008885487810969616) (lf 1098989367538040892) (lf 3959644171)) (node (lf 11806492703664705601592) (lf 1135043453861691432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 115461539381260) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 74774038790152) (lf 3424537) (lf 3424537))) (node (node (lf 10805813393) (lf 100059182333976) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 8265123228703135580212) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 990883183862710310) (lf 2007157) (lf 2007157)) (node (lf 3293509) (lf 945857082320945164) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 115455969345548) (lf 1138821)) (node (lf 100617059360903) (lf 819754091852234776) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 136351656640566) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443547829) (lf 12818513962) (lf 16443547829) (lf 16443547829))) (node (node (lf 5033517067) (lf 3539325) (lf 891803990382575654) (lf 5033517067)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 1008923977697722454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 127556167467068) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331474) (lf 16107724912) (lf 1098976173398392882) (lf 10182836931263069331474)) (node (lf 136901614297269) (lf 11677319208) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 860285394489851912) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 120952655151192) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569869) (lf 900825488254566416) (lf 127550597431364) (lf 51131384569869)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 122605478952980) (lf 7449927759) (lf 7449927759)) (node (lf 3424553) (lf 1098953083654209544) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 828743699055067156) (lf 4630683653)) (node (lf 1333122668064743432) (lf 1008906378532012056) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16376365266) (lf 1135017069743407162) (lf 16376365266) (lf 16376365266)) (node (lf 16577880247) (lf 105015306387506) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 107214597963800) (lf 909824986230177834) (lf 3154239495)) (node (lf 12148170901) (lf 900818891990007836) (lf 12148170901) (lf 12148170901)) (node (lf 14832853149) (lf 119861129461846) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 122609640030276) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 1117015865977405536) (lf 101160975827000) (lf 5838675991)) (node (lf 138001260109979) (lf 864793387331960872) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257831) (lf 1004418174752014344) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1099005865245966440) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 8043744265628499492880) (lf 778255) (lf 778255)) (node (lf 8486430125394151096454) (lf 8855256909476329340980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171752) (lf 1004418175557320724) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309875) (lf 81369766199308) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1080969471201902616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 963880284305670208) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 101159298105400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971784716) (lf 13087506460) (lf 134148203708458) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 70925010313305) (lf 9150548944137946316878) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138689183988937637950) (lf 945864779774967878) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846089) (lf 6641530507245635469328) (lf 9003002001051137835064) (lf 48932092846089)) (node (lf 532543) (lf 16107044904) (lf 532543) (lf 532543)) (node (lf 136905372803303) (lf 14965620748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 666607515668217864) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 810733698323546136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1135017069340753972) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 1004400584578973734) (lf 8255332403) (lf 8255332403)) (node (lf 3350935) (lf 828760191729549324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 990873289130475540) (lf 9740061023700435124228)) (node (lf 63225878437907) (lf 16643981336) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 8855446067257749012544) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 105015709368376) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 12080021539) (lf 127550597431338) (lf 10403094675)) (node (lf 35737953558553) (lf 119857237147676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 122604673818632) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1044946177043005514) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 8043564121643404345360) (lf 7248478268) (lf 12550643867)) (node (lf 12953526433) (lf 7600869301964008489006) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 6376062988) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 801715505026449416) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 113254932480024) (lf 15100813457) (lf 15100813457)) (node (lf 16040714383) (lf 102266795671606) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681444) (lf 122606687453222) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260743) (lf 101162317971468) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 7248478220) (lf 1204359)) (node (lf 100067236438150) (lf 12080021528) (lf 100067236438150) (lf 100067236438150)) (node (lf 12470512451469747699730) (lf 9150593966940080570422) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 127558314950698) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944059559947) (lf 3441023) (lf 91266713354278) (lf 15944059559947)) (node (lf 33538661834773) (lf 10469310492) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 1117012567778066522) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 7248535612) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99516339626131) (lf 1008919579315667022) (lf 1098976173398458418) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 864790088797028392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892455) (lf 1004403881100640264) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 7248535640) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506840682645) (lf 963880281084444688) (lf 1098989367538319434) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 136351119769646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 1004403881905946644) (lf 16175194347) (lf 16175194347)) (node (lf 3260715) (lf 945830694444744712) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3490145) (lf 81371108556820) (lf 1105927)) (node (lf 10994736874783047434250) (lf 864793387331960856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16376365204) (lf 131953878499386) (lf 16376365204) (lf 16376365204)) (node (lf 2039929) (lf 1004411580500721714) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 548888) (lf 101159096746026) (lf 9731956871)) (node (lf 16443187381) (lf 9297969746852769595420) (lf 16443187381) (lf 16443187381)) (node (lf 16980353181) (lf 138552827412566) (lf 16980353181) (lf 16980353181)) (node (lf 140754468946140) (lf 122610311200836) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159251) (lf 79167521751056) (lf 1098979471933276216) (lf 12282159251)) (node (lf 137451705688218) (lf 12885426216) (lf 137451705688218) (lf 137451705688218)) (node (lf 16577781927) (lf 1044940126038065160) (lf 16577781927) (lf 16577781927)) (node (lf 3260681) (lf 747672307484426248) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 900822192135553076) (lf 13490512009) (lf 13490512009)) (node (lf 16175194345) (lf 1004423673115541524) (lf 16175194345) (lf 16175194345)) (node (lf 3424565) (lf 91263491948556) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 81369766526996) (lf 11208417415)) (node (lf 16174669969) (lf 113263120072728) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951382) (lf 113262583201856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 101161445654584) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187977) (lf 98959536488483) (lf 134148203773994) (lf 1187977)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 9150566962934502342742) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 990900776048754758) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252196339615170568) (lf 8043483056850111528976) (lf 108856349327420) (lf 84628054252196339615170568)) (node (lf 1581247) (lf 1117005965339246632) (lf 1581247) (lf 1581247)) (node (lf 136905372803273) (lf 122607894986764) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178773) (lf 6789149491433807593480) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 10469212184) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 123157382692916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 122606687060006) (lf 16443662547) (lf 16443662547)) (node (lf 3473729) (lf 945853783786012684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79174032212100) (lf 3252619) (lf 91263491981350) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 1080981565829988376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033349713947) (lf 9298239982621621616704) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 12818350140) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 1080971125167358006) (lf 828760192534904882) (lf 14161207443)) (node (lf 66524279136281) (lf 138548935098396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 14965997631) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1099000918181838922) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 98965710602256) (lf 1098999263142838332) (lf 12550627467)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 127556167467020) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522845) (lf 828737102790721544) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 131948911853592) (lf 352291) (lf 352291)) (node (lf 13893181585) (lf 9297996782744185028662) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250566708) (lf 122607492284458) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3260747) (lf 5906071564) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 5906137100) (lf 286725)) (node (lf 1368103) (lf 864786790262095896) (lf 1368103) (lf 1368103)) (node (lf 131956429406408) (lf 9298023804341949300790) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104933028069) (lf 12818350122) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 3506553) (lf 7748434242956652068902) (lf 1138699)) (node (lf 133603213615283) (lf 1135026961187029016) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139091) (lf 15034024032) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 122609103093820) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 12885450816) (lf 97861098766386) (lf 1220629)) (node (lf 66524279119913) (lf 9298167905236374257692) (lf 66524279119913) (lf 66524279119913)) (node (lf 1089999768121016514) (lf 74773166129160) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657969217) (lf 1004423677276291154) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537051025421) (lf 100065222246416) (lf 111057922768964) (lf 33537051025421)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868452) (lf 14966161420) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490079) (lf 74771354583048) (lf 3490079) (lf 3490079)))) (node (node (node (lf 873778601320824964) (lf 3440987) (lf 127550597431308) (lf 873778601320824964)) (node (lf 31338833174537) (lf 1116991671687872536) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309248211) (lf 105565599039546) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 134148203995178) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094170578948) (lf 13087408144) (lf 9002902911963730853926) (lf 1206980094170578948)) (node (lf 64325255864341) (lf 6862972507520915324956) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846489067610) (lf 1135039060915486832) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329235005) (lf 108858027065412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147990677) (lf 1117010363385823267) (lf 1044932977333436466) (lf 12147990677)) (node (lf 33539064487979) (lf 837769590141796392) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927719) (lf 105012487815176) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 1044957723861254236) (lf 3227907) (lf 3227907))) (node (node (lf 120956816408724) (lf 117657408552976) (lf 134148204101720) (lf 120956816408724)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 105013293121556) (lf 16040911023) (lf 16040911023)) (node (lf 3440943) (lf 9003056017858387312648) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 801722103438393364) (lf 2617368583)) (node (lf 61026049777679) (lf 1080966172666970136) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 9298140900131284402234) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 1004423675128807474) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706439) (lf 131948911812632) (lf 1044936275599491114) (lf 13892706439)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 131956428636256) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 7248535620) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 9663873040) (lf 1098979471933341752) (lf 963870385950048390)) (node (lf 68723570860085) (lf 1638440) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 1099000913752653832) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244301) (lf 74772696367112) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 9150593946049359642640) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 900825490670485556) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986913395) (lf 105013293449236) (lf 7986913395) (lf 7986913395)) (node (lf 3506487) (lf 101158828195852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 1098959680724041748) (lf 13745036271623)) (node (lf 1466419) (lf 136352864600088) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 136352327729216) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 945860937456959544) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 123158389325864) (lf 1044946171204288554) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 981894680399265820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 9298239994716249522262) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 122608834936902) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 819734300642836496) (lf 134148203774012) (lf 3959660571)) (node (lf 35738222010401) (lf 1117015860944044072) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117024664621465800) (lf 14965833740) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326229) (lf 828737101985300488) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 1116978477548142616) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 8855364995867386429492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 1004413778718703654) (lf 16846315699) (lf 16846315699)) (node (lf 3195205) (lf 1098976173398310924) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 1098987168514752524) (lf 155659)) (node (lf 56628003266567) (lf 1008901980485435416) (lf 56628003266567) (lf 56628003266567)) (node (lf 1080987069697294480) (lf 117659958689846) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712114357) (lf 111057050353706) (lf 16712114357) (lf 16712114357))) (node (node (lf 5033271307) (lf 3375485) (lf 828753598149492774) (lf 5033271307)) (node (lf 1089971177462849682) (lf 1117024657037197336) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 138003542139035) (lf 963883583377424462) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 14965997628) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 14362894422) (lf 990889780730888242) (lf 29139004497941)) (node (lf 66524816023577) (lf 810743593928343592) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 1004384089891045384) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 122609640243282) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537050976269) (lf 102264245534736) (lf 7248478276) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 927851486078681134) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 860278798225293332) (lf 7584211023) (lf 7584211023)) (node (lf 3309863) (lf 990866690986704904) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 747678906030800916) (lf 4630585349)) (node (lf 1333096278779019272) (lf 109963377033240) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14832787605) (lf 9150449853951027707962) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 97860763222066) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 828760191729549354) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 6715425576528734748700) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218715) (lf 123159127523406) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 122609103093828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910035) (lf 1135026965952036954) (lf 891813885987225656) (lf 1677910035)) (node (lf 94905178124558541550665770) (lf 1008906378532012072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040927463) (lf 909801897895477256) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 127556167499880) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 100067638165556) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 1004411578487455764) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162419) (lf 828743699054886924) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 828743699860488212) (lf 4765048839)) (node (lf 11745419407) (lf 12885426200) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 9298239979323086733370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 122607492759602) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9346855575561) (lf 85764591607836) (lf 111055640952874) (lf 9346855575561)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 138554572243056) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 134155384815684) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 1116971880478343184) (lf 1098979471933505592) (lf 31337759285257)) (node (lf 68723839311901) (lf 14362001448) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 105014500835340) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375377) (lf 1098953083653816328) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 9298275985030361579536) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 13423247412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896979) (lf 105014500868134) (lf 7986896979) (lf 7986896979)) (node (lf 3440955) (lf 5905924108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 1044916484390453268) (lf 22541666230281)) (node (lf 63225878454323) (lf 14630469656) (lf 63225878454323) (lf 63225878454323)) (node (lf 1549304248486510616) (lf 8265105220901695832128) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410315284664) (lf 990893079467360312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 1008913530592428078) (lf 127550328864810) (lf 5570453523)) (node (lf 31339772813337) (lf 1135017067730141212) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 9298240000213807661152) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 122609103208522) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 1134986279256391696) (lf 1044950569250865212) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 6715425586424339398702) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 115455096930316) (lf 7315742795) (lf 7315742795)) (node (lf 3473689) (lf 1098953083654062088) (lf 3473689) (lf 3473689))) (node (node (lf 12953329821) (lf 105557411561496) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 9298167918430513791028) (lf 13893197967) (lf 13893197967)) (node (lf 68727329415221) (lf 1004423674323501094) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342661) (lf 101160975794188) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1098993765584617484) (lf 1204357)) (node (lf 127005875364007) (lf 837768490630152216) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 138550679928886) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 14965997610) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624270987) (lf 3359103) (lf 91265371176998) (lf 13624270987)) (node (lf 33538930286643) (lf 819740897712603164) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 1117010368754810966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 127558314950716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836929063844724740) (lf 16644595832) (lf 97862441009202) (lf 10182836929063844724740)) (node (lf 136902151184567) (lf 927837185984806952) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443580645) (lf 1004400582565707784) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 122610311200856) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 1099005860212703300) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 119858445107246) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927727) (lf 860285395295158292) (lf 7449927727) (lf 7449927727)) (node (lf 3457321) (lf 74772696825864) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 81367887331348) (lf 10000343173)) (node (lf 32438747488267) (lf 1080963973643681816) (lf 32438747488267) (lf 32438747488267)) (node (lf 14765670548) (lf 113262180548666) (lf 14765670548) (lf 14765670548)) (node (lf 16577781975) (lf 97862910771250) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 107214866432024) (lf 97862440861738) (lf 5301723143)) (node (lf 16443154611) (lf 98966515908636) (lf 16443154611) (lf 16443154611)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 6376063044) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175955) (lf 1135030264486920288) (lf 990893079265771576) (lf 3691175955)) (node (lf 104466155454618) (lf 12482723880) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040911047) (lf 122604674023432) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 134148204101727) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 9150404814656219037748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723052) (lf 105013293285396) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3326259) (lf 81371108376588) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 81368424349716) (lf 13355786375)) (node (lf 1581231) (lf 1116998268757737496) (lf 1581231) (lf 1581231)) (node (lf 135804116164759) (lf 1080973874617516096) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643491687329514818043960) (lf 105015708975160) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1224996691971784712) (lf 981891931620196380) (lf 111055641018410) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 900825489059872796) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 8855446074954330406990) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105595) (lf 1004418178912763974) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 6862891436130552741904) (lf 1044936275868319800) (lf 84626873552489231146975240)) (node (lf 516155) (lf 16643981352) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 105015306240012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490065) (lf 666607517547266056) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 837755296490422296) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 113261777895476) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 860288695038050342) (lf 7718199347) (lf 7718199347)) (node (lf 3375425) (lf 97860561813516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098481635332) (lf 3195253) (lf 1044916484659019796) (lf 9740061028098481635332)) (node (lf 92484965266054652776169490) (lf 16912449560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133398278219) (lf 9150593972437638709312) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 122607895412792) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 12080144436) (lf 1099005860212703274) (lf 12013707411)) (node (lf 66524816023607) (lf 123155772080156) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 14965833791) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1044946171204460618) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 6715425569931664982032) (lf 134148203937852) (lf 14698127515)) (node (lf 17248559289) (lf 8855247898978539700270) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 14965997580) (lf 16846250187) (lf 16846250187)) (node (lf 3440925) (lf 801715507710803976) (lf 3440925) (lf 3440925))) (node (node (lf 15101075617) (lf 117653515862040) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092016033906830) (lf 7896044233139708969014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 1098983323579875366) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3293511) (lf 1098979471933243404) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 134148203937804) (lf 1597575)) (node (lf 126456052433063) (lf 963869282075574296) (lf 126456052433063) (lf 126456052433063)) (node (lf 12470512453668770955282) (lf 9298167919530025418806) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 12818677802) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 3473791) (lf 1098969576328626214) (lf 15944059559941)) (node (lf 64325524299827) (lf 981870486713860124) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 1135026966287581274) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 14966161468) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312403) (lf 1080977167783411747) (lf 909824988512075826) (lf 10537312403)) (node (lf 136351858475188) (lf 109963242799144) (lf 136351858475188) (lf 136351858475188)) (node (lf 7449944167) (lf 74771019038728) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 14966161496) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575444) (lf 981894679593959440) (lf 1044956066809086040) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 138550143057966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 81368088805396) (lf 16175194343) (lf 16175194343)) (node (lf 3309867) (lf 1044909887320686600) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1098959680723828756) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 109963645501464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 136351925076026) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 1004413779524010034) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 1597464) (lf 101159633616938) (lf 13892722831)) (node (lf 16443154581) (lf 6863008536317934354460) (lf 16443154581) (lf 16443154581)) (node (lf 1135030266232520860) (lf 123159932829786) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105000128732) (lf 127556167467076) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429642899) (lf 810727101253746704) (lf 891813885987291192) (lf 14429642899)) (node (lf 35738222026805) (lf 1008911876090232872) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 1044957718224109576) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 801715503818178568) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 8855419019271705673744) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 102266661453876) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974511) (lf 1044940126843371540) (lf 1974511) (lf 1974511)) (node (lf 3359031) (lf 91265370996748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 1044916484390223892) (lf 13355901063)) (node (lf 1581201) (lf 117661166649368) (lf 1581201) (lf 1581201)) (node (lf 1108007568553853078) (lf 117660629778496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 122607895085112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 98960543219752) (lf 909835981346619434) (lf 1319057)) (node (lf 7010591510958326464662) (lf 9150449837458353291292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450662432) (lf 8855446079352376918102) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 1004423676470984774) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210760) (lf 8855139796094808195088) (lf 5906137148) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 1008923970718318632) (lf 1564859) (lf 1564859)) (node (lf 9150666052579048063176) (lf 12818284556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195157) (lf 747672308961034248) (lf 3195157) (lf 3195157))) (node (node (lf 6509830173) (lf 963856087935844376) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 131953475846196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 105014501081126) (lf 16443662515) (lf 16443662515)) (node (lf 3506497) (lf 97862440861708) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 909818389160345638) (lf 900799099506311300)) (node (lf 102816619602099) (lf 1117010363385823256) (lf 102816619602099) (lf 102816619602099)) (node (lf 104575551798932480008470554) (lf 9298276011418640646208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 6375899196) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 1116999922186387510) (lf 8117396152626348228658) (lf 12013756563)) (node (lf 35737953542185) (lf 9298086840443081441308) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 12818571352) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 115461539430482) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 7600869285471334072336) (lf 127550597431356) (lf 14698373275)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 127550328922124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359007) (lf 7305739390291907379208) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 136347495235608) (lf 417827) (lf 417827)) (node (lf 16175079631) (lf 900825490804703286) (lf 16175079631) (lf 16175079631)) (node (lf 139104933028083) (lf 105015708942378) (lf 139104933028083) (lf 139104933028083)) (node (lf 3293515) (lf 120952453562380) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p30596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c417a8b2aa5170c2c9454bff949a2ffc17c8b3aa55b07741a0903182ce065a7dfc1df1082065c3bec7e30ef93d66345833889bf130c26f4f57a062425c0c78fbe9e8f3e347a3818f1ead16762cf859d0a0d3d2641c88819106220217bcf491eb227bc17b89ec9eb30c3c17e8b289e930c4417d830d14593cee9568f490326065479d4f499eb2063c7a452af8a6a1582956cf551e8606447c7529d8db21b8435b439186fa00d408b884707212d0e5a1929ca55705cc0cf52a98e1a1ae2953c4cf0c6e0eac22f52a594ce01bc4d152a387860fac1dc52a195162d9c03789c686770d7c19d529f8072015403e4c058ae20234279823d109a1e863ea87a096872d0c18582f516612d0e5a182f918094a7651c89ff05e6295a94dc019003e01f294cc01d00f94a5e149802702fa0cf294ac05504454a4e29e85390de909ee0ff827aa5231a2c19d528f98ce2bec1a08c3ea51b15c40fe9204a43b1c3490e437b8e220dea945ca2f05e6293239fc523008a154c03b885510661cfa944c8bf06162422943d0a500663f0a803c535043d1e8e05783590b221c1491685b90e6b401c3d1452b815e0932163c52b0ba20b1c27982130e6a213219ec35f06794a161af868b06794a0e0ba81a4a5031bdc2f986aea4ff143c2a9527d8b4e168c283527b888211ba93cc1fd011a08fa93bc46708ca328a5e5c50f07212ede8ef8742944f46dc5138bcb175a0c3c5db4bcb85ea0bf45e54a27a36e289c50a82f7143149d601d812aa4e71b8436b867299833304667849f198d49c637c86aea3ab0e042b991d524d549be0198392a4db0d7c2ed85df067149ae0fe8095047d0e4e28983928e43144c2b8837d03fa023401987208fdb20cc3f652698a36185a3b2c8330ec946e618885f8908f1fbc3b3c7d50ecd1a5e27e84ff0d2d1e6e29f91b88f1b0d7438d81f706f51d5638886bc826f07a438284c30b220d6c0578325106a20ec44c886f0efe1e8c44b875510da499c12680d501ae16dc2dc85250086023401585710a1608fc3cf879b106621f439788470f1a00442798213026e18940db86d502c619dc19e52678b220d6c057824aa4cb130c38284dca4c70afc928423b83fa17341938279239608ea8edc51123b549863d7875ca4bf48e438586f4a4bb0e1426884cf0771496e0aa8151209d496633086690de9495e0a88116a4ab025411e47af91161eba929c2bb24a300ec102524f820610aa165c35905950e3e017838f00e6493639c87e6a44b0d54912524b805e0e3a924c38500b603241dc524780c209441105245859e46e2921c17702e60f6a920c4cf237e009c0b881d4a44f0d543829227245a1f5c91fc8990f4548f64498774a4471884911523b8e0a130c2c783e90b72401c40152398d0e1a14283523786ba0dea91ac5170cce1582919c1b101a948c60b48482a45f16442dc522d8b220824126522b898607ac91284dd24531f7c41ec83f1079489e1ac82f3244b07ac1b9522386b208242c8824d03660b32910c68302de0cc290fc35f0d2648762ce86f4a437132c25c84e4a43313341af86950de9485e102803b087948562ab866aa427182435d41a98bd2040c14741a7834e06e40d4520589e648142c252118542039c08c520f86160be4600520d8a5a013c1d04739911a1ce233ac68b0de919c633a86d90ce1482e40b88990ed148263518584a40f1ec43f2438b86fa0e2a902c8591116210a901c56f0b01453e28d914f0a1245048a6837d1fde430c89a80330ae21a948fe520186fa0e4a8ffc5710b0147f61c7858523f71fa442dc87d10b547d635285fa8f3347d43cc472d8e5a21e42fd4721847e1e6439087e5072547e631d814505c547de06e80808ff71fec8fac88b0fc947ce0c880a6a3e3145401a8392a3df03a408c51ed8c76051422e476390ca1d8a8f5c1b7104a224c3c051e98cba198c37a51e7826a187c0af86590ee220fc44351e586b204cc31082cd0cb21efc44c887e810b1a2424b4083810a004c04151e18a6a0b542c3c05d0445160e2c384e90b05477607a812aa3b315bc2c251b58d260ce207ac0f501e60752394c72923691e2e2a991e10f1546d6017802b20151b0626885a907ed1afe35f86d70d811e4615c91b48e6b1cd43c847f790661fda394c0af0e51402636a85b9112e401e44c88669f67222c3fd47298e5200bc015802d00523ecc80682bf0fe3146c10247b18e421fc2394c511005e00ac7e58ff923ba1a94015802f1f963fe43cd87290f6247643cc872110ea213c8039008a3b3001c002829f23b1478e3f891e19116213a8efc88b0f31477600380030ae208f2409c72d10252146291839e8e4b1c944285007805600bc03691dd0c8e401a8eec55309de17d28edc6a50b09476619385cd04f91ece39687b28fe71c943f951d78776158a8eac3cf23a71cc43cf51d18ff6222c42c5009805600bc804802d005208147d982b51fb1473e37c85b88fff17042b147318e621ffa8e6c88b0f15472e3d891c990fa1e6a8e3c5250aa5402628c9008a38b03648e1c83b238321bc3aa51bf827e050c01351bd828204f401351bb815e035a8dcc06104450dc61aa8370a36f46dc8dc830905e228b28dcd1b7180a0bbc52b51b786060bac1808a38a36b03dc8d9c5df051d46c60dd81c3034932ee53a8cc908ca32ea8d7c17302ee0f7a1c6c37d0719) (ReplayFast.packedGroup 6 0x1a4c19e535d896e1af29adc1f711331c3c44c5331869e4cc22cbc3490b2d4d663748254a6af129437d84dca6ab20ec43691c1106a48fc057859126a748bc295822b01ad47961a791e4a6a3059c33f83328e8b029c2a987250e894d3e0f592e4a69b4c2c2db534b89be4d2696e815ea68f470c26f5345a47e1d3a9a1d1bd05c94ce605c83e8a3cb077499c46b182ca065a2cbc67f02ce0d5c25286fb03be130c41a88370f9648f443c83330662065c0cc86b10d5e479404685710b9a039c2c0885923be1ebc3c4823d04f6189c2cb8844a637163c98d534186e24c8c06a533fa47a1e0299ec77d11294cee0b7868306654ce625292e4a66f05bc24152eda5da1372919d23303314cd629a8220a66704d40af53318dfa0dc2997c17709314cb62c783e6a65705a425186c58cfa120a2ddc6e908bd16d62dd86c50b694ca60ee93278e0e0dc2992c0d726471d5c3ef53218e120dc298fc03904094c763ae8116a5cb1c24972531b81620f9a98cc86d0b714c5e3f08872a62b1c7c3f2531383ea1392988c03924954c3e91e876aa61b07d444c530ba602137a984c1f109c94c1e3b887dea60b163c2dc530389ba4c0641e8870a5ff097c04152fd81ba020a97dc59904994be629a9294a5ef035c90a85b8a5eb204c3f552f38cfa1202978c11925df003c05352ed8d624bae43c8836a5d34994973d1c301ad4b8e971836ea5cb0dc4971c7df254720f426e528b8fda1e1292bc7a10f0d495601d924b8a320812918c733106948ae028805303a9488e3978784a38b4714932521d836e212a90ac75910e5484e00d807ca42314549615209874a117a8fec0b101ad479e08185e90521479635785110d6104de1af8136a3ab0e1c9514c0583fa30125e5c37d23f90b1e0fd82c684770a7c11d438f86fa0e3a5a1c2fb2445228e23391e6914300b492b489f85fa479244ec5112411226e1aa922a9133132c9454897805e2f2a449c6872439224604a91d48a570d6c295433986c60ce2446c2f716850e4e1be839291170df492548838ae6495243ec4c5246121461bf885090df00d4908483f8c5a4852419c70b242509de0ff827686e70d541b9424b86b6092a11fc1fd047d08f60fe823c9057079c8dd44dd898613721cdc37f07350e861bf83a0859b0d64166421383f6084a108c1fb042109361ad824c879f0e041e742c986b20b22197c357065d09261ad824884fb07fc13e427983fe09e21b7c35506dd0db61aa836c86d70d541b547e3806a0e3220ec38308390e761bf839c873f0dfc1cf43a386fe0e8a20cc3830831106e1c1841a88ff131423f4483898a120a1f3c4c907cd1dfe3f1877e8fc31f8c3f047d38fc61f4a3e4c7e30f911eb63f187ac8eb31f8c3ac41b7907e06da3bdc83f0ef5202641f88088fab20fc4154757907e1d5a3b8c83f0ee100463ea80108e9b1f543a647418faa1d023dbc7d50f6d1cbe419872e904320cc410474b90661d2a436c86f10d9201e43788068f5321bc3d4479790de1e5a3dec8830f792066441881881e3224c078487991262242412c89310491f3644987cc8f77224c3dd484591322112399c8990e65208e44c8822902f226440b48039132200a3e5c8990f951efe44c87be90cb219443c483190ca20c240fc865103d20be43e882e8e8f21f43a3459b911a166a40ec88d10391e2644587888e3f222c38f480d9116203236ac89f0da9218e45186d4909b226c36a484b91421b52424c89d0da9211644b86d48b37218c2cd44f3909213ca421c84509e51e2642184f28f0f21342794785909613ca0dbc787036d1e0e3c281b68eff1e240db475b8f0606da399c77f036d03c63ad80f080231ccc008472f8e5e0042395c72b00211c9e39380108e471c8c008471f8e3e00423bac1df0986137441b88930eea059c0cb88910cfe1abc41a88990f960a84198c35706610cce1ab833289031314240444f898e113a228c4c708a10fa626483e8879b0e041e643d187020f4220fc383083d136e26184da89b3130c26c52b183d64ac27acc35f1eb10216266808486f70d741bd529186be4a42922c53f248949960f49264a44b1c24912526b8ae649aa921c3872485493e2f4924ea3e30df48f8521b83e2486a910c357244148361bf920ca36b0d7c8da425586c609521fbc4d107ed1256266849487b70e1c1ed43d9870e0f62170c36105c10b961b082e485cf0d8417352e186be0ce219bc35f066d10ae1c4842a876f0e141db4461899e118222fc4cf08bd1176267845c85bf0d8416f42e386c20b8a1dcc38507710ed61c283b487630e141d843b3870a0eca1eec38707b90f7e1c383de88b3133c22c445b899e116a272c4cb09c9126e266849a892f133424b4499899a12628d7c387235d4ad61c292b4a4c7146c93151ed899e47b28fcc36123f14b7e01b929902554b7641c876d91061db296dc79b044614d41e152478a7e491a3c0c781036d4b6627a8519256e088296bc03524014b5608c92d3908e4802968c0e907214b3e28b8561259b13fc30b479591061e523e1c8830f854b2e0ba819ea593063c7a652c7843a087c00984f504094b1601a92c38bf24b0690092bf8fda21ea95ec0e707214aee91f8792a5731d9443d52b780aa01841e152b580c214fc1dc40c5818a030401352b38a02007c11052b189861c2426d528b896e13925ffcbff2516)) (q (ReplayFast.packedGroup 6 0xf741f09459073d51b6a368ebf0a263cbaa37c36106c60af4963546d8a16143c762546b81de1c7aa34d41b0e6a14aaa33c60f0cd950bea178b18a8cb011403b54638a06185a18ec36106ba0c72a2ec7f728ba0f72a30c35f06c20d8c10e801d052613fc10f545f808a053c03b545d87c20e7aa2dc08d014551663d894578fca4802139c57106fa07fc1af8361012a48043f287890e3e09d41398bf4a7634ec42a954558ae21e22a29d44f196e04045365451852a0c6aa27c43f1976118c2338a70a6c74d8c3e3544da8824ae445054418a1a0a84a20544b90261fd24dbc46708d226daa24c9bb129e11944e354438dbe0d84376835d2885511e26480b9036d51163f98722a8870c8418d860f0cd551062e68dd69ca31b7c376866b1c92390c72881510c8e299aa1fc36106c6089629f8061044950f61b08363200d50ee2ae866aa373055403b4df78e96029a6f9c5230735377e04a857307a1376e04780a69baf191c2fc4dd38692309a6e7c35f06c2363e08185e90525353e43385b8958f17340738ac704f61ed43d7876510ea46e408b4ac785f20bec08b92b90bf12afea1d8d8f1a9e377c373835f0dbe06fc0e38df31bb6067c6e7818f158e2afc6eb82bd056237dc35c8dd30d4a0c9c56a4ac79bb637cc6ef86e706be1b7c1ae8ac9064e374c15b8df70d721a945704abf9bb6377c373835f0dbe2afc1798a99064e0d0c6e9943d15492afe6ed8ddf0dce0d7c36f8361157e0c9c1a18dd3158e50f615b86b8a877377c373835f0dbe0d841ae82bf05760ad46fb8dd71ba6376c6f986b91b9e1a941938bfd16720bcc61854398bbe0a325e2c341178950de04680a6a86b0c9ca18c57124f12ace5598ab106862af2a15c523285301141d054278a4649fa1dbc533076d508e2eb80ef083937c60a981169443288424f8a289bbf508c1af83612842374c6ef94291756376c1938dce9bbf50846e98ddf286a508c1b0835d1bee37c46c79431006a50ac5d685cd04f61ed43d7876510ea045c2fc830f284d50aea1082a11ba537c66fb835f06c20d749e1803b1be2374c102829b0a32375c18ed42b063950d66ef85131be5508e1b0835d0636508aa19c5cd0bf150c61af836101c2039c1458dd2a847508c1ae8dd7285f50bc17982f9143150be4f582f5163950b61b0835d063537c66fb836106ba00ec10285191be250ac5f0831d0c92375aa15c6df0dda19aaa11c6df06c21bb41ae94211ba650a46fb82a10536363c6eb925328460c72a14d4211ba60d841ae92631b1e0a64a13c31b1bad509601c87f0a8430d7c1b09420a84714643355421851a0a2c27c941f802e0812a0ec36106c6015410e541b8b2216da227c467089d50661ab867f1089505ea0b8bc706862ef2a0bc347069a30929dac7072683079c9a045e7885211822f1c5e70bc54db62a193b507854a8e951884aa6af02e49b652eb893e19f437d81df26ae0d44975541582fe1a5424b54138e16182433753bf8df64efaa08c7150cdd503e05d80bd004d503625c940b8e2a4c22991d32306e550260b394078cfe0cc2a02c63905cd500e37d849f09b950060f484de827718a409d82cc889f04d430f844e8b6720e441d888110da196436785b299d311a42328ce8a7ff46f4013828105c54ff62c785b6a7f721b43bc53f99f06054482953f788d2118c22c8a5ea7d30bf49f453f585fa04cc31082cca7e74fcc8ab864b23594fce323864f22b549de531927719293ed60c981951f694c162a69304a7e30514230534b83ca4d2a9f7c49f13d14fb69f58c9708d2297a9f5c46308ca299a9f4c13327bd04062348cba81fb040407e81d4a7cf118c4ef53e5884211629f1ca77094a27729f0c127033d303e0998135181d4f7e38081e508d24d2a9eec35f02ea07529edc17506794ee609d93b8a7434e84900532183d64c8299bc683266d15a60ba92908acf159c27a8568a6a7164405787730ef248fc8e0886d26a548ce0ed87570ef648ca9ecd1c301a94f5e9bf80d4a7ab07a426180d70e9e4704399883b0292137a9e9c42108b948c62618465026a48c426f53d18086084a9e7c10f03b2065a9e6c1df26ad4ece9d98196a79733242528afaa793201c41d53c7840e099c17353c584d248829dec13b27794f0e07b828aa783051422f53bf89b64bae97586aea77b131c1ab862904d20b2c3e4c7c910c52e8e05880af17454bb637d92eca77706cc06b53b98c520b2a9dbc01d025505ee0bd81d4a76b019406b4c458cfe19f462253b38ef61f423adc76d0eb54cfe99f81968eeb12943ba53b18e4a210a398c3e907ce148c39883d0a75f1d943cf53ad884247b29d5c16b06614ea605193a78e9a1fba9d2c23f00864e8e397879e8d63043435853a18aa64e7e39287e6a6d70d7c9b5539da45601f29cdc76d0fb60dca9ccc1070bda4e5e209843aa72b1c3c9865393903220e29c8c825106d4e3e9919224a71b07849c5c06f01ad4e263bd87dea70f04c4097827b0f661caa9c2c17102e6009a9c1c5c324354e060bb81a4a6ff47043c1537d840e0b929bdc82510094de638d84e4a6ef137c96e8160a6eb1b6437086bca6e71614430c74d10c14dc69aa9264a6df18cc37a536d8b320f9a9b5c68f0676178e2f186f4a6d316641255367a35e0fda9b2c7df26c720f426f47318e621e129b0c033014d01fe02b807ea6bf) (ReplayFast.packedGroup 6 0x10c48f98dc282933be40a494e31e1505363f7874d014d05266c08e1d011a07f4761803306fa209c05b8d01098253c479384331b863c640a6814901d23ccc1c987e50fde1c7c3a6808d00661c8405380a302de1a0c43e80ad23d553c66c08ec300660e343f7874d1b0238740468ec30066029c0ca8e96a9df50dc9d38392a9db220442454a9a46e52a2a75c04f0a5a0e7a9f7c46919a9040626584cf02014d46066807c905b3d2432c4827904e20b2080c101196d209e05b84cb099e209c78c482d8dba132c26786eb1e3219ac65d482788ce11a465b47d38b9a1d9c28a837d054221bc07385fb0bf207640b493ef04fa09ec2518481069204cc413882d0f861f4c3bf93f5008e4d42451c311114553a602b925c8e5b1cb43f554e797ba2adc2508bdaa9c7133c26684d107b60f6401094e18a0610aa3a4c7490ec6044aa3ad4750fdd533e2ef82908893112c22483e507c6487205bc0b70d325384a6784cb099a12fc0c194e3086610b47618dc31e1600d43f180e92989539626584d129c902dea6786e50dba132c53b86b90c12513c78c40b3816602dc38f54e594f2118c53d54e38dba132c3758f190cd6513aa70cf2709961334a6c89e1038207240d254df899e1334a5354dd8c120c8aa6dc51b24a5536637286dd0d79535e173831e8d771b9436e86130d75535608b8a87a57217ea541c49f14ed27864f094d51506129454354d58942128c54654d3824e068aa68d23714a1533e2678a6ca99b02e49b44cbd899e133465a849f1979532e172828ca993077ca63d30109b953164238112a98711b4a60c81d0fcd52fe07485cb244552f63a3873aa9771c1c2c781e7297352d41b954b78e0a4994980d3010b711c9e3a3872686db1c1c1b654b5a6321f72a59c055006e52c606e807ca95f133c26685c50b9635c4a56c0f908552fa62338be8a95703dc93a54a985c62232a36c5cd01ce48043f287ef0fd61ebc3b3946ca94f0e2492754a584be0c8aa51c2c304f552866b592b51aa1527e02b83b2a84f143c26784d1284e35ac95a91c71aa112ee38784bb2611527634a817f0679526e1a7834914793afe2898ebea7df175433f827c93c327849f789e2a9331c4c33946758e1a19d2a4bc0e70b9a0a8408b9261a4c209f2a4ad39f0aa1524e287864f0452154a4dbc9b72891375e2868dd6a92321ec2fd548f8a6a51fa71dc08f1c75523613e91cb2861522e29983b4a913107400683a0a90f191c2a75485811e028aa41c08f0ade0f3aa40c523008a0e7a73cc2a91cf2063c43d876523dd51fe1678222a8fb1a2c35c547b8a4a4f42a3cc5230aa551de167828ea8eb1d9c08b53f18c764fc2a39c17d066d51be38484dca8db2194a30c27d10de0d242fd545d8c1e2ecaa2cd3310e661f5a20fc0ef0bae107aa1fd447109550760a88076a787003c13e52c78fc22222623cc471896128456a47b784fa1edc3c352578e06195444487e106e547de3818372808f07ec0488047002147d65608c0106822fd26e9c34f1ba53aae38f875c9ccf0eec2af4d49a842360c91391f71b9e0a5415891f51a92396c6cd8e671cae39e443d8d6d8fda47c26a4d1f51b06489c8fb8dcf1ac6352414a8d6d01d200d46af8e7910f61d947554ee186be0d84770524d85625082913c35f06c20ad49e151f7a3ea14546b151f586be0d846c48ee18bbe0adc1464ebfa40247ec2c04eab822e054c6b940718086053c0384ea58ae216141a4926a9cf3172c8fa4e658c9217e2730c017003a47da728c571113938ee23b83d09b430644a1b4d3d8a3a087a693c5711c35342ea1a8b138f3e1d2ca1b4abf8172489a1eec18f286d0bde35191d884e70c9c7034237957e50f411b4271805e48049268074846f2afc11b827328da5074a1f836106c6087410f92c728c200f400d84f509fa14741388d271a363454929946f1a16351401a8b1284e30d8c1b0821f09fa087400d92c7052a147427a803d28c208dca36943f04e23a9472d8e351c0e0dfc929946f03fe369c7658e7d01ce173419382f704fa3aaca2e87b484e30d7c1b18361043e13f410e801b0a3a00f4963823704e651b4a0e943f005e09c41ee8d3d1bfe366c72b83271cd60f0c0a88a3e9a7b0d8436f86ed06ba51bc33583209a0b1fdc3c24b1387ba0a541b0835d0b9a1cfc190863d25851cfe2f682c087bb07fc1be82bb24c639846ff8e791cae173419382f71cca0f741f0945910a10bde2b9925724d509c6a1f941d06c60d8410f84f528c208dc715925328de365c1e18e50846f09cca36941d287e1b7c1b086ed06c60d741748ebf043a087c9639461007a147411b8e3b1a2a00bc1168ee10e7e053c4468d3d1b2d08de1b0835d1a0a00bc1168da105ee08b401781ff06fa0ba41af86df06c21bb41b1835d029e0bf417a888d24fe2c4c59a866d109e09c415f871f046e364a6d0c2e906be1b7c1b086ed06ba2c9c594888d13da19b4305814f057e2ccc1a18da085ef01dc3a0885705ee49faa38c22d005e1fbc3f387410e4a01dc17e927e9a0b344c68280331a823484a1a8ef58f32480275fc273283a349c116943f1d4a51b475f8ee10e7e00ac6b14ee186c20d7417b4ebf85d21b7c1b086ed06ba053c4468da71a7b498c33642739e5e51b475f8e1b287e3b84a0e8d3d008a00bc1b08363043a087ca30801b09fa147472482731dea))) (q (q (ReplayFast.packedGroup 6 0x15c40fe850b0ea20df42b98d011e0e172c542d28b24dd1d462b881fd0a163ad41f18ebd07061a8c2e5920489ab02dc26a86471c2e3ae478b857386fa39448fd926e89ab02dc26a8e171d723c8c01982bf0ae218f42858bcb08f21a642e2926889ab02dc32784d51e5a536c73844d5816e498c20744798ae207f4285837d24021f943f4878910b615142c0440f8a163b3c71480330ae22f2c3548ea2857302dc15c850f1d910ae605b80071b9611e47878e21081e133426883d90ad63b24019945703fa0ae223cc03b1b863b242188f1f0b8a13e428780331e72191c9618449852a0812207c4cf09a214942918cd485730e0c8ef878924f2175c2e583251c9e0ae479c43818fde1d34a2d426b80aa52c2108d39f2401053626584cd097e060c026c14d240100262b987e6800f09ac26a80b7150a142c217843308f209ac26a8a850ade023c21782110012001c05b850b093a130490087e50fde1fa47d9874d10b6520c1e89485014e16042c280b103b605a42d785b10cfa035c3a787511006208c91e83e90902065c29186a51a0611240264009816e142c75783e31d6a0e049318008842309ac26a8a85085e02dc66e838104223ad4219840e900b0c9ca46440f816e0f8c28580099d9e172c74080091c15084605b826b09aa2a142b7808f00ca001c285849d099613444458bcb0fca1fbc3f491df239a3ecc3a6885b29060f44a4280a70b0205a406680d1019e16b42d78433081e0f0c1ca83e9100a202c91e87ad032e1a947528d8126d21494021822b04213376285842f08f33bac23c838324c63bf47438e110b960026352928c800f00cc7578033150a15bc0048007016e142c21783e31d6a498c76785cb240a1a947404a85816e1b7426584cf0dd610cc79c866b150a3c7a66acee7256a37d265dc0dd081132760f5870906e648a4958404d806602dc28792010fca3ecca4183e50fde1d343d8808f09820e84022804d014e076c9bf80d6950b191c65d44d59b5602dc6d980330a1e480426a86991b961fa442d850f23b1135613584cd099607040e4841f833e12fa135c1c10392107c1358dbd03421352429c4cf09a214942918d91256a36ba26acdcd016e1b7426586eb1b7219ac32384d509af2bec2508cc889ab1334661447b88f619243238e6c88f73c8c3278e7a88f3133c26885250a46379c95a8ed288ef13c4276948887c7133c26885250a460bde6f192b51d5109ae698841f016e1b74375866b05ee3abc7678eb90c8e09ac23d8de308ee0f8c75c44778a4a07ec323850d070211dc75a8dc319aa171427c847888f73b3c75c86470a1a0e0426784cd09a24ad4754852307c611dc75a8389249e370c71c8cd50b8a13e40ff84798f1221d42fc8295263d0f8e26584cf099a33746758465150909ae05b8ecf1d72191c047838119ee1bac36e866b0996133c26084cd09a234ac015826b1bc64ad475483c31926328c64e8c9707ca0f8c26b84d508f611e42238445243909ae75c8ecf0c8e143426784cd03f6149411580430aa6213c42991cd0e3e2194a3d84350712493c6e18e390b8a09ac2fc42f7883e34c405b850f006648043f4885b1c7634fc3238eef05ee3c7a69fce1d1a7d37ae26784d11bd64ad476d4e3b816e38ec29285231b0138ee05b8f231a7e193c73d84351b8613e49294e1d8a1e13bc29285231b0200cc26784d124021fac43285f50d4e37e66ee92b51d05360626784d11bf24ad47744d3f8066143c1be84cf099a34fc77e92010fca3ecc6c084350712493c72981ff0f1215bc79c4cd58996133c26883c719b2335423294e49b87133c26694ac9b03133c26684f10b8a38eca568f109a7f00cc28792010fd6219421a850f099e133407c842b0b8a13e42fc829524a134c620f80b7099e1334796850d1a623af469f8f070712493c07c8e471e2e10ac2e6864709f24b0c14a92169a7f107c20984349a6300cc75e4d01899e13442928523100337bc95a8ede883f02dc20f8dbd1b66023c6d5850f006648043f7874d014e06546d245738e4a153a20fc0b7086234fc04681fd083e3c5c7838ef31d7a0e0c2b9850f006648043f287ef23be20346c082b91c8e03bc2eb841d00221e24220803d0a3a497476f441f816e10c469f808d03fa0724372841f1dd63bbc757850f006648043f287ef101a20042788d311a0238fa698c4311dd60e0c77784cf09a203bc20e8011088200f476983b3256a379c02183bd1a61200640691df070602340fe8d81057238fc07785d7083a00443c48441007a147492e8ed2883f15cc6e18eb508ee38ec40087fd0f42204c20f8e391b020ae26e1c5730a1e00cc90087e523be3ecc71d8d8105723904744832724d50ae62ef80f705720a426c0c32524f134fe37281c91c1638447098e190a1e00cc23b92010fca203420f8dfd1a03177c07b82b9104f0cf41484149832a029a05bc827016e146c68081491b863c640a981511ce634fc15e931e829305247618d810066209c05b843108663c2c7938f19071a1f943f787eb101a1d3441880a70952003c232841a9a0305247618d810066209c0c18d011b8610c415f92751e1603dc725838d25ea107a680ce1d1b0105266c088271a023c9c2198dc3029238760c78e9682933b0c6c0803302920e343f7874d1bb534067618d81006605241c687ef0e9a023c41384771e16) (ReplayFast.packedGroup 6 0xe641bf84c1022602cc38f81df02d20f2467d8cfd1a6e3c0c039844b013a4f5a67dc4c1088e110467d91eb08fd35462658a63099a29842678a5f006a48043f787670bda10b42ee842b1e2e03849f58391022618249758a689a9b041c26784cd093a128421b81130bba03842154805912e0e5426584cf099a150c75c8d4d100a34ac1e1815114be2984531844127d63ad4304842d14d2127c75e4805899e13344028eb50bba10ac00b826b029920166a680e9100935362a180071acd34c62ef86169a5b211c08c4ce18f5e0f8c6708e331d3e38142eb875099c303a401a8ce10bae0a7413e8119064e063c6aa4ce1806a35641ee8dfc904f177c4134cdd8a360af41024c4781ba10320a6c543188e37d42858dd11bea15c46a8808d000e00c40a68de2988f150c6a880071bde37446f1850f006a48043f78d510e9a3682402cc97284a3a0471c82950bae382c6b388051d912fa6016945e912f0bdc1be8d2d188e225c3f787670a8611dc66e802d17d2044c0a88dea97d3150c23b8d31031e2fa217bc4cf09a20bda66ec0e901ce337466a85e919c134c626784d11bf134b64dd8de51a23037494f4cdd899e133407080e9085633524ddc3bd137530160748df089ab0af4a1243e38a861474292852309aa311ca7483e3000e2fa21f1c5250a46135462383e3052a147498f942509f2360415382a1180a34b467044d587c60a5429185250a3a150c03284d519ba151c23b81511a2249746f283c30442096c5324d1188ee041c26784cd0026007410284f90a363406215843a99bb0f8c291852519ba33846888d01053a3772688c4d50a86134426792b500ca11dc0a883c313e1337626a806507c60a5429185250a3a1b7426786eb09a2150c6888c050ce6055466e864f14ce36042ef8d311a7f4ad41e14d31839e1bac6f282e524ba00741474d1189aa148c29286dd0dd6150c68081511a223604335864713fd344626a8d010a4a148c0a885df1a22041c0e081c917d2067c0c789d09a23149429183e3052a147426784d11a2234b66f282cf859e0a3c00e947e9a03150c23b4ce1899e13446704cdd87c6150c153847687c7148c29283e31bd5214e01a92010fca1ebc073827b27ea0e421f1c5230a4a150c4298d8107c611dc32384e709de4b12429c5230a4a139c277851d099e133466e8cd50712493c21885dd10a60f8c215803501c20074900839124ba1f940a88de51a5a38f43d78d009a071ce43af4d01a9464a5266eccdd09ce13bc1f18d010866214c0748035072248043f287ef101a1d9c20e811908ce060c15e8d029a234ad46ee4d03899613345f08609097d34062098543086e33de083847699bb150c23b85250a4630146f5864f0dd6150c36e8673099e13342688153119a337407480e719aa493c670ce3d256a375266ec5230a4a37ac602815309ce0e441f14cd5899e13446f492b51dad325e28d82b7263d311e26784d11a5a4ad46884c05899e134473192b51bb12fa626784d1294126ee26784d1293d24e626584cf0efb11e45f48a2288f3118c2348a1e88ef11e424e8007016e1b7426584cf0dd635342178d711b0e142c3be82e9137635ac6028d8d295e24e43358d771aa2191c220925308ee338464b92d90b62226c12b8c72980b536c3be49bb9b0e02dc26884cf256a354449cc50b085e35c41c184331ace3634a5789390fca0e2a49cc52512711df605b8d87085e35c41c18d5d0efa354429282290866363432494af1ace509c42789398ea235523becd5d085e35c424e80b70dba132c26786eb09a24ad46b592630cda3634324877d1aee110464b8ce116c20f0c11680dd1376249e0f491c48efb498c6c694af016e192426884cf256a35ac6c3850b08ef148c2178d710706133c6bb84410a9e249c42787b1101a11dc3c4475183fa142ca2a44798dca1b7435e800708f235ec6c386a91ac111e615c800700761b9426581c1039213346bd833d1aaa06946b08c47064e3564207c0f7056a0a4427c820485733534003c40f016e0ae40038d950ae2023428584791b55001e20782b9000e36541c384cf099a1d446da924f1b3236ac39083271b491d462078413086d11e6019814c881f02dc15c850b000e1334268840f085e1d4449c84791c160f8c75a81fd0ae20e0c4218c050fe609041ed83d9003613f492e8ea9088248341108de288f302dc15c840f12721d4423c84330efa38a2622c57b0a9d1df6285803324021fac43286470bea1a947024479816e0ae42858033081e48043f4885b0fde1d343f291df06fa24e424e86dd09821bac26681fd011a15c421984792862028c5e594370b021e243358357064a31140b3834903b616bc2d88521032e1df44314939885e142c27885c5127200cc90087e523be33542e585d70866394c71480f7056a50c4192829099ab142c0198e13011a05365e5869902991d4621787511e06172c2198f22927310bc75a85cb08663b3a3a8ceb91c2e0df428581fd0ae249bc3f2878909ab14942918dea881f02dc26a87511c1600cc70c850b24021fac432840f1272498c71449398d4617d2207c5c51b86384c93185cb081d1d4605b89390b8a370c3a89263081f103c796493989aa02dc28586e50dba1bac93186b70cd624e466a8e1d1a0124e62b881fd0a160f8c75e8ecf0d4624e49024cd586fa15c40fe8a848ea3)) (q (ReplayFast.packedGroup 6 0x1bdc63c4c25868a3092a34c27f28e54f2ea678eeba3ce10ea56dcadb18560d2463c4cdf86862b3253ed3cb19a1290e09982c893bf3bac4ef8a7d1511277e234846719bd1dd623184791502290c3ba89de94fb118c53e45378a6e0ee2a2fc7010e0631d2a2ac42508b9513e0f581df03ca2762a23cd5524ed441614e9104a84f31f456e83491859502689e904d054243ea9f6c9d906a2296293bd3ed24ed196e961865a95ab0cfc1a5834d15a94fde52981d915b54dfe2ef937ea7eb49b493453eb8c4230629ecc51304e14f5e1a5834d16154f062ef9268a767150c1e153a184ce48829cfc1c305c54dfe958843aa6f3051495882e6a34319248d0537782d206da940c67d094605a49404bdb893e2f6a32ac6210caa21229b4c4a318c1195609986210ca904ee104813aa6c720243ef533d8a5e158a999c4ff0a0616aa940c197267a4a02998c30117c1482e905844ea61f0b8c170814104413bce37d810f094a3bca042c1c301094bae1d284589e933d2432b4ef383b2136c41c88370eda48f4779815aa5cb506433f8349111e1aba971c52f0ac14b166e1834902ce4eca402c5a510094b0e1c4838508b14ac61c485e90a0d4a8e14182e28d8747b418d465ba37e117a32bc65b0d86195a946c42308b14a2e33e81690d5e4cf40cb432f8cfe0cba393c727014d49be9878156a4bb1d5c3e8524f804200740655231828a0b9a44fc209113d48b636d86e90cd53efe7df84dca42f07940f0896c96c311945b047c986b218a43e4813aa3e706e424b51eb83da2972391c7390e45476638492e29e4f1c0479351c58c3e1142793c1e51e4d3cce38284de9e4f4fd423493629e33188417e86588eb71d6c0ad4f178d521a948aa4f0b8d3621121d1c52d07453bf60a282e49df3477c6c041ab821e055a0b0c42d23d905760b081ab02b93bce0d781969ddf1bec3ba4eeb99da2a3c2328ce49dcf0c4452a4edfa3ce0b9a76bc061044119563b687c3110235340ad82a10ca93b4e37b8ec98c4204cc90e4ec380aa014c1734eab8e02079423484de9d4b1e3c3fb920c9d2f119c9994e878c92469a416c4b9081902a607e842a814b20b426f40038152000c0524e79877e015ca454e738782020a738d4ed0cb1399675581189c9f03ec1474e4b83da067a71fc5cd242138ee2e680e704f9388607f828e9c3b52549004e1781ce09aa709c01d0525384628793a0958f0a9c5634e0b83ca4dda6fcc1e524612f2e2898bca9abb18cc6ae4df58a1a39920a4c08d029101c611380709be3144473c4def8b2251a23bac3470ee91b360f486cc9bd7143c96b467586be19d26f4c5252925379e28991d89bcb0d6ca234dd983d24b926eac35b2459298615d8a609ba308aca3d45e78c66179a6e1c349281136ce0ee93309b430df4937488383fa220a6c3c50f111536060468571047935de28a92009acf12141ef4d5d8a0a46fc01383ad08bd355631d93c09aa314bc29886f499eb12d467a4d4d8c420b2a67dc4dd27920fa267ac42102ee125a1d9c05f076533860e181bb0341016e02d81d4988f0c5410f4a61a4c6494c28c831c94bf178c1484a5d89a202fc0ea49c383c6056a45cc1dd03ce078c49d489b8c7a513c65b846914d921465d480af138d0ab613482ac900b168428346cd815e4f6493245dd8e12226a2e9c0b10b1e0fa22e7c1f726f1154604c848d07bd153e385866a82f713340bd447f83de48da20ec60f0ce10f962c794b684d7173413d40498a86012423b41018882508a024c04902010536159828e8203040420e88050a1e053472280e704d60e420a6cc9708390126080814d083a01540328805112e143c01a92010fd6207c3f787670fca1ec406e85cf08820124239864f09aa39a403e80170aa101264028035112e143c90087ef0ece1074080844107ca111c231804887cb046c135c2952849012640288970a1e00d490087e70e4a0f8c2a78705020210743f287b1029a13340ef826b0362012442883e5016211fc25284a1138618244e0447f89ba174c41a882308fd09ae0ef8065098209ac26e88351076208c8e080d70ba605a424086cd0e65174e266894a84d7041c24e843704d615422e7c89707c6133c26683a108de11b400680490c9a044c0ef85cf094232d22e7c4cf09ba20ec8e080d71291154626784cd083f17742154101829a107426784cd02021774215826b802e09aa080c41d100a143c01a92010fce1c94080841f07c6153c2a8831109aa39b220fc5ad083e1072080c41d100a143c01a92010fce1c941f1810108ce153c2d6841f899613446234101820e10dc26581c1039213340808609083d112e26584d108191076083844b083a127421b84cf099a177421580170b9e34dc0a78cdd1cd9173e26685dd099e10ac00b815302a2337468e441d889610742168f1702a234ea20ec44b112e0e542a183c3100a143c01a92010fce1c943f7874d0ece1f9440687b10996133c2e781511a6a1104074841d1929173e69b8f03029e39b40a6889706fe337415e801719c2177ca3b441d83ca0e541f184c10dd64fdc0a884650a9e34d467a839b083a163c38285cf0ba64a8a225c897072a150c1e188050a1e00d490087ef0e821d9c3f2814d0dba132c26786eb099a134452f8a6114ba298c45c8d4d1aa2112c07080e901ce3c0c72093eb0bbe19cc30794768897) (ReplayFast.packedGroup 6 0x131c074841aa8e306ec22d53d1808a0e72049d1df012608fc0b5871ea72715bc1e851d98a4a010c3f29471239a4f42228cf33272611424b5c0b912d502060f591d880ab00e402a8080aaeb0d8431886f49147078403788a294bb115452e455980c255d22aac5590aaa141a4bdca1b00de25eaabac53f076955ce31b845e8bc317942f086f4aae318cc37a85e508c155be29a8222aadb07640ed8946aad7296c4cd806f168d17662ed85d90de955a618587072ab54bee08e8123018939b605c92fa9cd739b473581d4a6cb1c240f59364aacf18b43158506aacb1c5c18c847ea647079c99155638c3e119c32c55618c5e19aaaafc49d0bb955762ae9498aab7079c0379323a646035a8e2c13508ce4712983d3072a2d55462ab9550a8031c14a00555787aa0fdaaa8c55b247154562a686ff015e48bc39a8dd4a993163c05892f6a77b0ef403f46518dfe500441c883b110221b432886cf0b714d661879224986b17fc2a749c18c5e117a03dc2eb277901e603d800100f125d6a0b897493331c54272499183ce54524c4d35905cd107e21e841f086d26060f3837092eb316c19f8c3492d716649ab95510499257699180d49297163ca8a48ab8a9a52ea32bc30d0cad1f160de81c51c965224091940e8cab15dc1ec42c98d1222ac4cc82610d1219544e089bf059218243d4c6d70dc219ba164c689115626644b58655138225d434589910cee0ba418c83171302252c4c482690266082416487c10f8a1f343d48dd503620cc41a2895d137b18244dac4bd0d7d195634488ab1332098434488ab133225d44df85910caa26049ad89bd0d12184c35f849d097a2574a64854d12d5195634488ab1332555c4df894b0dfe25d42c8868b13220d5c33b955f2ab619544da861f08ce211441a955d03ca3cca32ac6890dfe252caaf89750b221a2c4c883570cee1e344de81e508d2558432a8988aac30a54a51d4a323f1556e34488ab133226fcaaf829512ea1644345899106ae19dc370955b12d61534ab0861f136a3b7e0a28d5523da3b5c76f55618dfe4022aafc4c32abb4d6c4de555b852a556631e831eaaaf1a244a58689062225aaaaac6130d7d267e30586be915722ac1b2826491571a244ba899f13821a2445595530dc226c6304854e933f267c344830d12d5267e38186890d1626441ab8677133e100c1fd89bd1362130c91285990fbe1f5c40488452672187c3108395136a35544c455538ab2155491c555190121eaa08dc049016d045608d80050229541629983bf0ac5532638294c895330d0c54c4b3595362d141a48b3496170d0c5854adbaa0a2b6a5b4c7050df631f2550cb6909462a82aa7c02d240101c601680709be300c46f8547b8e0251ea4acc1e112b14f0615b93c0a8bf1bfca2f54ab856a52aa951c63525454a36319928ca673166499c5549805e35da77ec63b1df93b5e29f8ed68bcf04fc2f347b783fe1eda9c3c133270d52d6a5a8f329987330c6665523aa46553caa48c66aa9f0c341888a4eaa9b1c0426d554ba3f60e2a1c0c3812401330e663846914e5135e26b8cc2aa930c2c53a5497a92e2a72aa3cc65187a0d0457c5497966e0d0459e489f8dfe227a9bcd37923d92d7e19394968b572d9c5af846713f514be29785aaaa8b0e946aa554382be5506983836a8a73015429c44978386125aa9fd201094e20bc3f4553d8a2a00d496085fcaa770c34545531783ba4c5aa9cc341187531c62328c70a607293c2328c5e9807300c17c8a54983304cc09a8c1898df31bc63b45b78e0a4c0c2db5537831e342a5b0cb3b16960c3c4f849f796c227fc23189f696c311a45b05317a62e545a7acc27f1eb154d60199210aa6714bc854c5190ac53d2e2b7857121813cf67a582291e793e964f98b3d05ea2cb27b1d0a91f4a08a47b150a9845a089c85455318a324b8aa97cb3d0bba2d4aa96cf7b2a5742241159138aa2b4c9c98bd3172a2954a60f9837aaa4f013c9115525969e11944f9552393e62d5c1878b3caa4300bc71f45398a720882a8fc02f2421547600683908caf153432b54c78e0a531aa8dcc530616296aa85d50b191554665a58b4908d227c2a83c03524214dce2b8808d26e6028a9fbd50727ed52d63829300a6531c1ca5a9328a7934f249ab544f83c60c3ca8b53f7a89e4fda32bc7030cae0dcaa8bc70706e531be637846714a54fae30f93eaaa2b1c1c2db5365a6ca48929a6c7052699544e0f5870909be48a4990551182a24132a87c60b0cd95436305866eaa1711a452d550995d211a44ed5507a89e078c0ee89e2aa0b54141a1834f159d54166258341160d540e081843aaa0319f40b484a3090153fe9e984bea9fb53f41a1834f15a553f6586834118a1388619e8e2125c153ee2ba83ed07b153e66a681af06611ade25986b6a9ef0d1c6134657a58e195aa7ac04f042553ce09381a6a9e306ec27254ed868a0d1c57054e98ece215aa3dc70328f5539605880af17414a061a89280a9c70d446255369a6d231a24abc343069e255a4acc1e303b22562614c67d185152be0f584dea95b4b845e140a58e02187c23180a4895f12bc35b539f84fe4e7c19d43a3809e0e8a67dc6fb19f5258e4b1834d069e25524b1c96306962612a51d1e723d92e9e2328ba6974b11a42338ba4a94303e421a54958752018aa49c1bb05c9522608e819ea8f7)))) (q (q (q (ReplayFast.packedGroup 6 0x10d4307812a925f1284497537b86321e32451c6ff0a9a228a2cbd3cd1dde165a480c92b12020d2494548d791ae128c252892a91af236424f88d690fb4cb49bd887cab5f049c30b55ad8c5e4b0a67cc025003e008c00c8cf8ab5716a41c2838701920fda360c0c90d8156a613f8366ab4f1574ac24bc5869e112256ac44915aa2f12ad2cb0d062227a20bec17d0135568e0ef84a11f7d4bb625281df25d92ca618082ef165153e618d94cf05cd518e1d593798c764de2a13c6d70bd5313e318941296171c2c3394ad1a84e2c2c568834f189d2c2e1a08b0a98eb13dca314c7194aa31c463a4f2d827e3cb2a2ac62f28a9523637486db0ce551f62ff86070a0d3a1e74391a29beb1c5c6fa53c394b20d1c51e49f786a230c22d5c9f70b554ed65a989f308d22d5a9d4c13f08b94e6e388947ca72714ec31783b8a723368401993a8a71313c413e5377890a12fa9b7c4bf090a10ea980c03900f910a61c283ab027e10a296ac5cd04f910a622e84290a0d49360198e1d8a1e149470e5231828a0ee2913c2411dad474619393c3047d46e601a92d49e5b18bc22e4f2183be128426e4f1b904606c42404f13ab36558213dc5cd053609ea77fd2d302293b4e31d923096272c4ca184e8b82aa51926e7c0431b9d390e28c92529c2b12340c04dcf844e46e26dbc395078510262048263080d35ce1208d80812f025c1f783da99ff122c32a4ac98b82159a1dac3eb07692ace05881dd06aa1324a8b94bb0fbe4ddc3ee886d0fbe20243ab870703ce4ff42c780b10a160f9c06a856f013a16148e89392808f011c122444995662b54a768ac8808f3c6c0238f2108923b8472144499ae638547458353864e1c82023c0471c29083e28c8448808f011c789820f1dfd011e2b8851319fe08dc1a98db71da636840238dcf1c853b4e6db85710a2633fc11b83531a92390c8f880478542039c2e6803506fa07ec3f287ef0fd61ebc3c48767008e2194135827d0a4e21bc08b85f90bf6059c19681d91da53c4e6b98573085e3c4a107cdcf1c861734077820f1b4235ca107c5710a260df411b81fb0fca477c3c48d73011a360410780330e3d373e2b8851306fa08dc0fd92271b9e35246db8eff006602346d080e90b961f9438f91df0f12083c6c04f2b84d243ea773c4cf26dd3b2e2f18292835b10f46b3843a81b3093c11040d381a606b406c46ab86b204cc3bf45f18be215f43554ec583860cea75ec0b12769120e26e939109053ac6113822b0cb13a4634587549cfb143c13842ab868e0aaa72dc717271138d610480af0b2214ac9a280d69c330c4c77e42798b9a0c9c13c46ef8dc61bbc36d8d512469381e30586709beb0c5c6dec6310ce5369e2c88705260250026b1c4fd0a060a449874cf99212009a45fc8bf004d2fce5f9933114e92fce181830f14392dee0ae81e3273514e6374853905c92c469d380029563144c287851523592a9e323921094c30c3477347b3951e0c2c63d479d89fa13dc2b045018a0213ec2b043699aaa3b5c77e43678c620b8a13bc28105bd09ce9c2819e848b2dec71a8aa719f208dc1af835306c20d745308e5b058a358c1398e7d1d8a381c5f98297286a0d9c1b4824504861e743d9827704f203b407585d50ba24872530cb7b1c6a29846d380e715620a5415e8ecb0b9a2dec71a82731d8a381ca468d62956329846d38b7b1c6a0d7c0df81c704e639f40cf8d63053a063c5584aa796222a9c9268e34954f2c4473e8a611b4e0d7c0df81c706c609cc5538d6296232c445bd8e3504e709cc73e4b7b9a923b146de8e7c9623396c1af836106c60d745bd8b8105e62c426f8c031031e029a6dec35f06c2363c77092271d623b2c6f88da6954f067c0c78aa69af7078c0f3894c9a7715c42c2480187164afc6fa427b8a4a0b141148553109e47343d78213001a09ea249d3a7071908e675e8493016e143c23b803524021f943f7874d0fd2216c8ef8ebd092611dc01a80b70a1e38646bd8f2b2862360411c94370b0a0d24748476183fa023438f44939d7a1d849888d3b005e200428c837d1c3235ec79581fd011a144c44587e50e3e124c9288dbc8ec33af4a7c8e191af6023479585131b4215c43b087e91b7a216c15f85851e5a1a94748476189260a54748818f02321d843a380a6aa4f045c681cd0300ed53e675e80331af53c1e0fd95269c8f4ea44454801899e1344021804510011ee6220942a892703a40738e4729be3c1a247c493091e10da155c2f104d219fc2f994f90f720aaaa7cc7bf0f9653e29dfc4a503be4efa914d4012452545aad0c62f08b1567e2018b46ab3b1704339559b8c1a1804283559983da0692acbc2b7067556565748a63021e2f4a9c4c31708fd2256189878c82ff05fc34a833a86e322543f08370a41318bc90452c7a58e194a5d0c25917410dbe9c4836eab27071424d55918d12126a346c68d0d22141aac7c421197d4bd628a92f4ab1b14c43198506ab17096476b5589884232b23fdc033079a1fec9005587801e0282ac2c7132ac1560e38a95609db31ec46f98ed8ab032084235557fa402530423543cd899213141e6557d885e35ba97ad20125ea10662e584c5098e1062253c4c50986129aabdc4c5098e172cabd8392894f1a8c253557ba5ea1062abcc81f0fe955de0a8846c9be713242638df2879b023c1e6441b898a) (ReplayFast.packedGroup 6 0x9e2377c6f10ddd476611391d88d6f1a2435b522983d648a2959c3152b514a6e38494ae9af707ac6bd4277827a09da61ac62b18692da63848b68818b006406247d3898a1f4a3bac7010ee93b261ac8ec89f7f077c7df528b89fe4dfa944c4a3251549be0ff93869de70d4477947c9898e1f22911c33f29d9478e0b89488a397031ca4a5031893a55527cec63113613d8630994dc9e0f128c9e74ec5806650da6a6c1ef270108ce1048dd5257608ca67cc5c10ac131162a685b8979b0e549d94bc58c1219c256ac0b12645289e0f1830b1169270e058890c9297079ca8b49378c1e0c6a49ac30d0a9a22d2497c1cb04a924b6a0683229257079c4a549258616556a48ec4a311e1246e38d921a92330b8416f89178db224560dd92369227078403781569223076493782ac921f168c12a490d8e064c8a480c54d1201242e45886710c620c6a484c1d91b8612943e892c5107a054c26d49038dc21b64ada833a8a9f006430486e12aa2153a480c1eb11ff163c45a48fd994a2ba42518c9a91f307ec2928c450f1123ce01a94c5240123ae384932291b30d3457e48d7897e107a466c4a50bb923162968f06918700bc5e548c186922f3245bc8b906d522d638394b89167078c98389c291631c4ca1d48498e164c32421c70b2a1d20969a2852a8f831c5c23f47bb86aa05a4a2c47238c620b9226dc6fb09b51c6633d86791085007e264801e8ad31c8c03b450583c6545a230c6e908c112568f19478882f0e5c20b922288fb4b74aa64389860a0c445f0438783d24b9a1c2c71908fd0ab61a4903082570cdc97081b9004b1b5c91b401f8b3250fa00cc47d004a00641c4801f086a10dc083812b0712007c41284372b5a049cad788252b5a0e141c493f1003e1414012828f086a15a42f682ad05d256cc51342ad918a0e141c4882508b606ec00f92c30db21394374838703960fdc46086e1092a04b430c95ad27e2212446688ff125a2f8448181e502de09a416587c70f8237943dd88f3055a0cfc4844849918a0e141c4882508b606ec00f92c30db21394374838703960fdc46084c90dc21254096861927e211a438088b5118622cc45b83590d0609a46a687c10f861eec42482ad0b320cfc48488b0918b0e141c4882508b606ec00f92c30db2139437088c50d7a24da462c01f071220941c2845b03764b0c36c84e5118a56b449a843527e210dc3c881070bda0e1c370849503861a6437b95af11ae23640ec833b120104ee176813a91ab0bfc2ee4825803e24ac412892511aa12eca0595ae91ab007c0128019071210d421b812b857e04aa412c01f104a56c44978467122d209600f88d5104a12ecad748d5a81a244a460c91d1236230245fc34f269d229e2038411017f02fc1fb48a588e653041c64825904a24d2221c6fd2645008e38385b8803f008c56a801e8047007c01184031215008e485849d080a0fe44978135097212dc256891911aa2454453956d1222243437c867d02d22294058844306aa0d6c48488ea803f243cad688f911fa009400f802300322f1445f48f9870a4b0c1c3838908b6070c370849b030633e425f8025003e008c00c88bf11f207641c292c30dd20e1c1c4845b03960fdc0e186e109360d64ad689171222243448c84c502d21bdc33e890b0806101448a88a7114a02c47644cf9896e009400f8023003222fcad68bc5922611a448b4ad5804a007c01180191226119445f493183c201bc71a482588ce2312221c4c5036e1e044258825088524ae495892f804a007c0118019117d24ae232890e91fb12e446a48f9870a0e249f888f891f707740b4819691e319f437e86ae91df18c4a0848e983921bd2473c63105c12396193827d239649aa465c175066d22be5e28ad4826f4d5409b48ad8866566223ec8ad01ba11f2456d29b08f922a613f82e105be1b84762447d88fa242a452c5910b1e23acad5890c8a03144c2c091fb111513ee385950c88fb0e141e185c108fa229467c850109f600649bd8204914b22b423e840507f20e141e18543115e2294a5d890c914b1c1c45488a50b1e078ca5c48af86ca4a2447248ad870a0f0c2e0891488fb0e141e185c108fa24c447388af115a242467c88f10a024acc4748717119601bc7b0820911fa0c5c31888eda92648da456c3850786170423e88ad1261239e12f8cf9115b23a438494af10821f84912830b119511f61c283c30a8623b423e825f04b233e447388ef0e0e48bc43987e1118a1b260f1830b2a2d11f64768387071222b4adc95690d8e1b2438386f9121224dc47788e7015e23149c6806f11f647047ce8f9b0f06058c23e892f125555a647688ad2b760d9445683850786170413288e72b5624740589569118956ee1c283c30a8624244778591015e239c2dc88710eae4e3446255b983c22312476c70511da52bca0084df19f2079412f88a491db1c141c283c30a86170441d886d0b7216442c795b907fa096447655b9881a56ac47554f58a5a53d2ac8c6e10d7124be1c383892b21236e0f480d48887110c24048d791ae24bc46d52f78dfe02c42c7854d25ed56de16b8222924707a42db491b88d2119449195ad12354d2e09a8465269523ee1c28389026604d447d93f1124956d60dc9236ab5f141427d8389086e56bc21a55b383de0dea484c257121124be4978936ab63009400c8389086e)) (q (ReplayFast.packedGroup 6 0x361c3f387252ab2154a6cccddd2ace0ae46cc802d01d20e0c14a82051c72004ca258d591c7a063c0228dcb1bf936566b08ddd2ace0a5437281c91b2a0cf46d293110a320814ad58013002e512ca678ee91b9a3c446c68e291a8e3b3c1bf804501d2063c6e5c7610e863b126d2c6e503920cf46ca8d611b9611dc018818f1c0a02dc6d28f111c52351c767838301d207f4046949b262a361a702cddd09aa38a476794ef1e71372e37281c9067a35846c68da5852a146c3794d959ac23a8c28d82950dca072419e86f29ac33774ab384cf099a3694a538d9508ee0aa46b084cd099e3774ab38da5294e365423b82a91d12172c1c180b70a1a0f8c70281fd1b961e243f28e811b423a7a6e5c5711d3d369615c8e33055236626cac2950a323774102801328964c44ab395ab1b2a0aa47448d251d023584741838301d2145402292010fca1d847024d95852a377498895672b5636946d5851524021fa442d8dcb0a2a1a9469d8d949bbb46dc14a8ddd1cf639641548d9d24aa11da747d5b1040937768db82b91c5a177c14a86eb039e377408d820705ca3a3c1464ddda36e0ae471682951bba3a3e37281c90679377628b86f3a83e533a15cd1b7052a1bcc14f829d1bba0ae49318d9c9bbb3734ada8cf685730ae428b866704ce073c375831f06460b9c13092ae857301ec11c843305711bce8db82952b5e0a8472c8ea309aa349401686f3016e046c1158043244201dc3a087ef1b0e3a02379c51b0cce0814009944b1d06146c102801300f608e42168e890de61b9436e8e8f28460c8c6ee8257287e08824a4c94d1292118c4a753b780264edaadace431cf556be8db8e591b4a390c23b51b7ab5e498c8db8299052e36928dbc295236e146410280172b5e1b940e4833d299e498c71982a31b3156be14a91b72b5e0a9c15292551b4956c60098220ab5f46dc14a92551b9a0a8c75151b788ee0a9c15191b702363a8a8dbc2e90dd6073c10382e50dba07043399237236d56b63078204a57b0a8495e55abab5600d40178d0eab5736ac0168d2aa897133c268944aab53054cacdc03528eb51d43f1544b8a660ee2739c0dd1ce5508e22094d92896508aaccc26301055636307866e96772cec18282ff14992cee4f88301167513060e981cf0382072426055698a6a158a64ccca5193229a2ab3ce4319ed521e1f19486aab706448dc55518cce2b2254fc49f153d550e2878eff806a3bfaa6cc4412419534e26784d10a660eec1d853c78bf613c48ed529b804210aa910cd2502a23a3a65ecea3286638ca64cc46519311aee8f8803528e91a0e00b841e898339ac69b814f1b710db60a881531a39068e8ec8d8680f71274a6c807b093a132c0e081c9099a554465e81a3020e2a0c23281e5026a0db40ad876d10723ccc66082612536559a1b6c4cd00f6554454186bb2a861b74174830108fe559a03dc49d099607040e4807b18760db40d2955a86db0724942407b89961aec5ee807b098226a203dc4cb099a32fc34184d1195e133c65b81cf0dd6098c12c825f198e2e646318b530b1e02e419f870705fe01ec1b68c110fae48fc3e5824d278e4882260c4cb09a232bc05884cd197e05bc1ab86bb17ba133c65b84c129a609846318b53067e079c17f836b0fbe06dc09a8a70a9a7033422546bb893a07040e486bb29a6556a5f9cbf318ce293c1848bc8aacf318424f8c68aac32d6424f8b5095072a0c537555b89961334aa9d551199632fc2518af6aaa3554457e849f15e9554625084a51989550e26584cd17b72f6c5f1549b8086011444b4bed97da2fba4ebc5cb0b9a3ad4a6f8e38922b526c4eb834313b1240e1898903273e0b8c36b8914aa1f1c5c48a8366a4270054909550d9dae35529f7c46527dd53b62e685110d4a15c42fd887523a3477c3d791d0892b50ac1168494a9bb1454351872d072550eea1d813f08b5506e28b86671a612f6e5ed8bdc97db2ae42518bec8e8b1f7443686f90b224794a0d87450b7153163a19436a97b18bc3374f0782d23c1aa5cd5610dae33d2a57c7050b7152569f281cb29130f7c1fb547d815e4ba2752c42108b51d162be859103d202bc38284c306b61f7c3eb883d0eae48fca0084dd01ae0354933824d0d3a00ac115808d0a4a2114321874480bf04cc09a8ea480b7017c02d54598ab6155c283535990821f849ac490b8aba242aa1fc207252614d408d4a438f9e1f0c52140c7818e009a042c42127a612cc042448382d2077c24152e983d24ba2a1dc4591aaa18cc147541d8002003408b4d059a0a0e7aa07c5350a66018c013540b895a13940dd93d2a7ff035c06a80450056023c03b94bd014d3a9675294f4a79f00b4a0e4019803251f2789c0191e254f1600c959a8d1b006434653b380325632139c01904e54e1600c93848f8b00643e25387803255429bfc0192aa54d1600c9566a5f7006497d534380324d0a2aac0190aa9201600c8804a61b0064a07530780324ffa93ec01924f9167600c859ca52f006494b525f8032497a920c019248148e600c9238a37b00648de51bf803246fa013c019004d141e00c8506a5cf0d1c9e245e58efa2f82243c5e5090e10aa96ec4a5296d4b0e289838ea577078caa14a5d94ba522a1c6c033071923a60e388e8a51713e4945491d869e2472480c30d1201008e2c88022915f0d944574279853e) (ReplayFast.packedGroup 6 0x1c52f44cd800e1782265c0070bb111de00395748897001c6a84441800e19d21f1c0070bc50e5e00393dc81fb001c07e436f800e4daa1b6c00724550ae6003889284bb001c9494239800e49620eac00724bd074e00391e8839f001c90f41c9800e477207ac00701e9070600386f48237001c0ea40e583ba0d041b792ac8153001c2f080a8816f4d143374005801e0014051407b81ca061408c40498a1e4802003c00704ba012415c81d3039e07040e4836d077a0f0476d80b707c6143c03d8f0308ee4b446f587e50fce4734392844102361354735822924fe0bf4a7a407b86da012400383c1016e33f412e8065057201ec11c84cb099e1334209842d085e537c7918db91c8a00d46f583970b9a1f943f787eb2a0e1ebc3b388650c921f4c70b886f27d204cc0ec8cdb2416057a220c107272d0e5e12e807b047210b4a6f8f23132a39121b6d2fd0091001e0248e73016e001c1b6844104ba012403d823908ee37ac3f787eb0fce1d9c4328725072e112c216811b09aa37a4734444b84ba11dc01a8cf7016e143c15c84d11e22537c72980e7022e0464233844a89a3097428782b90c8e541c2e2843b04ba00d415c84cf099a537c21580e10232112e0c78cbc872f01ec11c8d71085a537c6c694411ab1001e0038d6b13760122003c397009226ec05b889704ba143c01992010fce1c946f48e630fd62194003804905721b7437584d50cd63ba4323944117c20ac471e439789a201241e084cb19750db626584cf28a60ae42678bd900921b74375860f1ce619aa12ec25d1d710bde9a4954c84bb0bdc36e84cb099e1bac1cb92770cde112c1b686dd05ee1bac26784cb072e49dc33580490cde112c18a92f91bc6398404184d1293e3aa42668c9518162d2422082091d6a2e44215825d0bf313fc27c856286db0ba403d84cf0bba0db2225c2b908950e5e3be82f70092019415c86dd0996133c37584d1072e2f946698a7908ce3364337866b11620c64174854319ae2d6c635870703c60dcc3ed879504690e5e3be82f71d9e275c02482b90dba132c37584cd09a20f041de80b70cd63aa4286864712660e5c675856b078e0f64757439786fe17e443a887b0f1220841cb846a8efb0bdc02486dd0dd61df41e0866a8efb01241e082f71d9e275c15c84cf09a202dc28686470bf221dc39294870efa4fbc53d477d85ee3b3c05b86470092132c267877d01ba51223bec04900ca01ec05892e88dcb14b43c442f78092135475c8e5f0996133c17b92770dca02dc08d82290b551b961e0804885ef183c03d8239085a3ad402482b90dba133c37584d112722f843398e791d52110450f83c105ed139e2eb827c898305a4ad1447b89f21582225c2f714350db618c8c5508ca293217bc2b90996133c5e8846517a5012623d844b00920bdc73d807b0472074c0e781c1039210bca6f8d9d1c5a39ac72f836d132911ee22582f700920ae436e86eb0cde130423d8be08983112c02482f7099e132c0e481d3039e070473582b90efa11ee73d82b908760ad473b8e2d1cb253b470042f78dd6112c36e80490cde073c0e082f705ca130217bc44b00920bdc23d85190dd61b7433785c1255d11ee37586dd0cde02dc23b822d08f6053c4ff42f78092112c0e786dd03821bac3378d3705ee52a2260d23711190bde68482b90092351c3258be10382072415a8d0f033e34940a9818f13cd012603d8239085a112c21980491a3a343c6958d35103a34da024c07b047210ccad5842d08960ae40e981cf038207240248e691cbe39ac6ce836d01d251d2024c07b047210ccad5844b038210b415c86e50dba07240248db51d6a3c0c0a782f71b9e33545f48d71246e3a240cf818f13aa276430786132b2e0c34a7e42f780f608e421687410fde553c2898f0e8093012405b807b047210ccad5844b05720bdc021822709ce36e426080e92a4d139e15c8dcf0e6e1cf43d8876329b23014a698dae85ef112c03d8239086656ac17b84cf09a22694413881d0e6e1d046c887b10fde4ad49008daf09ce1104a1449a5857236e426080e90722144c78f482780f608e421982f70572133c2688155103a364495a8daf1d1611044138a1f0c1e29fa413c6dd099e070418694d0903b0ae407495a885ef01ec11c8433057236ac75c814f180a1d743af880d0e7220746e782f724f6040449c82b71c71012603d8239085a112c15c8543009211dc67b88271d72397cad58d2b1d6a054c60282292936340a413c04900f608e421681d3039e07040e488272936361c11587ef23b21d049e78e6a904f00d415c8d1d1a6a34dc6f494e91809112e0e78d610dca1b740e486eb134a19ac15e811b19ba081c00b8827067653e412f82610895209e37281c9104d26960e78d610dca07243758da5057a046c66e831f040e005c41382e6932b145495e4957932a255c4d24d619ac20af46d2d56700f608e437286dd099607040e484cd033e36926b0c5192ace01ec11c86e50dba132c0e081c9099a08140098017033e0cf46b086671b4b1ae425f4d619ac2366699a825b255d35860e784cf0dd613346b0831f05ce3656a53843a9ac3073c37594cf29ad345e3528bca85730ae403d82391ac2345c21694df1ca5345e6b08ddd057236547298e411c66135428d8d171b3202dc08d8e390dd6073c10382e704560f8c6ee82950a1e))) (q (q (ReplayFast.packedGroup 6 0x54945a9506d88ee0c6a2ddc2fb142913462dd84d0a0331c543354d4786160bcc51d4b6b8e2a10325a0d019031e41b2530cd47180d27f659b8b3d06862d623d9c7b313fa2dac5a047b394c21eca9e7ca8b05f230729e4c4fd09ee158a9dfd51b168d4e763529372a72f1b8436b866aa6ff1ba437185eb10092f460c78bd088f713fc23d518d9c2e08e27d2d18d1f4931665a38c8b0a9a32225b5c30f16d52d8662c8b60a6d72be42a68afaa6b31014a2953498c724d0a99ec947135a119c4d35299802e4a6298ac43d087612b42155305a51e551c2a6949688f311e45f051d38dfa2b52004c50f0011377e44191d31bbd00260049200a5f306ec0cf44838942120a978c29f29d91eee0ee87ba903b00d440e407b806201ea95ec03329dd4a2e281928a881f00ec2074db98dfe36e2348c5a10d2105362ef814ca55b0c5ca8742b38566506a09fc13f28a90976103825c91f3142c47c477588d21dd2400c5151001391e0178e46803f0d6c00f47bb898a1eea2d9c6ff0b6514062b88500812707f404952978dfe4c12949d4631aa917c637f85f09dbf18ec76f4e79970e2cf41048c009cd30c849098039253e39a473c528982f20cf2940d0bd227615c42c050d9a2be43648c8918f29da445a93dd49d294d497e6c7843aa41f10ec21e84b5085536466c88bcea31b483c8c6525985de2cb26c8cc8d19162b8c52d8c8503b23642921c30b143548ae63484a515b12cfe8de82e294a7294c59f52238e3e515a910ca4d021e2b5a90fc30f153531de186830b1421294e529830b062231da59fcb3f16ce0c3c4fd520b96762c7a8f4c4bf091210ea2bfd1fb0afd47769db843aa38f133422e4dfd9bfa29d28dbc0ff02353c7e18589151e3d463652782f314612fa62e688c4966b2fa41024a99966a2a62603cc0714b13c7e1858f1f1495351e6a38a00966b2cd41a7834116712a665528a9915354286142833685130a249705095869a0d2c5834bbb8dee17cc32948c191822eea4fbd22313ed41f68df845ca03707b425a81a48bcf16742f34f3983ca293a795d37f0cce4aa270bce1708793c8e55a8bc7069e2f5278fc3411c09397e72f8a5a9a3b34740e046bd8e1a1af2788c09907b53c3e43a82209e074dbc21e4ee983ba0dca773c68903813b6e18593649d9f1b8c35e45818a26552c2c04ecb840e087c12ec23704b93ad61d98eb49d7333840928ea29d6b3b5ca0283b09d5f54347694c5998b229341868a66993f327c8b14ea9a782444264fcf870456424a4ddd08b04563df2144c28705120c6a47ec8fd13762bbc2508c9e9d47070c04d91bc9d3f0cf40bc8a1f25c1301e5a282f9180d3a2e9818c629d13283c1048a34980b0db46024e87841239b2268c4d12ae6141a740c3891d020bfc1838a569d033a045f04e838a0e340e31b8d029d030c441868a189cf70d7c08d401980321ae273cc2e505ce0ac41914e7789fa0ee2735c22b20f939a68de83209cc70c441858ade9cc30eb40134c5986220c2c62c4e5f88ca320a72cc04500864252729cbdd193a2f22462c37f1189294ea9d8a529c8b2f8450e846917b939065a99513167938f631d814505ca0ac47694e39a30645948308995222538ce84e8f93045645fa716cc87191a2b8c2528c87269e314a714c9f316a62d5c4998b3c9c2f121c21d4e05922a27a2700c62f028d37f653b8a41055628c26f5cc5326ca321a4b3c31105fa259a6f1c63905cd357624c89e08bcf15e428344299aba10a42f34ddd8d261a3ca2c4dcf889648d26e6ca0f174a2ea26e5c6ff0cb136e638086f719dd0cee19d868f19f936d626584cd087536be37486db0cdd34962999572839f0d7c0e081cf1a4936ae37681cd08bd369609080269b3b1b842bc86389b23043c9404d8da036192480f4d71899649a26b5c875043935860f681a09ab327cc54e810f164135469448b50908718c418a88429a8f0bd45994d3784ba088a69ac2d7038134ae0d4943a9a4b1a3c2834d1d9dce18dc2834d0f894a2ada684d1912282445c8c6827b2141340e1d58540892b192424a4cfd8d26141a67bd3f31d0d26de7f786471fe518e631c86350a0d25264db8948946718845194ceb8b4e168c9e2922c99b315dc0e04cbd8cbe19940e04cbb997a055465d4cd599aa33648c0864b22e53366324864f22ed335e1f59242950f2a1c08c4cd5a27a44e4323913484f71924286827a99a714f4adb4cbd9eaa054c7c64cbb829e417264acf7b2a2244d2635c60b18ab1c2c35c4c0b8dc21b5c33641038bd2040c94b4c05828e046a5f4c017143d2f9607b8026820b07140e581048abf533c146813d0abd2f4e04d802697a300c43b2874b25e1157e39182e50a62157a5adc295051d2b9e8df845a94f755e42354a79903e11aa52fd3c5016d287e1f1828e93af1b7c376866e8b7b16f499e44998d1a12624ddc4a5093e2b9a3e4c2090f9126960bc802692734f249e64933a6b23aaa481c2ef1e551a461e986912b260fda44bc27f1205224e93e8877818a095243ac05d00b2046a423c50d238d209ea02813d085520861508e16903b21bc4238d768fa746fc0928ce08efb19fc1a493be8deb077418081aa8dd707bc96546dd82364e140e446758c5e19ca2f1c3bd08bd016e05881e9238221b49b694ae800f001c02d45e1800e4e722ecc0071d9513460039570899f) (ReplayFast.packedGroup 6 0x3a8e0e582011d4535166908d450d4a3502577caef1e453b2e0198ebe9b1f15c475f4d03a3f648025d6c1cb1d452b6e55182fd152d19569ed949d0ca92a7e942949d1e212a0614f82a92081296637085408b7707a40ef893a85e30bc4a1d85ba9387129454f460595022a342318a928bb329ac99c8a0888a7319c6318469149d073e2ec85c1039e096c30284528bb316b456d85c1039e096c30294ed04c21764131927707fe5344a4d8c8b133655ac4e146058e26523493984771d9517660e785c1078615de12d8ed688ab10ec22a94fe875b0a4c6c793a8839f0eb40e787130b82523493984770ce209842bb43ad839e17042d68fc1075a567c38985c10ce618bc9ee41cf84c2548c0e74581896e55520e7c1cf0b82100c2d683ad168d073e0e7845384c2548a0e7c5c10b5a073c7e09519075b299ca7c950f07161fa442d91ff1f06423c1159156839f096c2d681cf06d2471a0e7c5c104c2096c2d681cf075a14248a78e2914ce53e479e952d0716391401987ef0fd21d3442d943723fe0d2c73c908e875b073c2e082610b5a49447148a6729f23cf4a96950f071602343f787e90e9a216c6f891ff20a5073e10185810b8216fc14a92811a060f0c1d685c304c216b41008adb175a073c0908127056a009ca3994f714b248e495441cf88760b042128453039e17622c0c5c10b7e4a0468186150c0a184c2c052818b5a471ea298ada8b0309842d685070b022b6a7c0c8e705d5301e44c8c069c0b349428393b3238d0bc617885ba8aff144c2bf920095bf108c21d45778c1e0bae2bb82eb285d1606940856b2782498c8da858114ee29041a18a4e95b745047c0914d0a02430a52ccadb122a11a456f4915922a381452c834114954a06940912c975b09146ff8e750a02346a56fd4fd15bd16065d6858127f1351e21084532891301e256869694c3301c6a38a608ab30bec51843b38ab20ecaaa7c0fb051d553625b86beaa97184c5f9553b8dc218ac2f35527875a018a926c22b211d452e2258506969718e417243b39dfa0ec41d9853b05c92cae2d48b4a93e32cac4f84c0d85f20c44606508d85fa2cb27e0cf81211a452c7f79141045649325a5c0c904a92cae59582fd16953eee9af85069e7b3eec79e822d044e3f02a92c2f9182953fe21d843d08a653faa85d50b190d548603789a894cf26ec8a1491788b2245c22d4a2f945e0bec533551b8c720b82a88d30f200d543e287851322ad3d4e01780351ea554360c78114aa0735542c354f9a18e3d9c115907a9f773fcc7a0822b1f7513ee63586e109f553de896913d1ef63354a9090faa4b701bc0f092f694f31fac3238a789b4b0bec51a45fd99e2119c67145f78bfa13ac2fb4bada4b63df2598c1291b4926de4db8ff69653127ca0192e9106a06c441192f285e32ca44ff82f113d92ca61848b3085d72ca417545778aee2eb450c82f314292eb618582f9175953d643a93349ac74cd400e8d628b0f1e6c2c389c0a87f47048dd4a1ba87e0e245338307143553be8f6879b08b2116c29e8586a93318c4a4c54ed86d2087476b821f028655ca9a6c591269950fea1f8b4aa9d303ec1485475851e06a4796545fa82a06a40bf41f383e61c5c91b543b87120c1ca1d4c51868a0d44628436d814a317a0d6c4d506da03740d64c05831e3012a0bc43b090a10f294ad51706e6517c6764e69a9ee31a26cec33f069a3102685cddd25c12b7e56f8c2f069231fa4d2d469134a0cda577caef18b60d4456b41ad89aa4a7c0d68321064639a471e82bb04061ba46ce9299242639ea0d6c03900fa014494f808309aa39cc916939704aa09942e1890b080611dc15d81ac980b00c4685436d86c20c8406e86ed06c6020c4588264835b39cc06e8083272e48b41de9299242606b413283fb0b8656149548db50912483c0fc8c0506da032a0d6c0dd04b6103406486c1252a06b263ccc8d18a60d3c5714c2b988231a41a08afc95df0d341a58aee980b10eca3a84bf23d230125eacc2b068e31e24bad41712ea2f52675cceb04a9538661e8c650686333aa6fcc6318760d0c66554d7a97629aaa69c0c5121d00de01b819d03361782a68cc5f149e119c63354a9826a1eeaa4fc66b099a516294ac4fd252a243aa4dccb11956119c53548d991b22f2455b834f17c5521e4a389a908ca269a46cc8d918d20d4456c48d98696236256fd4fd15bd2946528846314ad4be60e192f8891310f4244843a980b108460254758c1e10f2966c6e91b392c6627a92cc8b772f842dd8be116320bf44f551b785224ccc26740fb81f646daa31c2f9184536f668192388dbb0b5436e49ef8e2a36f2175c9ed05d627ba336c6ed0dbe19b2a2ac17728a9515e0878fbe8b770c442dd5455896a3582a1fcb1f061227c2594c30516515016a02943ea897148c2e68750a89333641ec543f943a0c2c5e44deb9cbe37aa73dc43b087a06b424294e082f70d848de817b023605c425f428da366177c07fc0ff01f639ec1464489891210aaa1dc2ed14712cc61c482ef1661507e5398cb908ce3332516c70715a915de18282ff05da28b22bac5750aee08e43ce541ba63e146c3385405860a0bfc5274ee78e223b9a66cc57519b10576087815ca48707b4965520ba4162cec9218bc6a6630c3c9984d3788ee34da9f7cb9508ca2e6272fce5f190d03de07b9502a7bb)) (q (ReplayFast.packedGroup 6 0x5426a028b3d13e60c045905427a70e3152a05c571047d3e067c08bf293af183c4eb404d806601328f9c25f03593ce679c8c6303c629c279cc1eb1e71468630986b69d9f1b6c7674f138ab63c4a1dac53307760ed28b8c4ad0842502c27286e123e538ee1508e3a98a3292c628833685af0b5c10f4aedaa122bb2735ce6b21a53d968b98f6523452e9676b8ba4834b1084aa941238db2509a08ec1ed034a047409191a09f6b4b341734b41a2e23ed45a05171a0ba3ff40c89170aa9f15bc87a5421807a09c2638c26318e14c36a7482e6a537063c80551fb811e02348744a59977a29628d2d34f17914686986819a977b1b6c37186b895af1a2c38786b895972ef456b834b15954656021838ea21f010c7bd50ef858a2c9a84cc57121e909ee89b910f213245f413d91789a6b094469a40fb81f643ba8c6c2a1230144865589121232e14448ca51218a1614348cc4c25a242419256bcc2515ad44861549198a1eb14442c291fb23e1343e5f18d0f17b943beaa79333051532866508b489e23123478845738ae646027c7d1791f1e08ac84c50278a9e315273bc01b1ced308e5ab8e4118462d4a735ce6b1ed11cb628a872c96bf43d48139077235a449c0188b5ea12f199c8c64c1f8c9e468260dcc1f1586128c60d4ea38a1a3a8a820ccc9252e32ba650cca30a9a32827b2d0ef234a4bc48904f0ba2e63e34115909697d3039c5f44ea38c8e17d2591c5af1e15242e58e934f164500de01b92de8aef15dc130890b064539a68b391070542415a6cecd9d1cd1351e37d84de9467187c519449189220f6a52cc6b914b241025f7cbef200115de2e083fb0b8616fc13082bb0876510c0d68db5078615dc75194171a8e4a6c1ed4ea384c20ac41018ea306423d9445853e7a1b602348054ea3a59a3a8a212c021084a41f2695cd551a5534fe1b081c11c2e04f469f4a1f8a1e0e2a145c28b143d40b681782a121093ef614f82a920592fbe7a1822b1f792fae5f5846517dd22e645c89d8a62712944d752fb8c622d9a301c60328b1086e10d930693cf278c9f389e6887312fc21c454183821504346501b979202045ee4a5fa68a19cc2ab8a5e820b095408288769dcf2c6c592834316393ae60bb901a8c6f18dc97d4e8389a64c4a682c7150ce933de1ae8ee6882f0e0c20b405b8b1e016a09bc705026d157e2ef855e966b072c75c442989f210a252ec37f1a090ede52e83b68d1f508459a42898d1e0a2200cc70b003116361748cf68b17162c2c687888847108c741553b90ca17da31cc2830c720b9493e892e95b72b6c4e852ff8386072c97f4287a9c606540c98fae850b0a1c1424bb7811a50dc5db823caa734e140d254f1824a047c01354e3a09a44dc0c88fe8a94307c41394b67975a0b8a597cb67165e0bf44fd547f8e0a120a2ddc1e50b7550be1d286c08c6b13fc31a930ea8132f8c5e48343177d2f0e36c8bc2a6d3103463bc3bb07ed2e2663b8b88a11b4234a0451558db253c28a8c3c307f20ee28a4d1552292191c8a852fb87561162924c4b9034d449692492b504a93b4e9b48ad89417163c2c88a0a9d6b05cc04d4ae595d22b9423289da9b9b005c5d3d47709fe51fa145c35f051512ae41884aa974b3b4c75a4a11886a449421541158ece0452231cdcd174a118c50847758bca0d1c3ba8b06974b37345d28ba6a24b528421e50738026492a823d2fb278531460e283f6941b28348bb9073053a4492586c1ef04e50d1e6288b0d068e2b4a583cb07068a538a620cc41285d283650682a905424432506d047053e4172155cc3b0556332a231c46308d22832a7fc35d1dce12cc94e53a7a74e361aa7ec43d29f310d407c9274904f13fca538826977b2ef45e38341156953de25e81a6a87752ac93a80f305cd4f0e0e281bd033d0fce1f983c29b7b06a421d4d3f81ee0b9a525d49d28e60f7a474c2d105a636f4474811a93ef0e542e948c187f234fa457d3c3067e0d3452544499182112445789f6918322bc4608448a85f2bf41a38acca7f3087480392b69f770cdc0e18fbaa7672a4c25289e698830d441a28c409d473a8c17349f9940227e424f89faa62736e437d870519e5031e06180c6a4f72f2456c8345184d3e9e9358fd295970cfc5654c2388c62d3a5fdd27b23cd101e2059313080d15462c8858f162d06762a88fa6833706740cd811a958b2b14611834917f54ea661f8afb0692334297fc09b237d018e1dd8062a04302347234e2d94ae2a4c1a789e697a70ea41f983eb17a536f608d833529d134760c7902098971b8c6de4c1d965609925fec87704c9255e48a8a9900de255a5eacba904c928665ea834d067e312a50bca1714520d0c50c4bf18a9a16d25e0c3fd15e1224e2a6922e8b6715342d94285850a224a5c2d2ff03592ce65c28b3904122ff2583cb07068e2b3a55ccbef15720d245e04bc38dc21ba43768d1c81ff03fc1474ba996561e6c3604851983a2ea44288dd495772aec5f88349178531e663c8e2ca5530c344f3528198c654e457b449b8d1a126a8e3c64b0c9e40a28a7c5710ade433a846d08d054e0a6c821508da0c60a6488a5041a4721ae27ddd473066e0714a07436f86de3eea7e0cb57211a27ca065c5df11cd007600e80cb01f50bbe5978b2305de27ea7d3c3ef02353c5e78b915b0d4e454a7b2c62d2a753c8e7d382291ec9) (q (ReplayFast.packedGroup 6 0x188436a494383b2076c0ee894295372a6c5a28b2506962a92143c28729c63fc40c7905090875424a9188431f4930ae12b8b8c87670ecc6aa46f583c60d2caa086f4977f035c90a94ae970718342ad867096f72dec38386fd199d2dee63286f918d12db6939948d0af12d0e01892010fde1d9c026800f02252c2e83390790a2640fc7dc8b0b20c52cce28c956896231d440498679243909c6287827096172c2c8e44a17808a5114a1548af915e285a566c78d08212a8e0ff946a85c34ad4170414182820b7a549d2af0f3a546a51dd21f1545280651d8a0116660bf45b64a3b9476518c5494a3b86220bec51d4ab7a26a43ec8449133284644ba51ecf17227a44dc351913a8f1708ac3c58dd08d0351ec1308db884eb1a0413a93aa93ff4ae4a1949eda34a2f724c7d56116a5215e6468c53069a2f3a2d9d10f21110f8e94d906486db3fec80290011fae512c7e440ff87c603fa19fc33f06160c44617433f94920c3451e4283850618d216bc00b007a08f4120822085a71b8436c825d05ad0a2e36c82d30515053e0a78c2b0c260cfa06ac5b306da0d0406a436d9482215c2d9833f029e30ac4c783210c160db41a090271865267e1048b82931f525c19f8857062a4a3c06a89ed131e4a040a785811855263e2d98341133e215c174846913fe263c131954712020ff461b49ff80de2dec0c98c9c93db16cc06a83411865215e19f814f1856184c42b499f8e06035242bc5b301aa0d04619814f18561afc24e8857251e267c4c79497184e0c3c38185b303b201bc1b987df107a1d5c4f6954704b620ac5c149eda4b6499461b83f91875267e131825910ae4c14a4b9547251e309c18787030b6607645c183730fb61f5c3e18881247e2d0cab191f506d230e242bc5b3067e053c615836d068230cc30ec60b284e381a2d9c14f185616cc57d833f0c16409c57145b395b216cc4ad89dd029e30ac499939515ed16ce56c833f029e30ac30e85b30b022bda30ecad910ae053c615833f292e187427d4857829e30ac19f860b133e53dc703849d20320ba42ee92808f7324944ee461d95b203342a182e9067e053c61587b92a8e52ec578861d250210449c385b28f732b64174814f18563cac94789dd0e0601bc56a893315e2187457b475b95e218761fc8ae28b674a3c2ccc93313b90cfe93d8599159a0cfc55b459986820d2c5df40d5829e30ac56c836d251e309c1a28bc90b0203521b6cad9184e0d145e4814f185631ac629814f0a9e30aa06acad9184e4a042d9949704c6265c38083451792077c12d8b87015e314c1fd8c5d0b3203540ca84dd106a20ec91f91c10a56035c1038e79044e08ac71e836c81ab02bc06a91c110763aac52745b3aa8e4a0431e8905184e241c0a78c2b292e4c143ad85ed149e114ca918eab0b6620e441a85111102208c35f8dcb093a187430d92050ade4cdc2598c608eb718f498292810c7a293ca918e60829f374c66f8ad8811749cca468d36811347c4153953b0fd501d65d692cd05c901c67b580cd011241fc021807121ae00bc04590e70a4a08ac28780750e6e1d048e688571ba2154c161863d063e0bc4860408b80e2435c86780cd24aa3f3481d818f21d2144c58892d680e3022483f80710576430415a90b5058a089c15f90eb21c6055432589ed11ce27fa038c295207601c486082bd056243ac85a80e721c622843b187eb2a92435a038d03b011241fc06680710e7a1d8c0a782951f9a54348674089a19e435c0178fcd0112430404582950eb6439c3dc903b031e44aa3dcc29524c60ad487590b50c9238fa3adc08b0402080c04482630a6a15843ad903b056a4bec12c90068eb7022486090d7019a053c12c933521d200f4961408b8116439c92580132251022e04490c1045a022c81d814f054627aa045c089218208b486b850f019a494427a825928420882044cfcd21ae03347078e0d05d243a4289911d04b2439c76b8d8721be391c3f287ef008a148c044808b0f621d341c783a1000604d40c68195031e1d6c872903b0f7210bc870512ba076053caa1512984b24cd27b5c0dd1ed5447613182590a6a088400985192496311c9575115839e159a3ccc7991b0142ee88287e8a0e741cc99a4fe78a2647227bcd11d1fce44a47bc802b2256144c44587e9217644523ffc5330ffd09c6138800b1c8d42ee88290baa81f054477f5129a25639cc894850b222a447485d8fe725db00cc8e4d1050fd23682882c08d23921d1c42d9431014e0d2469d4b1d8ae215bc8754a9b95360d441a78b1c95372a541a68a9aa0ab19fc1a492ec961700d40198fb8886356440c18431229a45047f792bd218511762b88bca886326d4a0784bb097a4dd48d881a7161610c422e945295032a048829054ab270fac1e155919e9256cc4da860917e53d2625e95549cc33aac2348f48884b196c2128e609af735ec1b954f78db25642a07d4f7097a53cc92a5387a70e31aa8a5c6b50d66132c8a54171838a05c4a074cb5898e131465a48e9a86e218469d45558aaa4e5a07fc8e901fd0b3e27c84f5059d01fe06e803900fd4c361cb930c9c0311dc7004a878b9a039c543558586160dca92bc1e308ce187c1879256a6170c5c1b4447d8e0a4c2c94b415b88d2079423e815aaaf30eeca455575862e06b2ab8c60f2a45559e17085df0a0d55661ae83611119) (ReplayFast.packedGroup 6 0x444c0c78fe494970c9c87b48e591ca064c0c8900091cb34748bc488980622222462c5190a66475a444c02d006a3d12437c25504c91ed60f7819e8ecb369c4e9472d8d56222478c46459ef23e548b3917701ce164e0a8959a86db144428a916484d707748fb407b8d4a14449e3401f803e164c03d8ff906fa0ac48018005057a0f9c739836d0fca47c203dc593003e019400282b1052a00c432285cd00f645948ba8e73154e45fa03dc0050562019400f85930c8a00c401c826b219a43441be8da10fca1fac432807a84d7173400280e70a2247cc396808d0ae20014018826a8e5b0014018837d1b421f94372c761007a037498046458062441c88990b11b424af439090990fca1fbc0c48dc323be1d343e88d8128b61d5c8dd4593803e001415882950b261444352864525e21b94018818f11d11b9614a8fd91fbe54f43238e731fc5191635286e51f9619147e246e58d4a1444018818f150e42cc33dce0709e243d22c9c01f000a0ac42c990b921b63f440c7881c8b27007c00282b1052a164c8058fe501ce0c9c96a8d6d0f69164e0c7808d00fa446c08cc515009901f60c7803101ce173419392610231007e00f82b1149600e400282bd052a3de40ff80e700fa164c87c902b064e00c40c781190eba477c3d7938924f1164e073859321ba3f4c01a8da1031e34b22c9c0e707ba362480680350b2604640c18193035a409406e837524264a6470a85e08b27144c96943dd81ce00c40c79435275e046203ed00522ce460c86a80311b4202341be87e50fde1c7c3a6803d26a2516a00fc00505620af414a80dd003e01f47bc81ff01ce0f748029167230643540188da1011a0df43f2871f007a4c021eec0e707ba164c86e8c052019164e58e80350a260e4c3f287ef0fd2477c3b3885b023216140c783491f4e404a1eed0f9205646741938bd10f3e49aa03ec00505620a5403e83dd0a2a164c07386450d4a19ec19388e525aa40443da818f0eca21ba33dcfd1031e47ec02646458b9a190601a82c68b27145432086a50b26553c85a4641a23e3f94047818f0099164e352909887bb0f747ec911b216600c40c785110d4a23a21eec5cd07ba436c7e585110d4a2f44a4843dda5e223948c3407d81ba00e403e8ff922ca441c86680310a22453c07385cd011a09ae1f3929f22ba2314849407d80ca0df401a91f10fca1fbc3f58fb30e9a219403d91131fae442c858914f21ea50dca41948503121c848fe925d1b8501ee06e80e7288239cc03e900121a600f43b0401fa1b20df401a85930a2a47c43f287ef0fd61fa48ef87af1f661d9c3a6886510b60f747fe910d22ea45ac8689437290601eca4280e70b9a4b541359433229e43d48ff808f11060cb40ed81170c421be4937801e87bb47c43f588650fde1d343b387e50f5e00d43208fdf07ba42da320c51501ce1734a3045939ef245dc87991a706a6407a223c43f09110f9e01c83cb80ae52c21c7cf951f0e20747b9417982f23eea163c72d1aed087e120821e800b09f400282bd05762c2c158829520e2412c83b90650b9a191c90880331f6d09f600282bd05762c2c15882952096173413e9065058e18f4a8f92fd1eb50b1e564827d857a15dc15e82bb16160014158904b0b9a0a5413e863d063206b47ad951f20c909f615d800504fa39cc7ad427d800a0aec28c92af206615842999069009e0dfc28e82bd16160ac482585cd03fe37246e29071052a419428a9549005e547c3f287eb0c8219143d8878910ca0e7c1d085fb0b26111c233867b071e212c058880907ce0f2c7db871f01a203b490e4005857a0aec5858295000a1a9413e82c70dca381e28885fb257e3682372c2bb057a2c2c00282b11f5a4bc47d542c7858e001415e82bb16164bc481c42c785760ac4822427d857a0aec58580050d4a144415884f10b9a3eb42c2885f0fda368482240eb8a3233e2002c00525fa0aec7d890570066001415e8b0b0562410c2e682950782417c553905c800b0aec002905680970dfc372400585763ec481b8f5500560af458582b12086173414a94dd000a0cb4195808d0a22367c6d18e4701a2033c046851106fa15c401585cd03fe222c5e5804d1d7e1f9435081970b16477c3b98d81247e1ccc42293530a56012c163400585763ec47aa802b057a2c2c15890430b9a367c6d1829529ba36843f287ef0f5e1d3413e800f01d600140769361019e034499f4dd38aca15dc2b04d6b85aa35aa6dcc609204d0eae1d583c29b571c140b394569b3b3aac41c888108d21c0479386211d624fa26c3d147045242926b1c5910499311637f8c44855f043c1a582ae80830234289837d0ae206240c2802b17963afc4458e470df21f9406791df1b0216442dc8871036e038c02087609a6f039c2e694d491cb0aa407385cd11c9337e15891e68853140c2144aa387062a8a64ec513240512be0f1958485171c3c25740d98dd20a2a02cc05901b112461749590882f030caab417982f242821dfc099092101fe1df807e87330e6420b46dd86c21b720bdc01702f504de0f4813698d7060c9d44c39a44a4a5261bcd63200d157e28b855e98670d7c74f4c2f86ca3c7a268cdab09a10ede00383b6949746d45254b458a2654741c7477f9b3a5022096c835247e21041ad877f049a04b49be46f783ea12b44cc44af8d1212ba36ac3590dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2444629068816b390c002800920ca3edc2e0924b0052371c830819520ea01ec5858d770fca1ebc81e80132ade523c16182792095024681e90611b92371490694d9087e04e48358487036e1e0443880f10b6a099c193829f295901ee28c80050cce02d200fce43001240f47218009000a3edc832924b0052124ca2d4009800a492c0148e432622002400f826700f617b407181170121038e150820d07c501ee03d8005180a50b428c86670b8202d696786ef0f3a452a048d2c91f25007e00f8aa7000a50b492580170a32301401f807ba306063c815403f81b2177c15986b50d6607042ce8dce803f0024002924b002e004c72185192622007c0c783e305522a9c7a695490a2a2e9c0a887e507224b448ef800f202a06a48f385e905a20c947e8949d047e10ac2b58d2526f1007e0048005249600a400b80132622150c5538f931d3a3a648b2900306da2e9c0a8837d2a9206240c2909d0fca07ec0219195013a033c38f85c101c604340db88710b6a2892004d01d031e45d2002c005012202d48054005807e007c002807b005a002414a820d8a2a51b2048c295000a0024048803e83330df40229222816b001400f803f00120a5403e90da80f30a540028009007e01e4048c51100f600b400f86a51a6e054404892f11f9d01e601f801f000a01ec004829500f22c7480e80b380fa43c203cc01f00f6001415882bd0576468c0a88b5e807f0af401f8079003e0024002829521e60f7480f403f800a01ec0a88079007e007c0168009057a0a54073900d031e04443ae91df286a437203cc03f057a466201fc00500f6002407382bd052a00fc2c991a6807f0af4002800900f6007c14a851301ce46e41c8818f02a2407a00fc2bd007e007c00282b1052a191201fc295000a002403d836d033200fc01682c722c6146403c853322be054405a84f080f301e414a8005001201ec0598199007e00b407381ff22ba0dfc0228e65011a433203cc295000a002403d80b306da066401f802d01ce07fc12382c722c602d498e87af104201e4450915e80f31464016875f0ec61ce403c809d0b8203ac957853322ba39641bf872a80f30b0c03c8073041a00f4ab79092858f0a54002800900f6066401f8b1d22bd091e0cc8295000a002403d803f02a2457a0ccc07b000a0ac415e82bb032745d408bc1511c7102ce002807b016605447fe40b3801202cc00240b581ce18f44ff8116816726547fc403f932a00fc0a88e8c807f14442e6802d058e47c4a8386a10d361f943f787e70ece00fa03dc01f00f63e1c05982bd1f2a001401a829500121734a6e837d06da347c69180e703fe0ba47b4857123e21aec8dc87e50fd61fa40ec91df0f5e1e24432885b104238ec2fd943302660cb419586a1032606643b091ff1b0202d42c58ec88327189c3bb87730f86211429382cc80f701ec059c01f1eda0af400f8fa9000a00247c9829500fa3d3203dc009003e001414a807b0b9a144435286411e8a0246018818f150d01ee15e801f000a002414a8f4f07ba3dba004c01f0562002415e8f7301223de4002829501663dd2004c009000a00b404882b1057a3de48838247031e3f62004c005005a0ac415e8f79012214440048519052a0ba490087eb103e064c03d850d0a6644340a8846f0c7a374a286ce2f1c6200b428892010fd6207c3f287b10a864424022839d28521654277852929ba541c16386a10d3639c44258151281e11b441e8b4503b6137203dc00505620af47bc802d0122144490087e910b61fac432829500f513c61dd8564832700240c9853307760e7e2e090a883270ac415e8f79000a00b4048851124021fbc3b3829509e20544a0788a1168a4b44a0e80e103263f5c1588005005a13c414a82bd1ef20244288940f02a22d1496892010fde1d9ca0e88a101c2064c71784c70012150c02090b08327033421f82b1057a3de400280910a2248043f287b1052a1a940c9818f058e13bc2e28fdd1fc23f6c215839f095a0f842048577081913c6158800509e214340c78fde8a1b0ac488644f1800a00b404880090a860ac415e8f79052a0ba427882b1057a3de400280910a220a548dc800f005a3de428892010fde1d340538fd689e3144477f92010fde1d9c8f786a52a7a0b1c30f844f09e2205c43f8dcb0afd024615891230562446c15882bd1ef21454002801f05623ddc14a809080130ac415e8f79003e001414a8009224e3ddc286911b22460246553940e80130ac415e8f7900121a9400282950122446433d8fe281671a9433d8f3e81230ac415e8f79012202cc3239116848f1a942888fd911d242ca059c09105620af47bc80090d4a001414a85f710f62f447ec409185620af47bc8005052a0024352953d0c8e426485b400985620af47bc801f000a0a548898e3122223dcc717910701224434016851124021fac40f88650d42191c0a8940f1bae11cc27785c7279a002459188348123001415882bd1ef2444414a953d0c8e443201fc81d132a07643d78e3b02ce20842e680e703fe00d41be88a101660ccc2b88789007e1cb428f8ec8807f00fc048871e816718841ac813301ce07fc01a837d0f9e1f443e687c3110206dc42688531e3202cc28f85af0ada091c2cd48618ade023c8ed88611be134761158e1c980b30140c9818f20453016801819122f52c76073944c954f) (ReplayFast.packedGroup 6 0x44e82b81171eaa044c94f81188273144c77a88828233045c7aa8e7320be3ec408981171eaa00e49de905920c2144c01992010fd2216c3f7874d0fca1ec481785251b3e368c02783a1206e477c01985250a260df42b891ff1b023b14a2d87510ec234ec2d785b10486076c31181391621045e83085131f62222c3f4885b0fde1d343f28fb30f6200bc6cf8da3022e416c2b7808f2906521464e8de707a20134058858f01a21be425181690cfa065c3b987791006208c399884510da174c979844d285616e208bd0610a263ec444587e910b61fbc3a687e50f62477c01783c5022e40bc81b8d8123fe516c69d8241015e16444b586f91dae093482c923f2902353a08bd0610a263ec444587e910b61f943d891df06fa367c6d181fb022e417c08c8227209a09f49259037002615c46c091ff286234ec1da820b0b2219fc37c90590f124024311920c8233045c02190610a263ec444587e910b61fbc3a087e5005e4f6403b80d1019e477c830802f0a260df46cf8da320ba40dc0a585711b0247fc0498d3b0f06164437c9318822f4184289888b0fce1c943f291cd045614948ec8dd124fe4134161863d000a0c7a089c0dd1eaa418482b8513019a3ec481090368223094499a410d94520d3c4ea40f18a4a1e2a031c3c100c503a63248b0a81c7250c4ac88b880f308446f44047808e091403c80e31d2a3cbc7708d7d1c360d4c72440e381c601e402382451dc2510c088823701e2346c08680cd01d103c611b81a31a2634840788d1481c701e4023824524c63b8426a80e281e30c9c08940e381c6386c6be8e951e5e36fc72480332a6d038e0df81c7033e143c088803301c6045c0788e9a822f08dc1af835d022e365c7268e2b031e08a447486991531045e19381131cea54dc6cd4113846e0d7c1b0822921dd044611b835f06c2357c6ab8d531ab60b141938229164d038e11b83611c0637ec6c98dff058a063c1148a9680f301e46a486df0dce1ae411b835f06c20d8c6af8d571b0636246a986a5064e2ce203cc047048a2ac436f86e70d72038c08880790cda556473a407980f20c72088c03306c60d740788e031c4a1a9408882650b5a340c2c1411186c20d748f98a611bfd03c606e857100660d8c1ae82650b5a3afa071c2450066011c07180f10222344c6a2845c822300cc0868d271e6a345c74a410d806608dc10386f103a20d7468e85ad10dd03c655886df0dce1ae411b835f06ba3cbc6a08e9b1c3e08ac0468a9903060132071cab1046e0334071804301e23cbc1158e7c81e300cc11b80e91c363cd49ce8e9481d308ac13840e38066344c6a08d450a264dca023c0e30dbe1bb4023866f24c606fc0e3819f0dda1b7c337836106ba03a44eb82ea81d30d7c1ae814f1cad011e37881d1046e081c1ae85c110de011c0e680eb0ace4a9c9ac40e386c20d74002831a816b07140bb80a8816750f4a7a40a18a6a5442048c7071dd101f614d943280e734ac5fd403f800a337400b94ce803f06b41ba85e08013001400f80091c8601cc0d3803f232645948cc86bf184a1a9c55e403f800a007c86d8e4300e6069c8b2900b048a4c447cc80910012492c01480130a32199c6cc94a5007e428c88d804301ce0a7454a88d312aa1d84037875d022101ce00f824501e2007c0028e4322ca30948cc900b012200249258029002e004c28c931121b64f9c039807d223501ce86d81fd22ca30947cc8ba72146010c03991e701421a4c8c793db02a22752039c073231102868f381a90bd24ac4a4e82d11a4a10aa039c38301d2399200fc009000a4c4400f8f4d1eda023403981191f5101ce00f80052622492c00b802900123d347b68f9300e63e8c6a080f080e702340a4804d0e8613a428a91df047e3ea41928327299e3dda00fc0051c8650b49258017003e199c2e0953100f648d496793750a660c8c67b841f1aaa0c7a00fc07301c602447218193003e05448918a0d0166469a00fc00500e60244004924b0052007c7bc80b521f101ce07180a1000a390ca1680910012492c0148017003e00fc8c191a702a201cc06685c1021a2ef4089886f06ee4e6c2674113838a4a14775410d8b82001492580170026390c0868265165655e469581130892527421d928b0855044e0028e430a324f0c12a927d051222ba086c3770b821464002924b002e03647218dbd062e2b243ce9531252634fa00fc0910a2a038c004810d003e43c2086c51502a22d0a071c0a1000a50b40488009249600a480e815120063f4405a8fe5007e40ac28a82a9281d00fe002924b002e036428c8667007e533c15994a51d9e3a449428441038a21ba05ac0e7053a044c479875d09d213ac8e840a181220024002924b00261464a4780a11fca207481586671b310286002924b0026024400480290a3202d2039c15101c601cc005800d0e920282071c73d0e761d8c3a39587022502d605a81510fc61fbc3b3874d25de044a05ad48f224620746cc8667234d02460028e431f6e00249258029002e02d4585903d011a418404884e901c649e46fb879e81e3170403d40e3864a0c9ca67904a816b390c83280090a2a40f4048cfb720ca007e046804c801300149258029002e390c98885430012371c7ad90651f6e0df48308187032a063483a801f019e170481e907100f62c2c6bb87e50f6202d481980430ec2)) (q (ReplayFast.packedGroup 6 0x192c235405589e2004401780330a2248043f58831094e207c3f287b1001601542788011001600bc03086a50a221fec1488e8480c300cc28892010fd620c4253881f0fca1ec426284c3015201542428cc5096e32fa02ac4c709863c542a08f2500aa55dc69c405580fe037402a8edd00c237b2054c5110ff619ec1548e84805f08ec27880110a22002c26284c709863ab40178eb30706172c20c8815101e204c3d087f3015210241f58ea700c2378414d892919b638249f885711b0213cc1208d3c853708ec75680a9001613c4008802f1d6610241f583ef0832204441784a71d7612341ea84c7098632dc7538eb30832203c3f993f128e201846f084c70536046cab791bf1d8200e4a158d2881530044278802f1d661064408882f094e3aec27884c5096e12b466286a51cfd00be00884f1005e3aec253883110ba3944704402f84763ab400584c50986121464d823b1d5a382404680110ae21214a7d809709e2144400584e109c63adc054842f1b5200c415d83eb07fe3a9c0178ec105862ccc71b8be91bc10b0e6958005297a159a15dc3bf0576115c08d4291898a1214642423b89e2004426494830ffa20c42538ebb10261064759842f1b52218473f40e1898a131c261958f196d018626484c7074500460088ec6805f131c26185588023002c278851500663c7428f87fb1e623bec0178ee500224bd4786402f89e235dc3f287b109d64bf46a140118992131429983eb07621084648400b80163b1c01985651dca3c74278851f1aee3cc43f283c10f6215d2005c4f10992131c00883c10776002c75b8d291d4e01141ce87f5103e131c261846b08da192c0a88e5d1c8636a2005c011077613c428884c5098600cc01783930ff61fac418800b1da215b425383f91dba121465f400b80660e4c3f4885b0fca1ec427885110ff600bc00883c10992131c1ce839b09d6002c2768d2f009a2f2c44e81830d3234e42b683f926ed004627885110992131426384c300223b04019802f0aca0e4c3fd8ee30fca1fa477b87b110b60e6c276889d1e4a12142b683f9197d00462788011006615941c9851f1db21f92008c4f1098e130c0088d29077a3a9c2ac8eb6802300ac27885110992131c0308ea706fe37cc2918495008a1fe472e87a1000a39fc704943503fa15c404694311c6e297400883250b8a0384148406189e2164c26484c709863adc32380611cba19c40aa847110363ecca418ead07d62d72030c6470b26131c26180611bc2211cac0885480c3491429f80610f3638dc11082c3048238242b8823b1cfd164e0158511045608b46f08e5d000a39fc70481fd0ae202342c98ea7248a3b5c3cd8e3704820b0c11d4593898e0dfc6f98523142e1fdc3c280e10b8a1734a3b8e368aff149c1c9457589d6350a2b6c4c9098a131cac48caa8acb00bc27885150ff600cc26484c5077635dc2b687eb1e623bdc41884a707d61594792456d89e214543fd8033099213146bb851f0fd63c747768831094e0fac78a8565890a32b2017c4f100664bd478683930fca1ec40178ed507763c2428f8f00805f37cc2758f09078234ca000c4c9098e35bc97a8419000200bc4078d070fe60ef41ce8d688ab3191c53d8df28a83131c261864708d6530450f451f898e130c28f452997864f92293d2071be5147e53c8d768a1b065402644f19e6e3b346c5803307261fa42898e27220a3a82275c4c9098e4f42274c4c918ba130c63184cf87f2314a266c67f1851132e17495231f4a18c4aae4487890e0c442ac4487aa4a29d2059c0b30507097c7d240b384be501424382591dae07b413182e923c60a0c10184cb01664abc6aa81c306ce0ad415b84888997548c174841c892f00eca9c4071811a023c038448784c607b424382e90a32125c5f9879d1526080415a92ab2691121e17495230e46125c0e58486892f1c8c47392f909270ad4928448783da0ba427c82030a363e047408c0b27b60b3a237ca690616316a1cbc397059d0bce1318c0304c60c2c1798a3688bb252c9b185d2889b079c4ae444b8f1a09921f1c70b0a9e07021e8c007291509ae38192c704d50cc60b38330876f043c08940b584c22b32023c04701690ed60238d6a80f7011c03d401f808e007a1c8c04723d50db6023914a86c7011c986408b808e022a08ec047023903fe02380fe81f7011c07d4361808e34d201bc047006d0d7e0238f0e86bb011c84b4353808e15020cdc04703350676023819c865b011c6e7431d808e3812167c04729d10b1e0238574858b011c8db42bd808e336215dc04728910ae6023949e8567011c6da42b1808e35c2155c04719790a6e02388748153011c0544007808e001a144c0470bc109f602383b684f3011c2674271808e132a126c047089503f602380fc848f011c15c4239808e08e20eac04703a90916023924083a7011c0e941c9808e072207ac04701e9070602381c08237011c08d423781ba4b7a112d3d30842125a10dc2670bda041c0a44211808e4ccc266401d808e46dc010801c841b4d3c638420b8a7a086a0e8c29d053e2c2a0e6ca4f00de2cf20e3c1e503b22bda0dfccc918220aac5ee41b79bfa28720d1c62f27a5065e3b094c483272f245ef8bd7145a25f20c6c5090231061e0c88b42829f00141678204829708948f692b4829300141604119800a4c7a08bd52116a5) (ReplayFast.packedGroup 6 0x4a9c25784b7097653f2257c61124720e8a03fc4ad00fd12a634b824c894f00c40168f42892b2a3467188a319e11236002924a890b28cc51c862914fd11c60f48bbe88b7413c7d7803308b511b62d880a98f5a02a2235c287034e071a22dd053209a3ebc7f39034859b082429586cf0599115632e82bd00210ee62e682a12a0d0b868fc83b90a760b821f1c6b30d6a070217ac89b2a8a542a112d383038f2b8c0e382f515ee08942cc8ad8844b09844ee8af905ea2bdc112895b038e18f454e936b035d0bd64ee840315f208944ad81c70c7a1232112c1c704c62be44ee863d044a101457b8eab1072220454e8495188908964ee81c710e220f4755840515ed071e22d848515f21c144ee81c7153a089443987e1095e11b2112c45515f6116c269848505ea11ac4ee846515e62b8c0e380dd07c618bc1748af90e0a16e42a189b1044a1774236c25f15b111560e38ae3090a2be42c78bc087c704fc317855b0c1a26c41e18455000a49d20e3ca9d08b6121457c895b15f611ac4ee846515e618bc57184d3038e0bd4174870500de0f8c57884a90b1e47f40588ad90eae4ba438b887108da16e4112854313610f8e4ee806f08b6121457c8afb08d61194579862f15c6134c0e3954525d62b04209842112622bd45558b290b520f8c57e446b85ea0ba422d846b26ca2b62236c4f509ee3c4a17ac4a708e22b644ee848515f2116c2368ac105ea14143ef883d15c6134c0e3870515f61194579862f1706504c26e8225893a554c11284210c6e1a32253c47109622b62238c46d158227742428af904be256c12b8471153911b625384c308d711b454e845b09a627740e3848515f21c14a00935508d5130e56c84a70963277422d936506162a72253c45b09a627740e3848515f22bec2328af315c635548f693ad2a8a313c1ca841315ea2bc457e95530cfa163ca018cfb1e3620d2242c26115c612141fd8af0890b098c4ad80b108b62b6438487b91539116e57b845b15f62bdc4ee8af9090a2b6454e830b094e256c0378ae307f212a64ad8af90e0e2b5457844a7880a2b8a24acafb062216b49b586cf0b1e372c578846907f22bda246ca9d15f6496c3ad4485953a097c3c6895b062e095c4ee8ac108e324c4555446d84be256a235c2571555116e2018ae288af0eec2b3441b8db61ba4ac640a3819a01c4051441984be16242a1826319122d1c52d8a2718a50fbe02883f6879b51ec32c43bf92b64c4c4d441af83d21c040378469062252d49ef8e0b0da606cc0d793d48763043c1a5811287471c3c9ae400781ba0f0c06f80db07fa001c918811a873b145c12685628737470ca00438d864610c21c1cc6f14a211942348c728003000436a412d800204b2020c00100810b0e0008b228577000490e429b80024022148c0010d5509c60008ec88477000497241bf800250620dac0010f05038600087328153000443140618002211202dc9f700b501565f28b3e8023145c13885068017145c2998e6680030384000829100c1000600880a900aa002c0008dc11b9236843f287b1036a36b42758e731a1906d60df83eb0369000600880a9052206fc00084c9098e0aec6d6807f07d6323a054c001036a0ffc20080a8836b00442b6843681530a4400081bf08160fac14d81b50002173c2748011098e32d465c80a904762bca14dc4c500fe3212148c1bf0002132426383f90ada0a4465541b580aa13142618f29053606d215dc0550a1e002c0198527240106fe00581bf079a3ecc3f2838d00a906fe070801100aa002c26284c31de236c40c881b5895220c43f587e281c3000425680010992131465683f90369000626284c3197e038400082bb085a131c2618cb7099232bc1d293f10d220004259928d2b4214a475286151c9e05fc0df42bb8986321a070c0e1002210da11dc00b0da206440c78edd04764ca214dc011001637240c88f2885231324262829107d632b403fd1710db201fa148c45922aa116a11dc00b00aa00cc2bf407f8dae089202ac00b0022015403f82910476131426184b5197d08ee11d805505360e94148800b002201fc67080e108b50a6e14884c9098632ba148c00b0022015403f84c9098a0fe40548cac80ff36a426484c500fe0fe45788cad032212b475d407f898601fc57b423b80aa131c2618cb70992131c1fc8caa815312c40bb81f1034101560088da9001601540548ebb03222b8a054c0a9036b13142568c84815301540088da90016130c574807f831e39fa02ac4c50986015425c84b5193501562618c87002213140f881a102ee3212017c5170ffd002e0058d4b0023498c000400b9aca06d4363802f1af200443f2880d083635bc6c2800b0d5203842b685cf08020fe42749341133500466b28035002100be6b28035000210b46b7841b10261fac008c3931b09002e26284c3006a144ca9f40018016359427885150002002c6c28d79094e20c43f5838a8003002c2788d650002352c01a8d750a3e35fc0088e731a0d004626384c32a920544a614001801655f400584f10826000420c88130fd6552497e8d06801713c400580110a2200bc019957b24021fac41884a700aa3c142618061095a321a030c4c51909015601784f1002214443fd800b00aa0184148842f1b610186019851124021fac41884a7103e36ec26384c31e2a15047928e431cde))) (q (q (ReplayFast.packedGroup 6 0x1be445d88bd264237643ed87df0fae1d1424e8a830d3a1e543ab87cb141252745958a41040e27cca798a1d2a1208f406780d700da01a45db832f066603b40b68726819f033c117423da682034c0d880ad01561ca41999407047a09b49d141b784be0004538809114ee0ebc53988bb117a251c135828b04ae282409b82a5279a49940e39565036e542a145c26b00020ebc5388a73012229dc37c8a410cfe0a2c0e393e3279a059c1a48835106e3efc3e58879020e370c938800504ce1cfa145c26b2aca29d40008a71128e07a41d7809114e6095c4f98a090a9a16446d38a5b298e06de0db945284d709ac0008a71128e07a41d7809114ee29cc45d88bd04ae282409b82a5279a500c93281c714de1274a2f86951cb633d4a29426b948227cc0488a77000229c450e83af1dde071c4a381e914e61be412b8a0926aa500c9328a6f093a3532000c00105d21e340488a7704d6071c5278db30fb221e41a782f5128e0a2c00082e9075e29cc37c84eb0bda0dc43578a6f0cfe527452042f5880a296a145ca5b05ea1014145894685eb12742e7952300010a2e0488a7704d6071c52d849d0b9e293c6d987df1012128c537800105d20ebc539871517060fe44cc8a5f14d606e427e931b078a1262000c00107f2296a000c09114ee09ac0e38001149e36cc3ef88090eae296c202956d128e0ebc5398a6b016252ec2e9839526d9000613581c714b60004202956d128e0ebc539809114ee1be445d88bd07f2173c535849d0b1e02c44f9937b143a0d443c6831704ae28c45048dd526a638d43d387ab247e1ac403687c3101248cc433813b0ba6027450b91ce800329d413581c714b6024453b83af14e622ec45e840507f2251cab68a6b0b1e02c41458a4f0b9e12742568a6f0cfa05a443e83c9078e27cc97b929700da21c4434886d0faa202443c800109020fa42f88a31072a3554536841507310a2e058858f0df20d546d98ad529764c5c49a844d0fbe1f5c2a485450af6027c40483e928ca1cdc39c87890e32186c030426b94b60ebc53989f31236293ca06840507f229d4a918947115629aa119c2e909d5077e0488a7706860d3c52081c701cb05d413f83368123077c52783af14e627cc1198a752a46153404885ed0c260c8c1f2843114e23ce40e389010cae09ac535862105ea28c2048c1df0466548c52786bf093a02442ee8a708123120c35f849d03be08cca9183af14e6293c38384bb05162b5c0e38a6f1482035404880e50fae041c3e593a10291120e1d78a7313e608cc53a81df149e296c1f28a71120229ac1fe83e514e2077c1198323149e0ebc53995230862071c04887df107a28741a58707128e4d946ec8f2128a61274537929d01090f9652d81df0466548c1d78a7313e629d42a68a4f080a251c1fc94d683bf27cc1d78a7303be153453a82339b72296a0efc1df05d20ebc53983e514ea36e418b825f2ad628c44a38257141202bc11943e58906097c2b28a6d0c3e0f922b2c3af14e6095c504859103be18f418f894726b629c4a5b849d0ab33a4476f43e5875e29cc12b8a0904be1bfc1f2888510da224a1f2c3af14e61bfc31e81df05d2372c32985ed07ca1afc25b950a8907097c0ef8a5b0c260f920efc3af14e6077c3048a750a9a17b43c68a712a52251c328825728a628241b495151461077e3c683af2a52251c38895b3038e29c40ef8a730e0a1adc5378f2126aa095c50443e5875e29cc6dc8a75128e153438889b5038e55b437f82e90d6e1ae435f8a6f0cee127425b8a71296e120c1f280a50b220f145358a6d285e28222a0c58f05350ebe13085410996296a0dbc49d15064eb42108637282a0ebc0db8615086915062e0852714e2296c52792250fbe20243848263128e0fec5358ad500ca096c6db85d88a7718bcad387130a9e30d4303859d038114a61a581c6875f2a0c1d793e28a4f100c52d451f80de2b52288c2630806020a24dc4fd057a126a278d259164101e6287807889db0a4442044ebaa4623bc7d2414b87fa052c1e144e9a7361e4494844e18d724dba264c71316d5015e317865b00ae009a263c60f1ce619c2262d22d0b4216949e2449783ce0dac3ef875723fa20ac5ba437183ce0dc2230c519049a1582050c63104fe22a49cf8259014249ca1f7d27700b90f661ec8e7707b506560ca81c6875f1a3467a43718dfa0dc44784393a37e009c06383af08c20fda19dc4ff09f208846f142dda59a2d9a151c05707dd0a660d38f3b038d0a5e14b82a322720a6475442a3853a0a8c9e09100852f116c08982972782412216cc72305d50a9609b940084471b6437086e927b609e20cfca4b2301048e15282a3161501768a68fef2282144c0198393218601743f44111806642ea079d43501ce4e8a02ed105226900468f080110a6a017411180f305b20b040cf401180ba55bc02e81110a2e017400886631b31004616e853500220af45d68201033d03ce93191e100ba4cd412d8519255e14d411182dd0cde2ccca08925504b21874079803b004e2eb40e182d90676095c12881bb0776103420b83d70a0e048c217849701aa554c89b419f80ba4cd4128853504460b6416e91e10376070c2a185192622495419d845b04ae36640ea819f089244b47bd8e551fd244ec85e804180824af2261c295063d12c637086e90af112be2c088990376) (ReplayFast.packedGroup 6 0x509401c929929a6180a0eac5ff24fa0752196c74f0eae48fc4388c45295e214203dd5510cce145c931800519ba159418f8013002e0ddc1308d99065a4b8c3ce807b259e4a4c3708cf7083d159600283228a8b25444e48469139d150628b8cf88a1b163c2864539955a2c0c56189e3113e2c12296d5292a4514962c8850d8dfe16e2222c4451ef913ce95e8f66888b3e0c22287e90a26498c7bd8f411ece3d4c88244459b423d02017cd190a2e150c7be805d1f06144c2e095691eba4454331802f073a3dfc33b8c89071618243f28c8d0f621be490694eb088a1502275c0af107a1d5ca00815501ad09a61348a4325cd136e057938a894702bc2214483895a3642240c5251c2111b64a9896d094a25ba220c37503f110a6174878d0f821c5c91b81d708521be42208447094a11b4932935504ae280c17c8b6e88db25dc17c893e888f288c17c8bb28883275417c8aae8853289417c8bb4876f0d441db43e5a3ca071a1ebc1c526cd0e5e38b83e486af1c5c05b432993b24aa44e841dd83ba095215dd23f0f7e0b32144c1c5037a0a22125c0b10b1e11c20eec5a31b5e169c9e241b583ba1284a37419f87ae10320c6c62b0bd50446009801b042a4d0a080c0d7238206d206cd25d01ad015e91c87110d7101460b3867f0575011e5dc8bb3155e1df45d5403d8072097c68883e7253252c4029805102220464002801f06ea13e401e8f7901b234ac1cb828f2876122201ec3e704be044401c848d023213e427b83750496007c0c680052962014402992992426344412b8101007a0c7c9168057008e10341fb819d235e53f2023d2990902173a01ec267253200f46fa8d551d86186437086e929ee4b84023819f0882120c1948571064e45dc8b385e506fa09bc214432986ae4354879832908c6277c4a4859108da499a023c163007a128c0238e2321e643dc2d5846313be25242d8854d015e29246218df91891011e2b892790f3e1fb46d0919122ce461485285e50eea0dfc29680468203099c1ba824b04be007c0c694b104ae00f480f8fc3201a40147e9902906fa15c42208447063e355476186e10dd253dc97084a30bca1dd4023c0470201128e94c848389ca120601b8488888f3f4c8028327049648b49cb957518662cdc4cf8bf484f32fdc515846517f1044612f808302220f043384111807252c4029825f2532484c1f38d1104ae00f408884471aaa14e448c93430db21b8491b847f037252ac19e82790406113673d80748223451c7fb913d219636842898110888f097c0418d11007a3f041e09121088e40a487b918125da465a223c2291b0e287c7e19287213e42ec840400fa5ae1fbc3a6818f1be2003c8dc41018202175c137918b202e1c84876410183fe13cc2238813203e403c0809016888f07fc3c487e50852368486e44418a4a148c853442983fe1e243c387e50f423684a1a9166807b4bf48cc80dd007a40ac21490f9011a460c1e08ab1006e14348d54429878246b4002915b1a2242b41148370807b10a468890ad234e4664585803507ce466c2968039296200f406e9299009201e43f2915b0f62046400f83a109f2111a214c3c123590dc61b8867116ad105665d8c94829f00140a780131b990a96152908c87cb4d1433943d5861a153449a83730d9e4b1a184c30916ad092e1bb81ac848f14ac9d2824a8033091c34584410b3e00621e4c6310c1e0c54a0843c7a382034a1dac88d0642017216cc2d917e50ebe206954508210e666ca814885430744150811287230e445858113053e41221c8c39122220aa47bc4391853a46321b8d3f30b1a01721b6c6930af10cce1a88f06835f15340d740478372011a197c6ff11250bd60a195268587070c1da404b83f6012a076c1c301d90a960918a80851718cc214426d880a1062135c519255d08f65848961160a499441a882315a64cdc580422fa36a31420bdc02102f5070670081c083bf16c416141b786ca30e20b9c1e9165105c613f89a482db0c0437a411d8a2e0db2076c17302e1033e1748f80817b047472540bb9706297a048c1bb03960b3a036c49f09b5016e4bd8b1e80030004538809100b64f8c0db8a4f14ee22fc0e3405b800229c4048805b03da01b424e9381150501b6067805b800206dc5278a71012229dc4a3805b1bb217741a68a1d03be3e9202dc001075e251c02d81b7149e29c4539809114ee1be424e8a8300da4c844c8951312561f643ee86cb14d621e443686ad0b6a17b4323854314ea19c49cb94b9035a4cbcac98e5e80db024453b849d036e293c1a694f31439016e0db8a4f00023ce453883af14e6024453b806d14d6163c05d8947016202f435493210fbe1f743ab880923fa016cab540bd800206dc79c8a4f14e20ebc53985dd298e4ba411689f2817700040488a77036e293c53880ed038a02ec05e87c5143a0d349a7849d29e23582076c1ed075e00040368a6b012229cc0db8a4f14e2096450489f3157e02cc51892250bba1f7c24e8a83101205dc9ab811b078a2cd2036c09114ee06dc527800114e201b4076849d15061aa40bb95130722358409283fd1cbe1f4c1ea92fe81db01b4067c1b7149e000453889f301661772036c09114ee06dc527800114e201b41a683430d52287452085dd02ea0cdc13f8fa480db00041d78947012229dc539857b030606dc79c8a4f14e2)) (q (ReplayFast.packedGroup 6 0x7fc073819880970a842f79109009642120eac1d123b63de2082ce6903a204120bcc22f164208d43c98795247e21ac0ea817917722de44988a2883ab2ddc5f381d51cd908d6118823500de28541048a02845f26144b2898312ee25c44bf817904121cd473641d596ee08245da41798df2473c917858f16e9055628187170a5e0aca08ec0290919032e18c83170132002c6de825f0132002c38b837504c2032a082cf7905524112065c43d2792146424690a92a66005c126835d063a070c19b8c070821030e4988bae817f2ebc5b98bdf12fa2c843d18bdc81770af41f682b88133002c38b85191c861e340f987c1246e52ac0dd81bd0b824ab412b9251200e1ea46d780b7279215e4031819f1661002e93180bf013239cc01785c10016145c957807b0176111422d81512a6203ac3ce846b085a047458c93c1040205e408282650186245455b40c381da392a05dc099005e02ec5f940bf80f6017404c802f2a9602fa05dc099056e02ea05fc07b00ba026401793c10175026604c825f005e032c03d878d0b82145c2b085310f3a4b8c00592af081a02fc06181550b5652546924155808e017205fc07b019600bc2e0879d0a2e4abc05f80c3a782546a05fc25f0b8201ec065878d081a00bc967879d0a2e4b8c12b8e7300164abc2a180bf00ba498c9e080c3045e055416282d8817f097c2e0807b01961e34206802f259e145c2b085670f3a4b8c12b8e730016150c0619263017d030e1eb81ef27c102fe05f849d085a12fc31b89df08c625242c894b7293a125437c81d4813300bc2e080cb04be01ec3c6851725c639cc005840d0186105c1fb809924c61ed425f80be83ab1274216863708c61644057922f296e0cb49c68867092a12140df8a4482ab017456d8539053a105417c83111589032e01785170b82158403d837b0376349423d853125c633dc12f878d037a1e740658021085604749318436819700bc2e0879d0a2e4b8c0059489081902fe0d380010532071c1438155168102ee2e0802f00f6145c549888c8107006c00a94b0808f121c7e0402f8b8201ec2a18083019602fc12f878d005e011c05d89fb146a3a244a68a89141e0bb42c884470a56182c91f8a8d10ce1be491740bb808e00bc05f807b0f1a032c05d82f9060a517205dc07b0f1a183c177404780f602fc12f878d0822094c0178663017e01ec91b81bd0372075c3c680830f82097c065865d0bda150c0ea860f01760af49af813906de2d541258155008d0dbe17c830508522ee2125c551295e531c438846d09d6092c58b404786de0be4182804686df1544a5a43678b2202bc23842d9a4c63d1a162c22724c63d5a14ec93b0eca2792129c07b0cc6094c05d80bf00f6097c56642538cc602fc03d9237037a06e40eb878d01061f0412f865d0a2e150c27e93c9057a4d7c09c941304a612746ae425384a6232416241398b4231da017c60f005d016e546806f139100be03d805d0cc602fc91b81bb0f1a020c3e0825f0196401c32e851702724bf42b1802f0a66349402d8ae5282601ec02e85170b7a32641a892630d1e0a1c2168ab6827301ec09c926308b504e6331865d00f602fc2ab80bb057a182402e923703721e343e085170272127424c89e102a20f0422241398106032c803807b017e097c3e0878d0cc648dc0dc85570c1202ec2b5865d057a4d7ca1c863d05b204e41b390ff22a6431414e832707ba2aec5b886cd12f10d9e03d80bf0f821e3433192370372182405d865d0a2e10b424d84be8273041c03d805d0a86422485e90fb227644c404a8367226e10b48969133006a1f8c75f942302721f941218fb324760f3a1b3c07b0a2e127424c89e10782105216cd43900f6145c16c908921f60d9c89b8499183627845f68903021e2b3a1b3c10700f6017428b842d225a44cc01a88a528461054a82912e85b32c1c55c42c58b76094c46389e51522165c52342539416531a0eec00109e20c1417c8bae83ab197403d9412817f197403d94130106099405f860f00f60374000877f027b498c20a40bf8106099406e80cb0cba198c03d8517027a16f42b1839d27924864299868b0c1e037c06d828d28e60f7c05f84070002215c2198414827b032c6ee928925c2183c8d940cb81061974331807b0196155c98785df28b2183c0ea826507fa04f49af81c320e61c8a09ec2c5186e04f417241d58cba01ec33188ed0cba198c03d8c37246e06e49af40cb8c1e197403d85172ad20b940dd88e725fa198c1ce80830abe1a2c91b826524c6490c46c82528107197403d85170106032c0ea9569125e0b92065d27d04a2032a0eac0831ce6155c0ee81d50a2e177ca2c927d06da0adc37941d580f6095c2ab81dd0a2e19740ea8367175a342c100803b25f21124129c4150001077632e866300f6145c22a82bd04a2559a0e2c1510001020e120866300f6145c931825904ae020c0ee95332ad2158c1ce93c910de14cc0e281bd03964f0c268856d066e0b64331807b005e0dbc08e8253091612a22b6c2b70d1d0dbe02e8999050e2b92129c4a912ae11d48988ddf2179077612c808304ae498c120865d0cc601ec28b855703aa15b40ee81c503964f0c129836f08aa15d422d805d088a00b40a88915226244ec85e8139225915d603d82d98c1e0b622b6c5172ade004cad641dd80f60772041c0831a22) (q (ReplayFast.packedGroup 6 0x2f72031c49d17ba00040e3810f11f612cc65f40238046184c00280230d32018c06e80cd2a52025405083fd0d7e02e4076912101462a7c06a90bd1ef644b48108fe88147037406680a321923fd47c190212289028e06e8f4b0b0a217c3a587ed025a3fac7be802b014504b66d0888b1e8103b624e83fd00c603c4011952927ee150c02e80f104c6330c22988b50bba055205cc023012a14b2050c095004654a41318567108603c4a85805c812b13ec011c063038e008c5ac8177094a22fc011825f1679008e12c817700c603c413180ed0e0a008c04a825f27ee02840db85dd0fba21b405c893307aa2fc419786a3142502e60788a7c81431c1407893f72456137441c883b110221b405c80f118ce11a42a683cd0d9e311204ac02302ee018c12f80a12456018c0bb80ed0046097c05080f127ee1c1406e84dd107621b405c8e6306222e2463f809502f20cfa05cca07065e295a050c30d061638b49d9934e804705dc031802301420c2c05c8a1323ca274a05cc02301420c2c07682e900c603c412f93f702ee16449f181d5298d0286011806301e2097c9fb80ed02ee037405081990172309c0e38095000102e62c882e901e24fdc3828a6115c230c4318816708de0ff4636922b017204b426e41998142008c174825f01da05dc031819914c218c4a34827f04022cfa0ccc0f127ee48ac0bcc591064a1c1426e94c7106a08a491f88231ac639b412481b1112252743628c608143008c174806301e2097c9fb80ed02ee03745548b8b140e0be45be809501422e0204ad3cd106e21e491e84a50692415433f8909055a49c42be8889158d008e0bb80230bba097c5c3817701da008c2ee870500c603c412f93f709ba20ec4368835247e05e41fe80dd019a164491785b70a86071c6348c5d12723a1c73694cd1802081c04a831513764e4479e402380c603c412f80ed02ee127491593e30c1e48949b284350fba069443693ef0046150c002841c82f3018c12f81ec81db05dc031825f03ea07cc12f817700c60014076922b27c60c2c307841d26ca1ea41dd817881db0014076806301e207cc12f93f702ee098c0cc82f311ce3bf4133827f15a20834117419984c6177463240ed83e60374ac583c300c603c412f93f702ee098c2ab90072a06311c318930f0142099c568822f033203b4638422f95a22da426f9513106a31f456e8c2d0f96370a0fac263194e2bac5328c57061623320f9c17704c6018c12f87b303e607d41178c7b08d2001402e422f919a24cc58441f598fa24cc67941f384c6279454888cd14a905de12f817701e2318a0bbc0f1199603c40bb8b5283ab150c20e417781e205dc1fe8c8682ef05dc03180010d921f5c91f830b03aa03c49fb80dd038e32bc1a7858f116a09645cc8e871cda304411583151ef507560788c6300c605dc0788a5327ee098ca8b87dd10da075445a8ca107fa41045a941d58b1e07540f6c0f118f1075607883fd195d05de0788263198d03b69a784a5038d02f67c18f7d09e63d02059c0dd1e7a299ca8780710099018e0318127034e1274921825f01e202f425e89fd29be02cc2ee8c52817b018c0938e4b02ee058c0d381ed2556490c100825f04b20ff40788f390002127413184bd16f627f4a7094df0166177426e8c69170e31742668c61106a0d6c2c880b9104601846fc92f30c32317c209907c80c7049c725817701ba08040f6827325564be406d825901da002c05e83bb00c600041cc841505a6196a076c0dd0306033407680b3000a000e89c8f7b1fd2000c89640ed81e2097c09381a7093a044c0008e4102a654ba001d3a7000502f613180dd040202f407690a881970c9c06541c188ea2a844e184a1154906a653489db149a2334531419984c62a44673846519dd06163028ce90bf905e607882630002319466385dd08ca127465c88332b42108466041558b1e16445d041478002047608781c6823303c472f4097895a025a078c11904b2101412f840101ba098c0008b8d1902314c64480b903c62d1c08e93bf0d9215342a1854b18b21f6c3ef87d71a0a1db4404923f19064cb473694cd1d0e04d410380f1012a37944dd8f3d02ae0614026413993de18c40059410823309640fa840504be100408c8139028e09b411c800506363b7c6aa8ba5066a0f420a3c11903ea266409c825f2b0610b48f689368273046437b940d10920964202825f080200040e38b8d1902314c6418c8d190a02e4a54409799fe3c441ed94fb012e046c00d8021038104761318001168e2e346298c890b22289a08cc25f0ac9032e07784e680b314fc02c40bf97d628a205dc08d2746360205ac0d5022502669b484108097026402581f3016902660258717001602642ad87c10f1a1ea46d7843d06ae13842bc404b84be002c065855d0cc20c6418b80990e2e150c12b804b07f210ec0d480bb017e012c2468017002a004c065855b0232002404c811d06ea0c5c00587170c7a342c50681050a26480421d87eb10ca04e42e282b315be109c0a383f5023606040c1815503a23de435285f482ab044c0e2838e8273156ca2c880502720d740e592088097123400b80cb0ab604640048099023a0c5c18c825727f2002c2ae942705d2150c0aa9459051e15ac16381790776041428992010fca1fa442d81d502262f2c0258f95200a3de48b4916d011e) (ReplayFast.packedGroup 6 0x5094a59800d230102f68b1917f2002033405e811300fa536c89c40bda2fe40048b1849d11ca036a03ec07d022645cc0a98000811336843f4885b0fca0374869808d1ca24af43908d3b15464b1203ed16324c601f48c0400d801a44e48bf811322c647c43f4885b0fde1d343f287af23be145401a803927320014800916f07960224350869b21a601cca2d94311b024af48ff9111065602bc0c4859107722084138899481134264869400d8226458c8f887e5239a1fbc28a8035054e02f48bc9001032245fc08a91b929ba1a8c00684ef0112344418882fd0426426a05ec0bd01be044a05ed16300fb400401980dd00fa02f4888407d85d217b466a92c100f9037e8bf916323e21fa442d87e523be4004019849d05d203742f690d31b024af48ff917319aa037c0c48591298e229206fc15322e5037628a916281b74af486940cf82a2044a066c57321a502f68009163081e45fc192872121a502ce37f829a812b332404a89a8814702f421882612b32028c288826300ca0f04066805d019e0004229825b016633444d68ba3088502ce3408933016626a2067c0a32b320f04a0d40cd84c216fc2e18bf305d649cc23b40bd87f6566205ac1e9271e47f2059cad5195d028eacc826326020fec029825b07ce10c4051820300720e1420e851104c60194059952300ba25241c181850946118a059c263242655cc22f828b0dc2179c67a83da81470f04acc4095a9ca2432043c703121a2b540578b8e81030ca47318a3a80e30d44260406392fa125c5e440218042005443b4023825e04c4397400780660e02001c0031d7201c2001c25904be008c04a800329da3bf41758081012a008c12f8259000653b477e82eb00ba01c40c180070016037c03180dd019a498c9658087017a116c0a888ae800701c4003800b01be036c12f802301ba000c1e1958b0166033c2ef80a3059d02ce06e80070016000c1e1958b07fa0f6404a8071030602cc0404003812a01c40c180070016018c12f802301ba033490580a312ea000a051d24302ea22b204ac25f00460c6c038800701be036c03180f1012a10b40bd84332486533c97c825f00460c6c8f68323000e197c174800b04b203c406e82e7029637aa04ad263034d0206031825f01e2263ca9740718046097c03188d9000e002c01180dd019a01c493180871ab2044a038c00700160374038825900c6097c01180f12b160f0c90581a90a36498c10284150226004c19186650102088412e848f11f901c6003800b04b2037c06d806304be008c07880dd023601c4ac582c30786482c0d48aef027901c606f80db0236001c005806304be008c07880dd019a146c0388145012a112404393dd1c81025619b833d1a620b4493940879c66327c5f79391011a39aa038c0df01b6001c005806304be008c06e80cd06360a341758337089244ec2d990891ef644b489c822b27b1001e003807104be008c18d958b1aaa037405183c3016a03c46f54007810e097c011807106460c6c31880a301be036c04a80f524a649d427a84f906c6070c003408784be008c03883230636028c9cb80b501be036c04a80f504b203c493a93db1dbe37aa038c02304be028c05a80df01b6025407a825901e20374066805d0ce203b4a7680fd01f654645338f3d24a249d49c884f71d72021c1ef807081f70374051802304be02d412c80ed06d2018c07882630ce21c7402e80df01b60ff407d811d02323e147b88f7b053e391208ec0f12769046606d80ed01ba0964a7682f50146008c12f80b52242037c04a80f5019a299c79e803b24ea09140438e4681fb3e0c8ab924d06e103b605186710046097c05a811d00b902d6174867117e5028e0119255012b096406f80db00c6097c01180f104c610ec07e843d093a03b417483230636028c33480b507fa0eec10881551aaa483c04a842a816b097c01180ed0646028c334831b04b2037c06d8419025a03fc75740a382aa096412f802301da0c6c75780a305d210f424e80f10232283472940a381ba097c01180ed06460c6c31882e9087a127406d80df087603f412c806301e20f0cac581551d5e0b9c0e1800709fe209c907809582fe02d422480a30129055612f802301da0c6c21e843b01be036c03180f123ce0b4492191e9023503b621d80ed084203c421e8063097e490c011825f01ba00043bf841481db008c12f815505d6116c02e80dd01da060c0e280bc82ab036c06f843b01fa09641b480ed28aa483ca53863481db10f424e806304be008c078815500ba116c0768e8b012a236446a901a82ab097c0119508825b10f406d80df087603f403180f104c617e420c8489241e09f49b788a681db4f7402e40b989fe14d4a6540a183a6505a040caef2b2a0284905808080c7008c03180b92949018e05c843100c61844011825f17e603c4076925108b50476078945281db00040e38095021e2f24722936481731824031c25f0046018c5f980b900c60ba462740b98506018a050d221178d018e03180a107fa097c629406380c6557c35f40a384be008c07882630002071c2ee89ed18ca36ac61340a184be008c050832301e236e420440a184be03c421893f70812018c13186bf204e127471485dd18ca3174633845308f9018e12f80f1136a008c131800118c62f7466381c70a0a0d2c3ef877b00c61afa04ac001023a))))) (q (q (q (ReplayFast.packedGroup 6 0xa842aa80bc85431824aa6429f826e137214ec47718650a6e2ae853a853318e4a8d41d98a060cea0d5c1d9035507360e680f4851b0c04157428ba9ca110a144c39b11b5085e10b81d485070e1ca00427d936e471c6c64273a292307c8d4864b233d03e607c8f2c84df176c67e40e981d2116a136c3070a9a31143678bba8007000c60e409580060252031c00300c5016e001805a84cf000c2a24099800602620cfc003033d0996001828884c7000c220423d800608f212fc003075d097600184c884b3000c92742538006112a08bc003022d0076001801c8327000c0c9424d800621ba00fc003003d092e0018bfc8493000c6bd4037800600da122c003077d090e00188508477000c5ea4239800655aa11ac003254908be00194868443000c94c421380064cf2108c003129108360018966840b000c45b41ff80060b220fec0032ad907e6001896283eb000c90b41f3800620b20f6c00325410756001826483a7000c0fc41c5800626120e0c00312d106de0018952836b000c4c941b1800625ca0d4c0031365069600189c68333000c4d04191800626e20c4c003138905ee001898682f3000c4d44177800626b20bac0031279055600189a682a7000c4d1414b800625f20a2c003128104f6001894e8263000c4af412d8006263208ec00313950466001898a822b000c4e640fd800626aa07dc003081903d6001899681e3000c4d740ef800626fa076c4b51a99038e0e08b6513862d8a06ec00d045a001a06cc79d01b1036e10180d984d62d2a03cc4b70905001e7c38f431f2636843f4885b01b20034287800723fe3da2003c07901c63e5406d811301ba3d0c7c9803301b200341dc8f73029e3d7c24080071ed1038e06d81131e863e4c6d087e910b61f9c39280dd00660364006850f0bda3da43908d8f257a34ec2d780070b62064411d852124fd036e071851b01b5038e7ca80e31f1603e47a180791f2600147b492bd030649d2071cf4300f23e4c6d087e70e4a036406d84f51f1a1fac43287e523be0374019837d001a172c75188f91ebe053c7b98f6901de15c416b876081bb3d0c7c9803301b200342878da10fd2216c7c686470c9a190c7ca851b01b6044c7b487211b1e4af469d85af032208ea06dd25300f33dec7a1803301b200342878f8d0c9e012403c87e50fce3d7c8ef872501b651e47c48ed71ed235cc7c940db9e86036400680dd1ed2001c7c940d98b82038c025800301b22ccc60e840a81b3038c025863d01b23d0c92a81131f0e492c00b83bb1f123e4c6d087e50f62002c7ca83b91ee634ac06d8f5f029e54247bd40db9f1a5364a758f8b07c217a406d40e381b23d0c7c3924b002e495428c8457255e158423d8f891ebe14740278f931b421f943d894eb07420f8421f800b01b7000c98a840c81b3150c68f8295000a3dec06e8f8d00163e547a18f931ed2192c2b88f8700663684a9a8bcb0fca171c2e486f923be0a6c2c88d80800f142c2b881fd0a8e001c06f8f86800f16c42d7850b0ae2347c00385cd0ba217547ca8061111e498c08984a701ce03647c38bcb2ab61aba06cc26f0e423e1a003cf730a1602342b880db029e3e1c7af80331b422f2c02680070fca19e40ed91df1b0250c412180d90661036e285808d0ae23dec1148f870066036c6d08bcb009a1e943f287cd23be370ca1840df86fa2a1206ecf931ed23d0c2b88ecb1f0d036e28585af1b42001c295879881a3384c10e408785fe0c0c5ab40858d161af200cc26118a60214643808705d20ffc02080db00820ffc1b2800301a2038c04382e901be18c418a801906d61f7c3ab956b01b9006600c8aca81bf021c1b285810645034604293831692000c4d08a6300de021c174836501be0c8c4de8ca501a2110a06fc08527062d2400189a114c601bc04382e9062a328c068890c81b7000cab58c8123a63232043c08501b61c0c043938300062d244d08a63124a034605780d0810f0d9406d863d16c2021400180e323ee1f7c3ab808716922684531806f1056034206ed1fd1901021e1ff80db06ca18f45b0800300ba0ecc12d80df2ad6021a06dcc8b01b61c4cace40db86ca18c45b0863b07de0ffc06d80dd00ba320c233852681bf2514233899c81bb000c5ab89a319524a948e98c9281b70d943188b610c6218ec1f786e10745021626980df26ca03b406e92770c76036c07680dd08620212076c0db01da17047ce40ed81be177424e80db06ca03b2042c1eb0e12037c1b987df107a4d9406d84d324ee2bb404281b5190903b6aaa832281bf0d941748b6101bb1704a4c40db89a60d9406d8b612a164d9206dc3650e2618c406d82e924161704a3340db991a177424f8c8509a60d949d68dea81a3096c5c840cd885e052205ec00308210226099862500c21754165407d93e23034517404394c60c4465140418006266a006c0bd22f201f489c8003000a010426a9181006e0032020d0011f22458c8bf8e93008601048694043a002010c04690d28087044c8b1900122fe033484d8043017a45e40198513009a391c0ed9263085e4604044916e819b01f489c80bd22fe40048b1851306fa053c88881ff21a602342b880cd1f22036c083926323021734aa488c30a02001c02687e50e421a842c580d1055a4fec2dc40db819a3e4480090d322c645fc74980410225033603e9139000a) (ReplayFast.packedGroup 6 0x332a04ac0050109018e042800504c2017c000808505d2018c11c840302b1018e1308183012a018c15088d880c7096c130805f03fa060c000808505d208140e687db07fe1db40ae8062812b09842b28085839e028c288826125fa0fec1e0806504b6017c0428bc5099602540bc828b199502560cb81c6810b028c0e3826100be096c97e83fb0a22019404280d5012a065e2ee88cd048a02d465940d584c2132c97e408584c2017c12d92fd07f60ef4051851100ca08dc24e808501aa08fc4468bf31aaa065c1868c22847f098405180650a224bf41de83fb04b608dc24e808501aa1a641e085ad009e543c1c587e910b6160c89d423780be08dc2ee8094846f017c4468bf31aaa3d6406a8c23269e08da0cbc19709ad08de1868cc883f708e401941cd86d61f7c3ab936525764eec0bc409789c6025a0e2d06d064506ae27e84f71d1d065e38691a081af0a5458c40ad815a035a0b8ca9b02e22a620b6ca9b121505669b2811681e728a40e2806f16490336170879a809f00cc97e9145077a44fc1bf8feb1a22422c0fd804f019a42fc0469263192e44b422d90fd006203ca066d2fd00ba0f048a186711a2200e40418221228e191c7f591450a16451c8a2912d0d4a2d5c0bb815919a200042d694f7177a092c9a180cc82b72f0c32d4159a25a42fc2b8808d23fe216442f91df0e9608fca1a8df1064a43f4207845a80673e0c7b38f411efa00cc2898da10fd2441400341298b822cca084c78d04c202f207ace190626095ca7640cd81ea160406640f585420c7c07a95b301be071a066c2a104c204246638cc91146496c65b8c87195e0e9494686132aaa4e6ca7b83ad019a1162084c2a1008e09840378129026604247a481c682130a840f090310212063c4938cc305ee3332094cc13035e3052084c1e102ae056c3b68ccd1072499207ac2a104c22f7c5f0831f035e1e345ee40df80de0a54182810f01ea042406f834502b204a413082a1063e116c1bd81b909d230ec61e81af187d04a60f0806f025105660f0806f0f1a0c7c1508129982e04cc0ab8769247e1efc09440df80de060c14a810f01bd04a61668257173d037e06f81128213060c0f0805f069605b410281b3264903d61a88295030601bc1db80df846e001a062c6472a92530423940898b4215e202fc00100be314c04480df00be03d46298b3d018a317c63388a3025102260628c5f01ea2cf402f80890212319c451938318c90426a06805e8113017c15c81c701ea056462e8b3d00de07848fe8c5318d203d40ac8c5d0162031462f8135167a01bc0f0805f120e1d4c3a787570eda1f0c401887112263a5c0d5810918ce2f2420183c918ca2dec1618c010b1e4c6c9fe85470a960d643148089277215bc02887b681bf12dc15940c598a6031402f91ed082635541ca83f918ba037c0e380f500fe12bc6308c692a0220a440385d30253100c63240df80be5034633805f000203d49c18c65167a496c0cb40c59802017c07a8b3d00fe00040e68fa503c204cc06f80c502fa2e1c123874f249231a46308129038d091e07a805f039a00040f091fd032f133c62e417d815e035c0b5c7530e9e1f0c91f82cc82b3133c02f412982d230041ac80f51046038499580b1078a2ea462e40c5826603d40f08359020e055c3b4923f0f7e0b340628b8681bf017c2578c52818b03d40f0810702ae1da4411805f00fe318463480df1792049c0948121038e3b4c06281691222540499580e1184e104c1e280b102fa0e4c62e40df8ee2221c3b7886d0ed648f402f807f18c20ccc0e39383281a31941368c6680bf314c0e6800101ea318c0f4805f18ba47f48e0883b1d56319c06f930301f6000407a8eab18ce18bc0f488b12aba0a6c3078c690636500c9d68c6081bf03d463181e91a8e1364634849d0565017e06f8c6301ea2cf400083fb18ca06bc633805f170e07340f48905120e05ac7998283107220ec0d980ad01561db48e0815f02b2034c1749509098e00c47d08f971b42144c3f2804d02121c7a0b5c0f5167a00041fd8c65035e319c0e69303138218bcaa295a10286104c9f28c6102e62cac634956f1361037e1fd8c6501ea318c0e68b3d000207a4482839507760e941f583bd18be4c0c7cb8f9f1f423e6c09a84511e66144c2a3856f0c4620ec06f83c680bf05ac631800101ea241c4828c650126314c981805f1016174c62e83a504e905ae00080f5015e1d649c68b3c81271644057835b03d23ccc141934d1b4e0a2441a884100ce01ac91f92670a5615c4046802301260594a624023852203846e880230f1d0596057816480bf0e54632859101ea02bc1ad8c630e0a07a44838001048e09d47998283269a0a2441a935500ce01ac91f92670a562c4c0cb805f02d6038213ac00118ca03d463193031aaa30044988b3c848f00041ca80f5015e318c632870503d22414483824708a64c0c3178d5527ca30046308f2102d213b2123c591015e0d6c38281e91e660a0c9a68289106a4d54035809d247e499c295857100be03840b2c16702ca091a03bc571011a00ac03b85690e6e1cec8ef8789220a09d4a0542c381ea319459e925b0586319c1508b7a8587000416180f5039a532463242c391fe03f428f8b5485735424ab882328567153c41942af8472001a150cdb905410a9e037814a8543182462a86850d0e)) (q (ReplayFast.packedGroup 6 0x1d52042c0ad054202145ed80851a1e2f240568225010a2f740f487052a12252c9b287db0eda028c99181b3000212745ee846502ae041c67081a317b1028e0518000815b2f245ee8be112660002042c22517ba499442087e104ae2f244a58bf317ba089412b8bc91bb2499442087e1015a252c1748133293a04e49ed80850d92043209cd27300161ea2099cbc9044a3b9c36488ae815b2f74112926510821f8412b8bc912960a845f9406980d202b2097c13302d502fe31791b127a502ee5ee8a29017e11a433a8be080ef252c3ef8809263615bc01594bb08ba148c022850b01621f5c3e580bb176e377c03b812f0f762aca061c00f006501060278032806f1e340fb89990e360104a0683190072030c01b8433276e20fc02580e9ab064542061c1c700020c5c18c80e904ae04e45b982250186052a09cc3b701be03c2074cb59076e2c82020c23900024bf418c82e901d2001c0208139281a071c0a3818b04ae052c5d78b73026605f209cd40d1ab10106174804103822cb40f0813302ae095c3b7943f1629010602082e9027209d4099891304ae1da415d8236827330244988c2a81d30c5c09c40e78b1e2d32065c04b1591013e00792fc807b0fc429b4039aa9a184c304935b17e600f444c81d726b612bc1fc954d0c12184c2f684bb0d32071c02f800100721f6c3de804f051a2f62027d257026a08bc0bb8ab3196100f6aa6803d0f1a4bf4309860917e607ea01ec4b70b9e3d84aa64039a3ee545c11740358b224b72017c535005e1502007c00f007203a403284d5009e50940059263052a00f422d87e50fd21ebc09e845b0016543c01a8287031e10b47e38fd501963fb201ac0352372039c7ea9103220a42ba09ec065009e00d41be8fe921f642f407386e4825b0a240a28367140904ae31e8b2f06223692074cc97001d00e60078c970071014612282f9053500e601c800f09aa1fc40288d111232183c0234053827a0be40964051801e00e426a82650fe2146c68881d5001609344878299291a223201ec04f2a1e4b5c22d401f88b62c2c074864b20dd003e01c83e70106088468894b100a6003c0028203003e10f421d82c10bd200f41498d55089900f600282c10bd2080c01c949d050a10ac0ea82530bc6056c9cd86eb26ee12c200fc3e7044200e4688800f003e0f0410180052962014c15a8127028200f437486e308be4b8437186e900a2094c3c683f924fa0ed444685eb085e00040e394d129360b3c1098a3d181e2aca028cbbd02da05749bf842f030900f60078005007252c468882b50282049c1f380830442007c1e08203052a014c032824b10ee1e3401e812b02da0a8c02886bf02ba061613993a904f5057653e827d032a3352028c16d025612742178ae7030a0f7c0ce94ff03ae0de41a9861900a205720c2c4fd07a6015c25f415d80ba34247b2864910022d5c2e585cd0452421a028c2b9042216ac231818506b638d42c880af28fa1be451a8ac304f23064028401f800a19c420d804b0495003e01c94b100a608841f3931f249613e400789c1003e19c2007c15d263e13e401c94b100a608841f3831f001e10c435f94f7276e12cc22f8d00801f01940ae831f0072492c178804f263e13e4110828f0a12088c152845b164208945f0854d001d088e02e80650072492c027931f0a12088401b9275147a060c000838b19a211a43f584ab04e5057698f84f9007252c40298d110442020c1f38d5502ba007e0d6801f091200dc93a8d4d14210576172815d00e6088c8ee400f9fe6003c006418980de0622175c24103a90b9e26981cc85c30c3c233813524ae113ca5f88b285bf334402f800101e203ec0f1830f07f232cc22e8bcd11fd0b7600080f100de2d6210bc3b117ae052c22e82248033006410b40d98032036216cc0191911036e00c80da800700640014099803202620cfc019033d0b5e00c8b54847b006411e403d803200f212fc01904bd0b4e00c846084a70064129426b803209aa00ec0190039064e00c8192849b0064126424b8032092a168c0191d0508ee00c823a859f0064a0f42cd803217e2165c01927ad0b2600c847a858f00643ce42c5803254ca161c0192a610ae600c89de83e700640f941d580320752159c0190e3906d600c81b4854f006462641a9803206a214dc019151d0a4600c8a88832300640c8418980320622098c01902610a2e00c8a248513006451b411d8032047208cc0190231045600c811481fb006407e42758032304a136c01919c9098600c891e84b700644904247803233b2122c019184108fe00c8b08846f00645cd422f80323332112c01917bd081600c8cb881f7006466740ef803203ba05ec4b7003203ec05e800b0c265094ac941cf8032012c0ea41cd803202f20e2c06300b9065e1d2816c82f3184c3f8416d803203ea0aed1bd05bd05661f582dc81ab0a5430b408581c605b200cc085000a0062031c001022e11a49da806f02ed0066042801925fa13542bb40198032100c130805f0b7e170c04280630b820ba400081c50aca0c6c9cb851b0c12096c06a822f27ba4fbc03780af11d6110c66540d5875609bc76f401984c200640424095a59a0f8a00cc0190635018e04a806304490256130809481470a9c590409580020214174805f02b2017c79c8001010a0ba404a832326ca07345ee834d0542) (ReplayFast.packedGroup 6 0x1c1c1a788e311c202fc5a6858f2636174c8fe810727fa3af4030808f0ade148c022806b0a922d44170807f169d02fe1fc806880c31f6443c87d706aa19f4030891c810709fc95981c3066d01a602f80390106008c5a98e2916b201a48f28fa5038e03944fe9513269e4f7424e80bf131d05169ee80928287004420e40838002017c180806980be00e416b81c116b22d4c91483e527ba2d1c03480828127024c5a9403982860a845ab8001007211a412b809391c6024a01cc03916a5050e01c82a11c510506150838c826f095c050412d826e0282095d2fd14c606645a4806f061600ca081c24706220a4206fc6130045034e02e8151018500d601a93288193107401140b982560c4417d812c816f3c8c11682272155029e0f280008143029c5cc823703622c5400081af173a01bc05081c703aa012c05b8df516fe037c17c80230632030a05bc1cd014f075458a8037173a000411b80a7036102860d8823703aa2c5400080a1173200dc5ce80a7a4b62e341fc8b9281432c540d881d5000201bc11b8705035e2e7415095651cb62e7c0ee934b171a2e5431780ed172e127c0b992e9082602c49758b92812f02bc6ea8a39048601bc1b34073815e16443d5923f0eae219c9c68525295e2a2a008c04b077600440ea4055824e4952008c3c104ae01cc00582a1012e05b43608003019201540698011033610bc0e980a7097d015612b80a102720ce404b816d0d8201cc0059255052a00ec150805f1b5e18f47d28631022201540cf841728b217140c6842f29e6554c05b8c2f02e102de8be91612a6a3ffa04bc2570782002c6d781390ab61c5405b857907f208cc38a82a1012e034a050c0730ab6124a039c00b0ab601cc02580a303aa080409c8daf077602e40818715016e02842bc41039b5e05b436080a181420e6205cd5a11aaa27040a1810280e7002c05183bb00e610ea048c531012202e2010c02103a904f616b805180a20c4417d8288811b00cca95808d045645648ab910125e2431a046d08f210641ec9789090809b299c026808d011e4302094c2c50252095208bc34d05bd042e50d87c12415034e0198a3d05b9024e16b88e10382024c58a40b5800e045c00040ab86a20372053c691033900be15f8022804f2d8400cc05f010e008c09380a705d2124444692f924920acc0ea801905ca1ba4823824c8033075409392f9049e006410a802705b60524017851b009e47549664027842a4a8c17182810402009c9c2809b04060af428340a7824e492412f888c8117489402f408389a6000c0b6406983aa53bc21080690a6a020caa28d55042a55e2041c587011501a6a77842100d255141d2823b011648242c383c3038606ec27e80832966359c0d0408b96ae11a40454069a9de108402f806916ae11a40ba89f50162022c6aa839508ba193c91d408b89a6017c190888d086227e42ee406983aa01a42c3879b04320f0c0d6825d011501a64de94ef0842075412884d300be355400c8215131e177417480cd17061074a5192b10caa0db2018c2e701fa000409e805f05ae1c24269830b04921f7c3ab87db0eda01bc06181eb030624942ee80b500d2034c0d980ab093a055ca79803100460c6c053810b2a8a1d0c12d82610e3d04f60008465040904ce0008465032100160028022821b02bc14141078b1e473a079c04f1ec5028e15280a28177014c1068000815b2db49e240a38292008a04fc02307120c2204ec04b08390096012833c810b4f3441b8879247a20d43e584a50cfe0d247778dc3055a49c410d802280cf0b5c37f81db0be60d440a38d50804708940118bcf0296019c5e483f917ae00dc5f08b2124b60002033c085044a1c1c0a5800100ce0d94011803913021b2454d40858fbe0004042933117c21f744368809029608945e78365013a2f5c0c985d30a1a01960328bcc813b008c1fc8bce810b008c01c8be3044a2f3c01183f9010a2f5a030c63f00c1019e5e7802307f2008c01c8be317ae02745f086fd00ce060c0a581e706aa02c4112858f12563af44c089350fbe1f5c3ee8757101221b48fe932d0ba61434015804527fe376c29187430f620e8430f81df24ad027637e814b17ae02c4042828b124a0b5a042c63d06ca5424042406797ae008c01c8be306861bf40a580b100460d9401c8067115e249458d408582961bf44a594bb15aa23d447b800100de00d2033c02303e212e494140358162163c38381e706aa1f7c3eb87dd0eae202443691fd07d24ff403385230afa15ec9d885530cf2213c03087b10c460e82011c14b010a075404e8023145200d4057822517ba2c9407981af12620d9c1418be11772150c38b83170175027601a808517ba07a4112870505422f8404e9355035e54549329401142a12742ac8478813b08945ee88df11ba27ac2348092806b008c042822517ba2de41508be1140606bc5874023804602145b940239642008c5ee81e9044a1a6438293552802500c7228bdd044a07a4382935524ca396c0768bb112622882011c023015e08942c88bdd0e0a2a540518ab50f5621c42958dd5188a16e41158229155e2f8418b80c280472f740f482250b2202bc1ad8705094a4f3401a86cd28fa248c41a884126aa027c04e857b247e237c46e81650a56008c4f540a3844a2f7441e80a324c9021612b80848147127468794e70d12))) (q (q (ReplayFast.packedGroup 6 0x7840224003802a000c1bb8005052a0ba490d83c3006a007437587b525f2069c003816d007e058c66b84bd0a360e941f8809304ae0ac40508fb5055600046078677004203f4078815502f6164437c87c8804301bc034401d878605b4ac983f307523ad4a7840078786024c01a86eb000e337c21d401580060f0c00a801d005a05b41d483f1004253c2016c125023e4adc9c28bd302d90076001801d0aca4f0c67581d4803b00541e18003000a0a54174924500be05040d388cb093a177450c80b4802b000c00282951259000e002829500060dd400a803b04ae49d40e483f304b100561e18005000600b400a801d006e0c5c1508035007a146c25f816d098a0e9c34682aa807b0a546de8006803b0f0c0018377005a001414a831f003a1fc4009804902c200f2024c51b056202f404a401d800a00540018035052a0ddc1ba80070092016403b8bbd273603fc1f9801c80ef0a5418f8077293a10eca539545006a00040e383511966334407d925b01e101de14a806107f2007202cc005028e044a024c2570005001e1c8800703a23de41548fbd04563d42003c007045640b484f4003802a075400183c30092498c929803b09ea1594916809f10ed012602f802d093a0ba42ee83c3072a00540018005052a159431e82a1006a0c6c31880590fe200a4024800702263c2c64f81511149016680c816c805b001414a809d000a0a5402c8015006a029418b82a1005a10f43f8851b002e31048d991b528be10dc3008e2100ee107a052c005002a016405286bf26ea3b3c3aa8cf702f218446258682814b00d414a85cf04ae00b403093f529f9016600a8005052a0164191831b0c6250ea04fc0f92249016602f8015000a0a54174803506460a8400183c3072a00b4024c34d06960b2c0fc845d15fd00b6006800702263c2c7198f8f17de327c2858151030d00560028295002a498c929803b07864adc27a92d90f36016412b802d01d2074c36e402d802a494c96c82570ac900561e18ed704ae0f0c76b8241256e334c923853f029e001414a8015093a0ba402f85dd0aca0a8401687f10a360aac00b868d085a1b0c46088d6805b0a841c88a0d203242540038071022600b471c8105141a012406287e5200a3be486a4061960e01841a3401587863b5c12b83c30f360b5492380590a7e001414a8565002a027693194f8802b001414a809d04c6046c21e87f10a360aac00a801704de1a340c0409d80be0f0c1ca8005052a0ba41fc8001042e071a049c2571dad023e148854d1515021692f814880ff4adc06640778dc6108a038c0cf000d01b61bd94f7292501ae1648011059901a60f0835b015e0402029c13d04ae028405c93cf06ce014a033c70526e1011641284da8083008c18c809c806300040ea803100c202840538035008204740998191054201a408a805d008a0c6418b81310046046409d87c701da20f403680ee8083075405080a7006a01bc033806900820c5c0354069806a0ba4182809d0045019e05081d50062018405384d3006a09b415c813500ce0ba404f813d112e0a9c034823f08620b449a384da80d302bc1ad80a702ce03843a784da80cf00c426982b900c200d41368135014201bc053815f0ede470426d40318142029c01a800100ce01a402f870906163b6c1b987df00621d5c15084db022a2334098406980ce18bc00080a1014e00d41508717261601a416c80650632008c03581150232073c37d82090cd604fc0a6807702623bbc0878071036a05fc07740778632008c150811501da03bc13488cb036901ae26d812f04e901a638b862f05d20194065867280cf018411740658c5e0044339871703a9018601c80a1014e00d400083111b3a3aac41d91c109b6046403081a900ca0644aa282d880cb3aac41c88190e024d2c05291c500ca0b62030cd9d02323aac41a8803247e20e4440846906221c047369339072a35540c8861f1d624d2a01cc0a70142164401a854d296a11a40004035800200d45a3806700ee00e4030806b16ad018638b83170c620044339403980c201dc0348067006a00e40008137165a07d40e382d701da070459b956116a24994057816f09d901ae01a813708d20904049406180ee0004033803504ae01845ab84690125018601a8b4700d600d412b80a100ee0b5c03086f900d2000403381f5007201fc0db88cf11a20a7c24e945f01c501fe01a825700fe0004033814480ff012c38b862f0cd6232c2ef947480ef019c5a94069807201a45ac406b8632050a034c00100ce07d401a82d716a6070447088e3279a021412b812d166d019e5a380350072000416b803716ae1bfc03484b9095a0fe40e381fd03822d640338b51169a008c33e81690b1e02c41388895165901a62e78034808b0ba418c8ef3004500d60348045281a00e45ac805f000201140e0806b038e01a431e8b4711c20b5c1fc80e7006901ae02f8061069e071a030c03916b100d616b88e303c64c9c1fc8035169901160e0804500d212e4034800116ae01145a3803926121b5c1fc81d504824f6c5ac805f05ae513c3ee886d0fbe20243ab87d7061e078c3e582d700be1c1c47188e1169a27f459b80b10b1e4c6c8fe810727fa3af40df808f0ade152403b861b26761cc2022cb4700722d64000805f00d22d5c0e382d7289e1f7443687df10121d5c3ed881903c6) (ReplayFast.packedGroup 6 0x6000800500121e3400380030022150c09b8035006209ac03b8919001a014c113859100e614aa000c009000e04dc002800900060044135807712321e340138591006a0d6c07582c300d2030c163854300ba0154000800f06f61c4435f81d703760b4c18e849d298e19dc0f693eb0165000602e85330186004451e842f122e08440378000801f00d4133805b00de029c01c93b300cd001e0038005000601ac00480110146146410780eb002e02445ad80d9038606ec012400d817600d2003c00900060014008826b008a01a416182c700d61e3400680f501b6027c036807525f2001a006c0a302da10f407b80850876031c9cd86eb26ee0262004c009000602f4001800b0012001400880a30a3209ac035820f0586005c1268b5b03960362004c003000a0044004800d008a0b0c024824a801b000c002801104d50026001800b000a00440518069008a09ac16382eb019a033c0424007a62a3c0a002c0070006012c0018007000a083c00b826b06ee0b4c28c8e43058e01ec26192931c2d001e00183c10006390c001807b001a00142b293c325f2514433482eb0012001c04a4009800a0bac2b286690c7a083c014801728a200d4004807b05d2150c103814f01c208c450681050f2e144c3ee808b2afe10fc70b400d8006159407c8005041e00a4004807b284e19a431e805f087a001c24e8a0d020a342c289920101821fac038881f269e11ca003c0030ab64a2c07b80fb01ce37740774003801e0034009800700061e3400e4013801e001c00980030045004e00180070026003400c813701d252ac48c80bf038a030a009c007005e000c0068019000e01dc48c8047000e000c01a801900ee0232003c00f00060034003847f0db600d40f787c12b661e3409b81830026006c14b80d7015e007c01087b51e7a02fc01391af0a96013200fd22701a60f5c0b6401b8026000c006800708fe1b6c09b801b244e03f43da81a707ae07ca009c00d000e011458692f9034e00648e581f2800f003c0068003000e006400d80f10026146c09b83c3003e1c5c339839702720194316939323aa022200fc007001a000c01a80190786006c07880171e7a04dc074801f06f606e49428087123202fc0cb802c803f00d428d80d5012649b448c8061017e54b200dc03500063cf400d80c308b6299ca95818f0552456c95e90ca8037048c06e4007809e003400180070036006403c8918803300cc00c401b801a000c00380190f1a006c01a8f3d01be03241e18197004e00d401680dd140202ec37c802b0452089c05c8073012d006e0628018800f003400c800301921e3405a8069008a006c03f801f06f61c4435f80e30d72015c03681d7037206f424e80f501ca081c04d83c5007600d40188591007a001c2958067006d00f633b8001013a0c4411e947f034900c601a8031020500eea29805c806f023c039401f800602d400d800d00fe003c01a80c90f1a00dc0528f3d001e00b407980dd016e1a94ad28c6b031e007a01bc019001e00ce91383c2803700340018069016a00643c6801b0e224e6c35c80570d0a034452c83a702d9006e00180c90036003c01f803501e6037450086a5016d00b6061845b00ba00b4a95818f13cd006e001800d0f1a006402280b5007a087c00d84ff0a7a1094068949d294e10e2015c59106b637bc003852b0d3e12140544027806a0144018802b0185006609b800d801a006400a8023a4c619c2006c019001a069c0278015078619c40f99593074e02b2006c02300320a8400a82eb0076030c016800d27da0d341a589e8804700540648019804e006400a80c300ba018c00a8023004e10c400a800f0186017c17581170019009e01180370046017c00a804f00660bac294800c8047009c011402184820a54010406184820182042c085004500c612080308173090405c40978482025a048c2950121028609480a080cb090403240838106008a07fc295021500e6120803881fb0a5412081aa81eb03d401140fb852a4f2a07cc241039d03c614a87f081df0a5414e40d18482034206dc0db004503b608880a081d3090412940e7a4fa0282072c20b0045038e8d0802281c30d8405040d384820d7a067c023050a0282066c0a10532008a062c24127f1030614a8448817f0a5417840bd852a495205ac2c1004502c614a8a1a815f0a5463a40a59c32008a04fc2770045027612081fe812b26240504093852a34c2043c295299d0206983802280ff09fc0114079856e008a03bc2b5004501a6101802280b3030405040498242008a022c201004500f6120821c804f013c013402b83120a42013c015007a049c013805d0066060c01a829508b600ac533950f281d00ae97c820104064adc96d802b29424a8c15b828104be483a01ec03500be0114040888d06160c3401e80dc808b08041018015006a011415f82b5011a00ae1e192b725b6056403f400d9fd200ac0064045802a00fa006cfe9217a003489d912d1b02142c77a403f805a000201ec3411c5a3d64524403b80be0bfc01a4037810e017a016c0d308b500560018b85002900863f8926324d24f0400992f903b10056016802109720052010c003039a173c010402d800607340108003006e0ddc1ba800509ca0a5403c4021800607342b2940d0aca0a840018005052a2bbc1574015839a000e0278002800f)) (q (ReplayFast.packedGroup 2 0xc2c3188083147e03b41a1808101ba01640504005806a000c0008005026e032c020807d000e489ca23804305b200d401c8235021a054a003c04f01ba03cc48c86a500f202da002c05f05ce04aa001c001002a032c56482eb1c861234162839f0142005c29981cb13820d72000c0030016001c00080bd0005) (q (ReplayFast.packedGroup 1 0x401a800516760c1405880ff0542032c4ed80ab191900160008003000a3234150810916c100160228035009e000c00080050f1a03a402f8b6117fe) (ReplayFast.packedGroup 0 0x1009e000c0fd804f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30596 : (runProg 6 (evenMask 217) (s30596,get4 s30596 0) p30596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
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
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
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
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [20, 57] [30] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z6989 u70 70) u94 94),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R (R Z4936 u76 76) u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2065 104),(R (R Z5599 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z2994 106),(R Z6304 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3860,(R Z7306 u85 85),(R Z190 u84 84)⟩,⟨Z1264,(R Z5046 u76 76),Z1264,Z1264⟩,⟨Z2318,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4500,Z7575,(R u65 Z450 65)⟩,⟨Z1406,Z5185,Z1406,Z1406⟩,⟨(R u113 Z2532 113),Z5942,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6655 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z4821,(R Z7731 u94 94),Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5443,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6092 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3462,(R Z6824 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,(R Z7031 u70 70),(R u65 Z28 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4974 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2110 106),Z5650,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R (R Z6344 u85 85) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3885,(R (R Z7357 u98 98) u108 108),(R Z268 u22 22)⟩,⟨Z1298,(R Z5069 u84 84),Z1298,Z1298⟩,⟨Z2352,(R Z5783 u36 36),Z2352,Z2352⟩,⟨Z3188,(R Z6531 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z495 106),Z4639,(R Z7624 u108 108),(R u106 Z495 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5226 u38 38) u84 84) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2596 49),(R Z5986 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,(R Z6686 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),(R Z4864 u36 36),(R Z7845 u108 108),(R Z719 u70 70)⟩,⟨(R Z1789 u36 36),Z5484,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6126 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3525,(R (R Z6876 u108 108) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z7095,(R u1 Z90 1)⟩,⟨Z1129,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1129,Z1129⟩,⟨Z2191,(R (R Z5679 u38 38) u102 102),Z2191,Z2191⟩,⟨Z3074,Z6428,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z340 79),(R Z4092 u76 76),(R Z7426 u85 85),(R u79 Z340 79)⟩,⟨(R Z1337 u94 94),(R (R Z5118 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R (R Z5808 u38 38) u102 102),Z2401,Z2401⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6559 u98 98),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R (R Z7647 u98 98) u108 108),(R u79 Z555 79)⟩,⟨Z1503,(R Z5265 u84 84),Z1503,Z1503⟩,⟨Z2645,(R Z6022 u118 118),Z2645,Z2645⟩,⟨Z3359,(R Z6719 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z4896,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1863 104),Z5528,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6159,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3574,(R Z6929 u70 70),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R (R Z7126 u94 94) u118 118),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5016 u36 36) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2241,(R (R Z5720 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3106,Z6458,Z3106,Z3106⟩⟩,⟨⟨Z406,(R (R (R Z4217 u38 38) u84 84) u102 102),(R Z7462 u85 85),Z406⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨(R u104 Z2494 104),Z5858,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),Z6590,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z591,Z4766,(R (R Z7693 u94 94) u98 98),Z591⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),(R (R Z6060 u70 70) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3415,(R Z6774 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z763 15),(R Z4916 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R (R Z5557 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6255 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3619,(R Z6967 u70 70),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R (R Z6998 u70 70) u98 98),(R u1 Z7 1)⟩,⟨Z922,(R (R (R Z4957 u38 38) u76 76) u102 102),Z922,Z922⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5608 u36 36) u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R (R Z6311 u85 85) u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R Z7332 u94 94),(R u1 Z195 1)⟩,⟨Z1274,(R Z5051 u76 76),Z1274,Z1274⟩,⟨Z2328,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6512 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R (R Z4520 u38 38) u102 102),(R Z7579 u94 94),Z460⟩,⟨Z1410,Z5190,Z1410,Z1410⟩,⟨Z2541,(R Z5956 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z6663,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z682,Z4833,(R (R Z7757 u98 98) u118 118),Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z6098 u70 70),Z2806,Z2806⟩,⟨Z3467,(R Z6830 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7035 u70 70),Z35⟩,⟨Z979,(R Z4978 u76 76),Z979,Z979⟩,⟨Z2125,Z5658,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6348 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4020,(R Z7395 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5788 u36 36),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3197,(R Z6536 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z505 106),Z4693,Z7631,(R u106 Z505 106)⟩,⟨Z1454,(R Z5236 u84 84),Z1454,Z1454⟩,⟨(R u49 Z2608 49),(R Z5991 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3322,(R Z6695 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4872 u38 38) u102 102),Z7850,(R (R Z723 u70 70) u94 94)⟩,⟨Z1798,Z5504,Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R Z6131 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3540,(R Z6883 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,Z7104,(R u1 Z101 1)⟩,⟨(R Z1151 u24 24),(R Z5000 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2203,Z5703,Z2203,Z2203⟩,⟨Z3086,Z6438,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4111 u76 76),(R (R Z7432 u85 85) u118 118),(R u79 Z346 79)⟩,⟨Z1362,Z5127,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5812 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3236 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z569,(R Z4745 u76 76),(R Z7678 u108 108),Z569⟩,⟨Z1510,(R (R Z5273 u36 36) u84 84),Z1510,Z1510⟩,⟨Z2658,(R Z6030 u70 70),Z2658,Z2658⟩,⟨Z3376,(R Z6727 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z750 79),Z4900,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R (R Z5533 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2917 49),(R Z6163 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3579,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z147,Z3827,(R Z7143 u118 118),Z147⟩,⟨Z1236,(R (R Z5020 u36 36) u76 76),Z1236,Z1236⟩,⟨Z2261,(R (R Z5724 u38 38) u102 102),Z2261,Z2261⟩,⟨Z3115,Z6472,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R Z4244 u84 84),(R (R Z7466 u85 85) u118 118),(R u1 Z415 1)⟩,⟨Z1394,(R Z5153 u36 36),Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z5862,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z6600,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7704 u94 94),(R u15 Z622 15)⟩,⟨Z1619,(R Z5309 u84 84),Z1619,Z1619⟩,⟨(R Z2699 u84 84),(R Z6067 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3432,(R (R Z6782 u85 85) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R Z4920 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),Z5573,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6272,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3635,(R (R Z6971 u70 70) u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,(R (R Z7014 u70 70) u118 118),(R u1 Z18 1)⟩,⟨Z940,(R Z4964 u76 76),Z940,Z940⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5621 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3008 106),(R Z6320 u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,Z7342,(R u1 Z206 1)⟩,⟨(R Z1286 u81 81),(R Z5055 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2339,(R Z5763 u36 36),Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z6520 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z480,(R (R Z4604 u38 38) u102 102),(R Z7585 u94 94),Z480⟩,⟨Z1414,(R Z5210 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2546 49),Z5968,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6672,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,Z4844,(R (R Z7762 u98 98) u108 108),Z689⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5469 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2815 63),Z6108,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3506,(R Z6836 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7063 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2172 106),Z5662,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),(R Z6407 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),(R (R Z7412 u85 85) u94 94),(R u15 Z309 15)⟩,⟨(R u82 Z1316 82),Z5103,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2378,(R (R Z5794 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3201,(R Z6546 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z517 15),Z4712,(R Z7635 u94 94),(R u15 Z517 15)⟩,⟨Z1470,(R Z5245 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z6000,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,(R Z6703 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),Z4878,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,Z5516,Z1812,Z1812⟩,⟨Z2870,Z6139,Z2870,Z2870⟩,⟨Z3557,(R (R Z6890 u70 70) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7114,(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R Z5006 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,Z5707,Z2214,Z2214⟩,⟨Z3092,Z6446,Z3092,Z3092⟩⟩,⟨⟨Z364,(R Z4123 u84 84),(R (R (R Z7439 u85 85) u94 94) u108 108),Z364⟩,⟨Z1370,Z5135,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5816 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6571,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z580,(R Z4750 u76 76),Z7682,Z580⟩,⟨Z1519,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1519,Z1519⟩,⟨(R Z2670 u36 36),(R Z6040 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3393,Z6735,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4904 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z5545 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6236 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3595,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z162,Z3831,(R (R Z7165 u108 108) u118 118),Z162⟩,⟨Z1247,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1247,Z1247⟩,⟨(R Z2267 u36 36),Z5740,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3121 u108 108),Z6480,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z429,Z4360,(R (R (R Z7481 u85 85) u108 108) u118 118),Z429⟩,⟨Z1398,(R (R Z5157 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z5871,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6615,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4799,(R (R Z7723 u94 94) u108 108),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z5419,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6080 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3437,Z6806,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),Z5585,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2976,Z6282,Z2976,Z2976⟩,⟨Z3642,(R Z6978 u70 70),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R (R Z7027 u70 70) u108 108),(R u65 Z23 65)⟩,⟨Z962,(R Z4968 u76 76),Z962,Z962⟩,⟨(R Z2104 u42 42),Z5639,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R Z6336 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R Z7349 u94 94),(R u65 Z238 65)⟩,⟨Z1291,(R Z5061 u84 84),Z1291,Z1291⟩,⟨Z2345,(R Z5778 u36 36),Z2345,Z2345⟩,⟨Z3177,(R (R Z6525 u94 94) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4620 u38 38) u102 102),(R Z7594 u98 98),(R Z484 u42 42)⟩,⟨Z1433,(R Z5222 u84 84),Z1433,Z1433⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5981,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3299 127),(R Z6680 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,Z4854,(R (R Z7768 u98 98) u118 118),Z695⟩,⟨Z1783,(R (R Z5477 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u63 Z2826 63),Z6120,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3517,(R (R Z6846 u98 98) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3760,(R (R Z7072 u85 85) u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1038,(R Z4989 u76 76),Z1038,Z1038⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5674 u38 38) u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z6412 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4081 u36 36) u76 76),(R (R Z7421 u85 85) u118 118),(R u15 Z320 15)⟩,⟨Z1324,Z5111,Z1324,Z1324⟩,⟨(R u106 Z2387 106),(R (R Z5804 u38 38) u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6552 u98 98) u108 108),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z4731,(R Z7640 u94 94),(R u15 Z525 15)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5257 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z6712 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4891,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5520,Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6152 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3563,(R Z6900 u70 70),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7119 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5011 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2236 u108 108),(R Z5715 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R Z6452 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4176,(R (R (R Z7448 u85 85) u98 98) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5139 u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2476 u40 40),Z5833,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6583 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z587,Z4757,Z7686,Z587⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,(R Z6052 u70 70),Z2684,Z2684⟩,⟨Z3399,Z6744,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),(R Z4910 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R (R Z5553 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),Z6248,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3615,(R (R Z6961 u70 70) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3847,(R Z7172 u118 118),(R Z166 u36 36)⟩,⟨Z1257,(R Z5032 u76 76),Z1257,Z1257⟩,⟨Z2303,Z5749,Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6490,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4436 u38 38) u102 102),(R (R Z7488 u85 85) u118 118),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z5162 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2527 113),(R Z5915 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6620,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4814,(R Z7727 u94 94),(R u79 Z656 79)⟩,⟨(R u88 Z1652 88),Z5430,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6087 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3455,Z6817,Z3455,Z3455⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4932 u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z2061 104),Z5594,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2989 u42 42),Z6292,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3651,(R (R (R Z6982 u70 70) u94 94) u98 98),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R (R Z6990 u70 70) u94 94) u118 118),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z908 82) 86),(R Z4952 u76 76),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2073 104),Z5605,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2995,(R (R Z6306 u85 85) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3861,Z7320,(R (R Z192 u76 76) u84 84)⟩,⟨Z1265,(R Z5047 u76 76),Z1265,Z1265⟩,⟨Z2319,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6500 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R Z7576 u118 118),(R u65 Z452 65)⟩,⟨Z1407,Z5187,Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z5950,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z6656 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,Z4823,(R (R Z7732 u94 94) u118 118),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5445 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6094 u70 70) u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3463,(R Z6827 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7032 u70 70) u118 118),(R u65 Z30 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4975 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2112 106),Z5652,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3030 63),(R Z6345 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3886,(R (R Z7360 u98 98) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1300,(R Z5071 u84 84),Z1300,Z1300⟩,⟨Z2358,(R Z5784 u36 36),Z2358,Z2358⟩,⟨Z3194,(R Z6532 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z502,Z4644,(R (R Z7625 u108 108) u118 118),Z502⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5231 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),(R Z5987 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z6688 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u94 94),(R Z4866 u36 36),(R (R Z7846 u108 108) u118 118),(R Z720 u94 94)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R Z6127 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3536,(R Z6879 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7096 u94 94),(R u1 Z91 1)⟩,⟨Z1141,(R Z4996 u76 76),Z1141,Z1141⟩,⟨Z2192,Z5696,Z2192,Z2192⟩,⟨Z3079,(R Z6430 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),(R (R Z7429 u85 85) u108 108),(R u79 Z341 79)⟩,⟨Z1341,Z5123,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5809 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6560 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4740 u76 76),(R Z7649 u98 98),(R u79 Z556 79)⟩,⟨Z1504,(R Z5266 u84 84),Z1504,Z1504⟩,⟨Z2647,(R Z6023 u118 118),Z2647,Z2647⟩,⟨Z3372,(R (R Z6720 u70 70) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5529,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6160,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3575,(R Z6931 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3820,(R Z7127 u94 94),Z139⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5017 u36 36) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2248,(R (R Z5721 u38 38) u102 102),Z2248,Z2248⟩,⟨Z3108,Z6460,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4219 u38 38) u84 84) u102 102),(R (R Z7463 u85 85) u108 108),(R u1 Z408 1)⟩,⟨Z1390,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1390,Z1390⟩,⟨(R u104 Z2495 104),Z5859,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3254 127),Z6591,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4767,(R (R Z7694 u94 94) u98 98),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5303 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u84 84),(R (R Z6062 u70 70) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3417,(R Z6777 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z764 15),(R Z4917 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,(R (R Z5558 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z6256 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3620,(R Z6968 u70 70),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R (R (R Z6999 u70 70) u98 98) u118 118),(R u1 Z8 1)⟩,⟨Z924,(R Z4958 u76 76),Z924,Z924⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5613 u36 36),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3004,(R (R Z6312 u85 85) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z199 1),Z3866,(R Z7333 u98 98),(R u1 Z199 1)⟩,⟨(R Z1282 u81 81),(R Z5052 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2329,(R (R (R Z5759 u36 36) u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R (R Z6514 u94 94) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z462,(R (R (R Z4556 u36 36) u38 38) u102 102),(R Z7580 u94 94),Z462⟩,⟨Z1411,Z5191,Z1411,Z1411⟩,⟨(R u49 Z2542 49),Z5958,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z6664,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z683,Z4835,(R Z7758 u98 98),Z683⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5463,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2808 63),(R Z6099 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3498,(R Z6833 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7036 u70 70) u118 118),(R u1 Z36 1)⟩,⟨Z980,(R Z4979 u76 76),Z980,Z980⟩,⟨Z2135,Z5659,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6402,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4032,Z7396,(R u15 Z302 15)⟩,⟨(R Z1310 u18 18),(R (R Z5093 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5790 u38 38) u102 102),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3198,(R Z6538 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z506 u76 76),Z4696,(R Z7632 u118 118),(R Z506 u76 76)⟩,⟨Z1464,(R (R Z5237 u36 36) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2609 49),(R Z5992 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,(R Z6696 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4873 u38 38) u102 102),(R Z7851 u118 118),(R u15 Z727 15)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨Z2855,(R Z6132 u98 98),Z2855,Z2855⟩,⟨Z3542,(R (R Z6886 u70 70) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7105 u118 118),(R u1 Z102 1)⟩,⟨(R Z1153 u24 24),(R Z5001 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,Z5704,Z2204,Z2204⟩,⟨Z3087,Z6440,Z3087,Z3087⟩⟩,⟨⟨Z349,(R Z4112 u76 76),(R Z7433 u85 85),Z349⟩,⟨Z1364,(R Z5128 u36 36),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5813 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6566 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z574,(R Z4746 u76 76),(R Z7679 u108 108),Z574⟩,⟨Z1512,(R (R Z5275 u36 36) u84 84),Z1512,Z1512⟩,⟨Z2660,(R Z6031 u70 70),Z2660,Z2660⟩,⟨Z3378,(R Z6728 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),Z4901,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1887,Z5540,Z1887,Z1887⟩,⟨(R u49 Z2920 49),(R Z6164 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3589,(R (R (R Z6936 u70 70) u85 85) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R Z7161 u118 118),Z152⟩,⟨Z1238,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1238,Z1238⟩,⟨(R (R Z2263 u36 36) u42 42),Z5728,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3118 u108 108),(R Z6474 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4336 u38 38) u102 102),(R Z7467 u85 85),(R u1 Z420 1)⟩,⟨Z1395,(R Z5154 u36 36),Z1395,Z1395⟩,⟨(R u49 Z2511 49),Z5864,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6608,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4779 u84 84),(R (R Z7707 u94 94) u108 108),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R Z5310 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z6068 u70 70),Z2700,Z2700⟩,⟨Z3433,(R Z6785 u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4923 u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),Z5576,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,(R Z6276 u108 108),Z2961,Z2961⟩,⟨Z3637,(R (R Z6972 u70 70) u98 98),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R Z7015 u70 70),(R u65 Z19 65)⟩,⟨Z941,(R Z4965 u76 76),Z941,Z941⟩,⟨Z2083,(R (R Z5622 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u106 Z3010 106),(R Z6328 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R (R Z7343 u94 94) u98 98),(R u1 Z211 1)⟩,⟨(R Z1287 u81 81),(R Z5056 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2340,(R Z5766 u36 36),Z2340,Z2340⟩,⟨(R u127 Z3165 127),(R Z6521 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4608 u38 38) u102 102),(R (R Z7586 u94 94) u118 118),(R Z481 u42 42)⟩,⟨Z1421,(R Z5211 u84 84),Z1421,Z1421⟩,⟨(R u49 Z2547 49),(R Z5970 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R Z6674 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z690,Z4846,(R (R Z7764 u98 98) u118 118),Z690⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5473 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2820 63),(R Z6110 u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3508,(R (R Z6837 u94 94) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7066 u118 118),(R u1 Z42 1)⟩,⟨(R Z995 u24 24),(R Z4985 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2181 106),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3056 127),(R Z6408 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4068 u76 76),(R (R Z7413 u85 85) u98 98),(R u15 Z315 15)⟩,⟨Z1318,Z5104,Z1318,Z1318⟩,⟨(R u106 Z2380 106),(R (R Z5795 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,(R Z6547 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),Z4713,(R Z7637 u94 94),(R u15 Z518 15)⟩,⟨Z1471,(R Z5246 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z6704 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,Z5517,Z1813,Z1813⟩,⟨(R Z2880 u40 40),Z6140,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3559,(R (R Z6891 u70 70) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R Z7116 u118 118),(R u65 Z116 65)⟩,⟨(R u88 Z1165 88),(R Z5008 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R (R (R Z5708 u36 36) u38 38) u102 102),Z2229,Z2229⟩,⟨Z3093,Z6448,Z3093,Z3093⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4135,(R (R Z7441 u85 85) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨(R u63 Z3245 63),Z6572,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z581,(R Z4751 u84 84),(R Z7683 u118 118),Z581⟩,⟨Z1553,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1553,Z1553⟩,⟨(R Z2671 u36 36),(R (R Z6042 u70 70) u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3394,Z6736,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),(R Z4906 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z5547 u36 36),Z1911,Z1911⟩,⟨(R u49 Z2929 49),Z6242,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3596,(R (R Z6945 u70 70) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3832,(R Z7166 u108 108),(R Z163 u36 36)⟩,⟨Z1251,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1251,Z1251⟩,⟨(R (R Z2268 u36 36) u42 42),Z5741,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3122 u108 108),Z6484,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4364,(R (R Z7482 u85 85) u108 108),(R u65 Z434 65)⟩,⟨Z1399,(R (R Z5159 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),Z6616,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4804 u38 38) u102 102),(R (R Z7724 u94 94) u108 108),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R (R Z5422 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6082 u70 70) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R Z6807 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2010 104),Z5587,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,(R Z6286 u118 118),Z2978,Z2978⟩,⟨Z3644,(R Z6979 u70 70),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R (R Z7028 u70 70) u108 108),(R u65 Z24 65)⟩,⟨Z963,(R (R Z4969 u36 36) u76 76),Z963,Z963⟩,⟨(R Z2105 u42 42),Z5643,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6338 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3882,(R Z7350 u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨Z1292,(R Z5062 u84 84),Z1292,Z1292⟩,⟨Z2347,(R Z5779 u36 36),Z2347,Z2347⟩,⟨Z3182,(R (R Z6526 u94 94) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z485 u42 42),Z4628,(R (R Z7595 u98 98) u118 118),(R Z485 u42 42)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5223 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5982,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3300 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z704,(R (R (R Z4859 u36 36) u38 38) u102 102),(R Z7796 u118 118),Z704⟩,⟨(R Z1786 u36 36),(R (R Z5478 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2829,Z6122,Z2829,Z2829⟩,⟨Z3521,(R Z6858 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3761,(R Z7074 u85 85),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1045 u22 22),(R Z4990 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z5676 u38 38) u102 102),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),Z6414,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7422 u85 85),(R u79 Z328 79)⟩,⟨(R u82 Z1328 82),Z5112,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2390,(R (R Z5805 u38 38) u102 102),Z2390,Z2390⟩,⟨(R Z3226 u94 94),(R Z6555 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R (R Z7641 u94 94) u118 118),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R (R Z5258 u36 36) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2634 113),Z6016,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3353,(R Z6713 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),Z4892,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),Z5521,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6155,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3564,(R Z6920 u70 70),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7120 u94 94),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R (R Z5012 u36 36) u38 38) u76 76) u102 102),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5716 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3097,(R Z6454 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4188,(R (R (R Z7451 u85 85) u98 98) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,Z5144,Z1382,Z1382⟩,⟨Z2477,Z5853,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z6584 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z588,(R (R Z4759 u38 38) u102 102),(R Z7687 u118 118),Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2687,(R Z6054 u70 70),Z2687,Z2687⟩,⟨Z3403,(R Z6746 u118 118),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4911 u36 36) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R (R Z5554 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6250 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3616,(R Z6962 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3848,(R Z7295 u85 85),(R Z167 u36 36)⟩,⟨Z1259,(R Z5034 u76 76),Z1259,Z1259⟩,⟨Z2304,Z5750,Z2304,Z2304⟩,⟨(R u63 Z3126 63),Z6492,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R Z7567 u94 94),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5163 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z5930,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6623 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4816 u36 36),(R (R Z7728 u94 94) u118 118),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),Z5431,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2755,(R Z6088 u70 70),Z2755,Z2755⟩,⟨Z3456,(R Z6818 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4933 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2062 104),Z5596,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2990 u42 42),(R Z6298 u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3661,(R (R Z6983 u70 70) u94 94),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R (R Z6991 u70 70) u94 94),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4953 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2074 104),Z5606,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z3001 106),(R (R Z6308 u85 85) u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3862,(R Z7321 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1267,(R Z5049 u76 76),Z1267,Z1267⟩,⟨Z2326,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6503 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R (R Z4517 u38 38) u102 102),Z7577,Z455⟩,⟨Z1408,Z5188,Z1408,Z1408⟩,⟨(R u113 Z2537 113),(R Z5954 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6659,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z676,Z4825,(R Z7740 u98 98),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5453,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6095 u70 70) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3464,Z6828,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7033 u70 70),(R u65 Z32 65)⟩,⟨(R Z969 u81 81),(R Z4976 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2113 106),(R Z5653 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3031 63),(R Z6346 u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3976 u76 76),(R Z7361 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1301,(R Z5072 u84 84),Z1301,Z1301⟩,⟨Z2364,(R Z5785 u36 36),Z2364,Z2364⟩,⟨Z3195,(R Z6534 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z503 106),Z4680,(R Z7626 u108 108),(R u106 Z503 106)⟩,⟨Z1447,(R Z5234 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2598 49),(R Z5988 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z6691,Z3320,Z3320⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4867 u36 36),(R Z7847 u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨Z1796,Z5495,Z1796,Z1796⟩,⟨(R u127 Z2849 127),(R Z6128 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3538,(R Z6881 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7097 u98 98),(R u1 Z92 1)⟩,⟨Z1142,(R Z4998 u76 76),Z1142,Z1142⟩,⟨Z2197,Z5700,Z2197,Z2197⟩,⟨Z3083,(R Z6432 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R Z7430 u85 85),(R u79 Z343 79)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5810 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6562 u98 98) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4741 u36 36) u76 76),(R (R Z7650 u98 98) u118 118),(R u79 Z557 79)⟩,⟨Z1506,(R Z5267 u84 84),Z1506,Z1506⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3373,(R (R Z6721 u70 70) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),Z4898,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2912,(R Z6161 u118 118),Z2912,Z2912⟩,⟨Z3577,(R (R Z6933 u70 70) u85 85),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R (R Z7135 u98 98) u118 118),Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5018 u36 36) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2249,(R (R Z5722 u38 38) u102 102),Z2249,Z2249⟩,⟨Z3110,Z6462,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7464 u85 85),(R u1 Z411 1)⟩,⟨Z1392,(R Z5151 u36 36),Z1392,Z1392⟩,⟨(R Z2503 u108 108),Z5860,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),(R Z6595 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4770 u84 84),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u15 Z619 15)⟩,⟨Z1606,(R Z5306 u84 84),Z1606,Z1606⟩,⟨(R Z2697 u84 84),(R (R Z6063 u70 70) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3418,Z6778,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),(R Z4918 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,Z5562,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6260,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3632,(R (R Z6969 u70 70) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R (R Z7000 u70 70) u98 98),(R u1 Z9 1)⟩,⟨Z925,(R Z4960 u76 76),Z925,Z925⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5615 u36 36),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6317 u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7338 u108 108),(R u1 Z200 1)⟩,⟨(R Z1283 u81 81),(R Z5053 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2330,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z6515 u94 94) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z465,(R (R Z4592 u38 38) u102 102),(R (R Z7583 u94 94) u108 108),Z465⟩,⟨Z1412,Z5192,Z1412,Z1412⟩,⟨(R u49 Z2543 49),Z5959,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z6667 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z685,Z4836,(R (R Z7760 u98 98) u108 108),Z685⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5464 u36 36) u38 38) u102 102),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2811 63),(R Z6100 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3501,(R (R Z6834 u94 94) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7055,(R u1 Z37 1)⟩,⟨Z990,(R Z4980 u76 76),Z990,Z990⟩,⟨(R u106 Z2168 106),Z5660,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),Z6404,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4036,(R Z7397 u118 118),(R u15 Z305 15)⟩,⟨Z1311,Z5098,Z1311,Z1311⟩,⟨(R u106 Z2375 106),(R (R Z5791 u38 38) u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3199,(R Z6539 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z512,Z4704,(R (R Z7633 u94 94) u98 98),Z512⟩,⟨Z1465,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z5996,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z6700,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4874 u38 38) u102 102),(R Z7852 u118 118),(R u15 Z728 15)⟩,⟨Z1800,Z5510,Z1800,Z1800⟩,⟨Z2859,Z6135,Z2859,Z2859⟩,⟨Z3543,(R Z6888 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R Z7107 u94 94),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R (R Z5002 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2205,Z5705,Z2205,Z2205⟩,⟨Z3088,(R Z6442 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z353,(R Z4116 u76 76),(R (R (R Z7434 u85 85) u94 94) u98 98),Z353⟩,⟨Z1366,(R (R Z5129 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5814 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),(R Z6567 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z578,(R Z4747 u76 76),(R (R Z7680 u108 108) u118 118),Z578⟩,⟨Z1513,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1513,Z1513⟩,⟨Z2665,(R Z6032 u70 70),Z2665,Z2665⟩,⟨Z3380,(R (R Z6729 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),Z4902,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z5541,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),Z6168,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3591,(R (R Z6938 u70 70) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z153,Z3829,(R Z7163 u108 108),Z153⟩,⟨Z1241,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1241,Z1241⟩,⟨(R (R Z2264 u36 36) u42 42),Z5731,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3119,(R Z6476 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z423 1),Z4340,(R Z7478 u85 85),(R u1 Z423 1)⟩,⟨Z1396,(R Z5155 u36 36),Z1396,Z1396⟩,⟨(R u49 Z2514 49),Z5869,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6611 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4780 u84 84),(R Z7711 u94 94),(R u15 Z632 15)⟩,⟨(R Z1628 u24 24),(R Z5312 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6078 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3434,(R (R Z6791 u85 85) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4924 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z5577,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,Z6279,Z2965,Z2965⟩,⟨Z3639,(R Z6976 u70 70),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R Z7025 u70 70) u118 118),(R u65 Z20 65)⟩,⟨Z960,(R Z4966 u76 76),Z960,Z960⟩,⟨Z2095,(R (R Z5623 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u106 Z3011 106),(R (R Z6330 u85 85) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R Z7344 u94 94),(R u1 Z213 1)⟩,⟨Z1288,(R Z5059 u84 84),Z1288,Z1288⟩,⟨Z2342,(R Z5775 u36 36),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6522 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4612 u38 38) u102 102),(R Z7587 u94 94),(R Z482 u42 42)⟩,⟨Z1424,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2549 49),Z5978,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R Z6675 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z691,(R Z4849 u36 36),(R (R Z7766 u98 98) u118 118),Z691⟩,⟨Z1765,(R (R Z5475 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u63 Z2823 63),(R Z6112 u85 85),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3510,(R Z6838 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7070 u85 85),(R u1 Z44 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4987 u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5671 u36 36),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z6410 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4072 u76 76),(R Z7415 u85 85),(R u15 Z317 15)⟩,⟨(R u82 Z1322 82),(R Z5105 u36 36),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2381 106),(R (R Z5802 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3215,(R Z6548 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),Z4716,(R (R Z7638 u94 94) u108 108),(R u15 Z519 15)⟩,⟨Z1492,(R Z5247 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2624 113),Z6008,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3328,Z6706,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z739 15),Z4889,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1814,Z5518,Z1814,Z1814⟩,⟨(R (R Z2882 u24 24) u40 40),Z6148,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3560,(R (R Z6896 u70 70) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7117,(R u65 Z117 65)⟩,⟨(R Z1181 u85 85),(R Z5009 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2230,(R Z5711 u36 36),Z2230,Z2230⟩,⟨Z3094,(R Z6449 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4156 u38 38) u102 102),(R (R Z7443 u85 85) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2466,Z5826,Z2466,Z2466⟩,⟨(R u63 Z3247 63),Z6579,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z585,Z4754,Z7684,Z585⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2678,(R (R Z6044 u70 70) u85 85),Z2678,Z2678⟩,⟨Z3395,(R Z6737 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),(R Z4907 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z5550 u36 36),Z1912,Z1912⟩,⟨(R u49 Z2930 49),Z6244,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3613,(R Z6959 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3842,(R Z7168 u118 118),(R Z164 u36 36)⟩,⟨Z1254,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1254,Z1254⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨(R Z3123 u108 108),(R Z6486 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4385 u38 38) u102 102),(R (R Z7486 u85 85) u118 118),(R u65 Z437 65)⟩,⟨Z1400,(R (R Z5160 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z5874,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6618,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4808,(R (R (R Z7725 u94 94) u108 108) u118 118),(R u79 Z647 79)⟩,⟨(R u88 Z1649 88),Z5423,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,(R Z6808 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4929 u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2013 104),(R (R Z5589 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2986 u42 42),(R Z6288 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3647,(R (R Z6980 u70 70) u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R (R (R Z7029 u70 70) u108 108) u118 118),(R u65 Z25 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z4970 u38 38) u76 76) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2107 u42 42),Z5648,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6340 u85 85),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z249,Z3883,(R (R Z7351 u94 94) u118 118),Z249⟩,⟨Z1294,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1294,Z1294⟩,⟨Z2348,(R Z5781 u36 36),Z2348,Z2348⟩,⟨Z3185,(R (R Z6527 u94 94) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z491,Z4636,(R Z7596 u98 98),Z491⟩,⟨(R Z1442 u84 84),(R Z5224 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2594,Z5984,Z2594,Z2594⟩,⟨Z3316,(R (R Z6683 u108 108) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z710,(R Z4862 u36 36),(R Z7817 u118 118),Z710⟩,⟨(R Z1787 u36 36),(R (R Z5479 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),Z6124,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3522,(R Z6869 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7080 u85 85) u118 118),Z88⟩,⟨(R Z1046 u22 22),(R Z4991 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z5677 u38 38) u102 102),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3071,Z6416,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7423 u85 85) u94 94),(R u79 Z331 79)⟩,⟨(R u82 Z1329 82),Z5114,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u106 Z2393 106),(R (R Z5806 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6556 u98 98),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4734 u76 76) u84 84),(R Z7642 u94 94),(R u79 Z550 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5259 u38 38) u84 84) u102 102),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2635 113),Z6018,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3355,(R Z6715 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),(R Z5522 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2892 88),Z6156,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3566,(R (R Z6921 u70 70) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R (R Z7123 u94 94) u108 108),(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R (R Z5013 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2238 u108 108),(R (R Z5717 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,(R Z6455 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4197 u84 84),(R (R Z7452 u85 85) u98 98),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1387,Z5145,Z1387,Z1387⟩,⟨(R Z2478 u40 40),Z5855,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z589,Z4763,(R (R Z7688 u94 94) u98 98),Z589⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5290 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2690,(R Z6056 u70 70),Z2690,Z2690⟩,⟨Z3412,Z6767,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),(R (R Z5555 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6252 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3617,(R Z6965 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3854,(R (R Z7296 u85 85) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1260,(R Z5044 u76 76),Z1260,Z1260⟩,⟨Z2313,Z5751,Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4460,(R Z7568 u98 98),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5164 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z5934 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6628,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4817 u38 38) u102 102),(R Z7729 u94 94),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R Z6090 u70 70),Z2764,Z2764⟩,⟨Z3458,(R Z6819 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4934 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2063 104),Z5597,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2991 u42 42),(R Z6300 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3666,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R (R (R Z6996 u70 70) u98 98) u108 108),(R u1 Z6 1)⟩,⟨Z917,(R Z4955 u76 76),Z917,Z917⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5607,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3002,(R (R Z6310 u85 85) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z194,Z3863,Z7326,Z194⟩,⟨Z1268,(R Z5050 u76 76),Z1268,Z1268⟩,⟨Z2327,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z6504 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R (R Z4519 u38 38) u102 102),(R (R Z7578 u94 94) u98 98),Z459⟩,⟨Z1409,Z5189,Z1409,Z1409⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5955 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3273 63),Z6660,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z679,(R (R Z4829 u38 38) u102 102),(R (R Z7746 u98 98) u118 118),Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6096 u70 70) u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3465,(R (R Z6829 u94 94) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3737,(R (R Z7034 u70 70) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨Z978,(R Z4977 u76 76),Z978,Z978⟩,⟨(R u106 Z2115 106),(R (R Z5654 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),(R Z6347 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4016 u38 38) u102 102),Z7369,(R (R Z272 u22 22) u38 38)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5787 u36 36),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3196,(R Z6535 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z504 106),Z4685,(R Z7630 u118 118),(R u106 Z504 106)⟩,⟨Z1452,(R Z5235 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2607 49),(R Z5990 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,Z6692,Z3321,Z3321⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4870 u38 38) u102 102),(R (R Z7848 u108 108) u118 118),(R (R Z722 u70 70) u94 94)⟩,⟨Z1797,Z5497,Z1797,Z1797⟩,⟨(R u127 Z2850 127),(R Z6130 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3539,Z6882,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R Z7102 u108 108),(R u1 Z100 1)⟩,⟨Z1148,(R Z4999 u76 76),Z1148,Z1148⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨Z3085,Z6436,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z344 79),(R Z4109 u76 76),(R Z7431 u85 85),(R u79 Z344 79)⟩,⟨Z1356,Z5126,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5811 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7651 u98 98),(R Z562 u76 76)⟩,⟨Z1507,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),Z1507,Z1507⟩,⟨Z2654,Z6028,Z2654,Z2654⟩,⟨Z3375,(R (R Z6726 u70 70) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),Z4899,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5532 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2914 49),(R Z6162 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3578,(R (R Z6934 u70 70) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3826,(R Z7136 u98 98),Z146⟩,⟨Z1235,(R (R Z5019 u36 36) u76 76),Z1235,Z1235⟩,⟨Z2252,(R (R Z5723 u38 38) u102 102),Z2252,Z2252⟩,⟨Z3112,Z6470,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),(R Z4240 u84 84),(R Z7465 u85 85),(R u1 Z414 1)⟩,⟨Z1393,(R Z5152 u36 36),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z5861,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6596 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4771 u84 84),(R (R Z7696 u94 94) u98 98),(R u15 Z621 15)⟩,⟨Z1618,(R Z5308 u84 84),Z1618,Z1618⟩,⟨(R Z2698 u84 84),(R (R Z6064 u70 70) u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3420,(R Z6781 u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),(R Z4919 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),Z5563,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),Z6264,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3633,(R Z6970 u70 70),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7008 u70 70),(R u1 Z12 1)⟩,⟨Z936,(R Z4962 u76 76),Z936,Z936⟩,⟨(R u104 Z2081 104),(R (R Z5619 u38 38) u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u106 Z3007 106),(R Z6319 u85 85),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7341 u118 118),(R u1 Z201 1)⟩,⟨(R Z1285 u81 81),(R Z5054 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2331,(R Z5762 u36 36),Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R (R Z6516 u94 94) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R (R Z4600 u38 38) u102 102),(R Z7584 u94 94),Z471⟩,⟨Z1413,(R Z5208 u84 84),Z1413,Z1413⟩,⟨(R u49 Z2544 49),Z5960,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z6668 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z688,(R (R Z4840 u38 38) u102 102),(R (R (R Z7761 u98 98) u108 108) u118 118),Z688⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5465 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6106,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3505,(R Z6835 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7057 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4981 u36 36) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u106 Z2169 106),Z5661,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3050 127),(R Z6405 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R Z7411 u85 85),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),Z5102,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2377,(R (R Z5792 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3200,(R Z6540 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z513 15),Z4708,(R Z7634 u94 94),(R u15 Z513 15)⟩,⟨Z1469,(R Z5243 u84 84),Z1469,Z1469⟩,⟨(R u113 Z2621 113),Z5999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,(R Z6702 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4875 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z5512 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2860,Z6136,Z2860,Z2860⟩,⟨Z3553,(R Z6889 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7108 u98 98),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,Z5706,Z2212,Z2212⟩,⟨Z3091,(R Z6444 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z354,(R Z4121 u84 84),(R (R Z7436 u85 85) u94 94),Z354⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5815 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6568 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,(R Z4749 u76 76),(R Z7681 u108 108),Z579⟩,⟨Z1516,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1516,Z1516⟩,⟨(R Z2668 u36 36),(R Z6038 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3392,(R Z6730 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),Z4903,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5542 u36 36) u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6234 u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3593,(R (R (R Z6941 u70 70) u85 85) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z158,Z3830,(R Z7164 u108 108),Z158⟩,⟨Z1242,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1242,Z1242⟩,⟨(R (R Z2266 u36 36) u42 42),Z5739,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3120 u108 108),Z6479,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4356,(R (R Z7480 u85 85) u108 108),(R u1 Z426 1)⟩,⟨Z1397,(R Z5156 u36 36),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z5870,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z6612 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4783 u84 84),(R Z7720 u94 94),(R u15 Z634 15)⟩,⟨Z1629,Z5418,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z6079 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3436,(R Z6792 u85 85),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4926 u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),Z5583,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2972,Z6280,Z2972,Z2972⟩,⟨Z3641,(R (R Z6977 u70 70) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7026 u70 70),(R u65 Z21 65)⟩,⟨Z961,(R Z4967 u76 76),Z961,Z961⟩,⟨Z2096,(R (R Z5624 u38 38) u102 102),Z2096,Z2096⟩,⟨Z3013,(R (R Z6332 u85 85) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R Z7348 u94 94) u108 108),(R u65 Z233 65)⟩,⟨Z1289,(R Z5060 u84 84),Z1289,Z1289⟩,⟨Z2344,(R Z5777 u36 36),Z2344,Z2344⟩,⟨Z3175,(R Z6524 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4616 u38 38) u102 102),(R (R Z7592 u98 98) u108 108),(R Z483 u42 42)⟩,⟨Z1427,(R Z5214 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2569 113),Z5980,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R Z6676 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z694,(R (R Z4850 u38 38) u102 102),(R Z7767 u98 98),Z694⟩,⟨Z1782,(R (R Z5476 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u63 Z2824 63),Z6118,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3512,(R (R Z6843 u98 98) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7071 u85 85) u94 94),(R u65 Z63 65)⟩,⟨Z1037,(R Z4988 u76 76),Z1037,Z1037⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5672 u38 38) u102 102),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3061 127),(R Z6411 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R (R Z7418 u85 85) u108 108),(R u15 Z318 15)⟩,⟨(R u82 Z1323 82),(R (R Z5106 u38 38) u102 102),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2386 106),(R (R Z5803 u38 38) u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3224 u118 118),(R (R Z6551 u98 98) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4720,(R Z7639 u94 94),(R u15 Z524 15)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z5249 u38 38) u84 84) u102 102),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2632 113),(R Z6012 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z6711 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,Z5519,Z1815,Z1815⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6150 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3561,(R (R Z6899 u70 70) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R (R Z7118 u94 94) u98 98),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5010 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2231,(R Z5714 u36 36),Z2231,Z2231⟩,⟨Z3095,(R Z6450 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4172,(R (R Z7445 u85 85) u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,(R Z5138 u36 36),Z1376,Z1376⟩,⟨Z2467,Z5832,Z2467,Z2467⟩,⟨(R u127 Z3248 127),Z6580,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,Z4756,(R Z7685 u118 118),Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,(R Z6050 u70 70),Z2681,Z2681⟩,⟨Z3397,(R Z6743 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z758,(R Z4909 u76 76),Z758,Z758⟩,⟨Z1913,(R (R Z5551 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u49 Z2932 49),Z6246,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3614,(R (R Z6960 u70 70) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3843,(R Z7170 u118 118),(R Z165 u36 36)⟩,⟨Z1256,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1256,Z1256⟩,⟨Z2300,Z5748,Z2300,Z2300⟩,⟨Z3124,(R Z6488 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4387 u38 38) u102 102),(R Z7487 u85 85),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z5161 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z5914 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z6619,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4813,(R (R Z7726 u94 94) u108 108),(R u79 Z648 79)⟩,⟨(R u88 Z1650 88),Z5428,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3454,(R Z6816 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4931 u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2029,Z5592,Z2029,Z2029⟩,⟨(R Z2988 u42 42),Z6290,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3649,(R Z6981 u70 70),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R (R Z7030 u70 70) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4973 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2108 u42 42),Z5649,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6342 u85 85) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,Z3884,(R Z7352 u94 94),Z258⟩,⟨Z1295,(R Z5068 u84 84),Z1295,Z1295⟩,⟨Z2351,(R Z5782 u36 36),Z2351,Z2351⟩,⟨Z3186,(R (R Z6528 u94 94) u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u106 Z492 106),Z4637,(R Z7610 u118 118),(R u106 Z492 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5225 u36 36) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2595 49),(R Z5985 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R (R Z6684 u108 108) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4863 u36 36),(R Z7843 u108 108),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1788 u36 36),(R (R Z5480 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6125 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3524,(R Z6875 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7081 u85 85),(R u1 Z89 1)⟩,⟨(R Z1048 u22 22),(R (R Z4992 u36 36) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R (R Z5678 u38 38) u102 102),Z2189,Z2189⟩,⟨Z3073,Z6420,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z7424 u85 85) u98 98),(R u79 Z335 79)⟩,⟨(R u82 Z1334 82),Z5115,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2398 u102 102),(R (R Z5807 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6558 u98 98),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4737 u76 76),(R Z7643 u98 98),(R u79 Z551 79)⟩,⟨Z1501,(R Z5264 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2636 113),Z6020,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,(R Z6718 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z4895,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,(R (R Z5523 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6158,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3572,(R (R Z6927 u70 70) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R Z7125 u94 94),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5015 u36 36) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2240 u108 108),(R (R Z5719 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,(R Z6456 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4199 u84 84),(R Z7453 u85 85),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨(R Z2479 u40 40),Z5857,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),Z6588,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z590,Z4765,(R (R (R Z7692 u94 94) u98 98) u108 108),Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5299 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2694,(R (R Z6058 u70 70) u94 94),Z2694,Z2694⟩,⟨Z3413,(R Z6768 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z762 15),(R Z4915 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),(R (R Z5556 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6254 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3618,(R (R Z6966 u70 70) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3858,(R Z7299 u85 85),(R Z189 u76 76)⟩,⟨Z1262,(R Z5045 u76 76),Z1262,Z1262⟩,⟨Z2317,Z5752,Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4464,Z7574,(R u65 Z449 65)⟩,⟨Z1405,Z5171,Z1405,Z1405⟩,⟨(R u113 Z2531 113),(R Z5935 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6654 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4818,(R (R Z7730 u94 94) u118 118),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5434 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6091 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3460,Z6820,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4935 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2064 104),(R Z5598 u36 36),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2992,(R Z6302 u85 85),Z2992,Z2992⟩,⟨Z3668,(R (R Z6988 u70 70) u94 94),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30596 ok30596)
