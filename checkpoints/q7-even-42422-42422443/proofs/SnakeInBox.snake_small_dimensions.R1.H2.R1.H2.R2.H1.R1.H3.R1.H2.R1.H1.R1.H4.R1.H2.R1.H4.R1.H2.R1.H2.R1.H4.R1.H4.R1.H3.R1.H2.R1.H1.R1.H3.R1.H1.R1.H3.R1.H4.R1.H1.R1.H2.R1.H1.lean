import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s39187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 6936804527508742930474) (lf 57349)) (node (lf 774711505958748292) (lf 92362466770984) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094341) (lf 891794096455729172) (lf 7047094341) (lf 7047094341)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549))) (node (node (lf 1400971) (lf 3359067) (lf 990900775847247920) (lf 1400971)) (node (lf 129205167038635) (lf 117659287601196) (lf 129205167038635) (lf 129205167038635)) (node (lf 663569) (lf 936842187357421610) (lf 663569) (lf 663569)) (node (lf 140753663541456) (lf 765693307761541140) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 846777892263657528) (lf 29139004465171)) (node (lf 33538661834789) (lf 1008922871206674484) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672326) (lf 111057050353732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 1098959680724336660) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569877) (lf 102264245534736) (lf 945870276460675140) (lf 51131384569877)) (node (lf 138001260109979) (lf 8855401042256591503444) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 6051198663690790535176) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 9002902910864219226148) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3522871) (lf 1098971775351947306) (lf 1204363)) (node (lf 127004935774343) (lf 8264961092519480180776) (lf 127004935774343) (lf 127004935774343)) (node (lf 981897982089117834) (lf 860288694903832612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108016365720617126) (lf 936823494653018120) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 94567664795780) (lf 3309923) (lf 115455969345584) (lf 94567664795780)) (node (lf 59927477723173) (lf 9298239971626505338924) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670224) (lf 114362027737136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 7305712375291212873748) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 1335348) (lf 909828286778523704) (lf 954848892909928580)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950549) (lf 134153237332036) (lf 16711950549) (lf 16711950549)) (node (lf 16846315707) (lf 765702103854563364) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832607389) (lf 9298239956233342550032) (lf 936857581124190278) (lf 14832607389)) (node (lf 68723570810909) (lf 9298240000213807661152) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 6567779555349635563528) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 1098968476817391652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3211591) (lf 990889780730806320) (lf 1220741)) (node (lf 57727112241161) (lf 8265105207707556298792) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254456089575492) (lf 765703202493775910) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 15772246187) (lf 8117504215927661133832) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 3277173) (lf 7748479285549995622450) (lf 26939175854089)) (node (lf 62125695688749) (lf 13825065006) (lf 62125695688749) (lf 62125695688749)) (node (lf 8929206034056162730178) (lf 936846585403932722) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 7674692292762348781588) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376969) (lf 16107462768) (lf 936852081955340348) (lf 12416376969)) (node (lf 135801968418983) (lf 116562057658446) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 945866978798223434) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 7305712384087305895972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 981870486713958428) (lf 111057923014730) (lf 1826971)) (node (lf 516155) (lf 860285394489851912) (lf 516155) (lf 516155)) (node (lf 141302345474257) (lf 8117315064743311228936) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293461) (lf 828753595465138214) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 909830483788398640) (lf 13356032135)) (node (lf 828755251310133384) (lf 837764092583641132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8191291231262545068174) (lf 990896932522786854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 7674584206371291693076) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3473789) (lf 936846586007912498) (lf 1543675923)) (node (lf 92484965266054652776169490) (lf 12482723892) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262509879364) (lf 105015709368376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 9002902902068126203924) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 8855193839290336739344) (lf 9002956967253887303740) (lf 3959660571)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 115461539561554) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 7674692301558441803812) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 9298113862040845713436) (lf 1098999263142936668) (lf 352291)) (node (lf 5302181895) (lf 74773770788872) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 891787497708060680) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 91266713714726) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 9002839863767970807850) (lf 155655)) (node (lf 1368103) (lf 819747494782468136) (lf 1368103) (lf 1368103)) (node (lf 1477237857751449668) (lf 945860935041040404) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16376438948) (lf 828737105206640648) (lf 16376438948) (lf 16376438948))) (node (node (lf 11476885643) (lf 3178845) (lf 936859778536783920) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 136350985551916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 93465468461098) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 81368424251412) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931262867980292) (lf 92369915904040) (lf 936849882932084792) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 1080981565829988404) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 122609505796164) (lf 16577650899) (lf 16577650899)) (node (lf 17249018041) (lf 6936723459416915230756) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478164998020038606868) (lf 116557896908816) (lf 1098992666072973380) (lf 10478164998020038606868)) (node (lf 9224227824150620029082) (lf 9150593983432754987092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 6567707497755597504520) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034801) (lf 909817291930681380) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3309881) (lf 909820590197129258) (lf 1597587)) (node (lf 8486322021408760414342) (lf 117659019165736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436432453) (lf 891817740586237988) (lf 5436432453) (lf 5436432453)) (node (lf 66528037642281) (lf 1098953083654275080) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3178861) (lf 1098999263142838320) (lf 1171471)) (node (lf 103915460059301) (lf 426030) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438020456222141603906) (lf 12818645040) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 9002812830075578630164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 12483584058) (lf 8117504242315940200504) (lf 1237139)) (node (lf 31339772796967) (lf 8855401025763917086774) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475983060) (lf 936857580520210502) (lf 136354475983060) (lf 136354475983060)) (node (lf 9298289549712696230074) (lf 846766893926055972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 8043537106642709839900) (lf 990900776652734534) (lf 270351)) (node (lf 11658900734476825231388) (lf 111063492976714) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827035) (lf 7674584199774221926408) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 828753594659766310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 846777889042399280) (lf 2617319431)) (node (lf 31338833158153) (lf 8855446054063609479208) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 860288695038050342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 8117513223126915891208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090458612408334) (lf 3375481) (lf 891810587452407858) (lf 10035389090458612408334)) (node (lf 26941055115281) (lf 15033172014) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929206034056095482002) (lf 97863514972210) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 9002857866071852417044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12416458901) (lf 16912769148) (lf 1098981670956597308) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 131955220676686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 122609103339594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 801730900873592868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 945870278205522000) (lf 8191210140627507527822)) (node (lf 1564855) (lf 105012487815176) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 765686706665242632) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 9002839861568947552294) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3227987) (lf 103361072824368) (lf 2751602697)) (node (lf 101166412513416) (lf 963864884029063212) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 91266713640998) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 738671709997269012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3383707) (lf 9002956961756329164850) (lf 5570453523)) (node (lf 133603213631667) (lf 13825065012) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804051) (lf 103360468910140) (lf 14832804051) (lf 14832804051)) (node (lf 16577650871) (lf 909808495837659156) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 7822194185559232315408) (lf 103361341620284) (lf 10537361547)) (node (lf 67624059232307) (lf 136354072559706) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057749) (lf 120959097700444) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 9002857874867945439268) (lf 2105591) (lf 2105591))) (node (node (lf 1400995) (lf 9150593952646429409308) (lf 1400995) (lf 1400995)) (node (lf 127007486173319) (lf 1098953083654496264) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 990866690986606600) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 846770192460939306) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 846770195413827626) (lf 1138821)) (node (lf 30239724199943) (lf 954855485616848936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 81370840555540) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 7453331357280361742344) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021451) (lf 3408225) (lf 1098989367538040880) (lf 11611021451)) (node (lf 33538393350187) (lf 8855392013067104190508) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353743) (lf 105015306240048) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 945837291111579668) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 1098979471933341752) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 1135030259721961524) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 120952655151172) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 747687705345048612) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861595) (lf 131951059927056) (lf 120953259130948) (lf 12684861595)) (node (lf 33539064504365) (lf 8265123247394833252438) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 7305577260705321746440) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050865) (lf 9002947946860493013028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 990885383758381098) (lf 2483101701)) (node (lf 31338833174565) (lf 136350717116456) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480645) (lf 936838888822538276) (lf 7315480645) (lf 7315480645)) (node (lf 1925227) (lf 891787499989942280) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3285391) (lf 6936804531906789441586) (lf 5301985295)) (node (lf 103365704237220) (lf 138546787024942) (lf 103365704237220) (lf 103365704237220)) (node (lf 102158438020456222074355730) (lf 860288695843356722) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676543674628493180980) (lf 7674674278363839266836) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 14228414548) (lf 990893080071340088) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 990900776048754758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 945846087204601892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 9297915703657241051164) (lf 1098987168515031110) (lf 86441664369572614215221262)) (node (lf 139100905906333) (lf 860277697908342792) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695248) (lf 9002749773083725561864) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408145) (lf 945847186716229670) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 936849882931986480) (lf 9597689991)) (node (lf 57728186064937) (lf 94561490026540) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967751) (lf 91265841004582) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1098953083654569992) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 3473785) (lf 97863514751026) (lf 14026940559)) (node (lf 11216124826914795126824) (lf 1135039055815114798) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51132995624981) (lf 105015709040696) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 945837291111743508) (lf 8121147507) (lf 8121147507))) (node (node (lf 1515669) (lf 981902379597906006) (lf 7674755365147364638780) (lf 1515669)) (node (lf 66524279136309) (lf 119860995244116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1098989367538212938) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 7305739405685070168100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319069) (lf 117658213859356) (lf 114356457898064) (lf 1319069)) (node (lf 680003) (lf 909801897895477256) (lf 680003) (lf 680003)) (node (lf 942187) (lf 7305676339897124077576) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 945847186716393510) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9731907717) (lf 3375445) (lf 111055641018416) (lf 9731907717)) (node (lf 32438613270539) (lf 1135001672419278892) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436465169) (lf 860288695306485802) (lf 5436465169) (lf 5436465169)) (node (lf 62129454063665) (lf 747678906567671828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 3539327) (lf 1098976173398753330) (lf 14161191059)) (node (lf 1089973376620322978) (lf 15033172020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 945860937725395004) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515496) (lf 9002947938064399990804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111123) (lf 963849490866225168) (lf 936857579513495620) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 138553498501216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 1098999268176199772) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 945846087204765732) (lf 2056439) (lf 2056439))) (node (node (lf 88253503491431971867082756) (lf 774711498374479912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 105013292957716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 801715505026449416) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 945849385739485226) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 909820588183814186) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080956277062271016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 860278799299035172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 846751503984590856) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611119761) (lf 3514795) (lf 114356457701424) (lf 11611119761)) (node (lf 59927477723179) (lf 8265123224305089069100) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429430990) (lf 6375899184) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 1098959680723877908) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 13087637548) (lf 891813888537444408) (lf 117108525670547)) (node (lf 33538661720085) (lf 113261912113206) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761493) (lf 14966128708) (lf 1761493) (lf 1761493)) (node (lf 16980599019) (lf 7305676355290286866468) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 8855391997673941401616) (lf 134148204068932) (lf 14832378013)) (node (lf 68723570860077) (lf 9298167937122211463254) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 9002677715489687502856) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1157563659344281824) (lf 990882085223497764) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630814725) (lf 3326269) (lf 846774590507466800) (lf 4630814725)) (node (lf 26940786663433) (lf 8855364989270316662824) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628113) (lf 90166933577764) (lf 7315628113) (lf 7315628113)) (node (lf 16040943819) (lf 8117477194329896861704) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3482023) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 12482723886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 97862910771250) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 9002839851673342902292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 14631067738) (lf 1098979471933636664) (lf 14429905047)) (node (lf 135802102669491) (lf 138550948364346) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 108858899685446) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 1098968476816900132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 10469359644) (lf 936859780415881290) (lf 1564833)) (node (lf 1135011022429847708) (lf 860280996443275272) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12987084341976450596896) (lf 6936723444023752441864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178773) (lf 801732000116785190) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 101162317971504) (lf 11208351879)) (node (lf 101716168335525) (lf 954857684640055340) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 909818390569893926) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 6789140490831622602772) (lf 16175194347) (lf 16175194347))) (node (node (lf 14027071633) (lf 3375485) (lf 9002902918560800620594) (lf 14027071633)) (node (lf 1466419) (lf 963870381587218484) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 936849883938816056) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1098959680724041748) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515657) (lf 85771570872336) (lf 8117504244514963456060) (lf 1515657)) (node (lf 11511308765289750364200) (lf 138552693194836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555816989) (lf 114356189388880) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054572732) (lf 9002839860469435924516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1843361) (lf 136349911810076) (lf 9003002015344788996178) (lf 1843361)) (node (lf 696389) (lf 945830694914506760) (lf 696389) (lf 696389)) (node (lf 1990885) (lf 801715503818473480) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 891803992664358950) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3408215) (lf 6979878960) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 102266124582956) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192783) (lf 891817740988891178) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 9002758786880050085908) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 7453331383668640809016) (lf 14161240211)) (node (lf 33538930286643) (lf 954876376337989684) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443416725) (lf 1098983325056270396) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 990873288862040084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 1008885487811067920) (lf 1098987168514752580) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8043744299713359953998) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 134153237332072) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 1098968476817063972) (lf 2023615) (lf 2023615))) (node (node (lf 88255274414894044026257412) (lf 7822194198753371848744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4765294601) (lf 860290892853379092) (lf 4765294601) (lf 4765294601)) (node (lf 7047258149) (lf 801715507710803976) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 1098971775351783466) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 828755794488393770) (lf 90117)) (node (lf 8412490009117514285188) (lf 11274666024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436383241) (lf 909832138022010900) (lf 5436383241) (lf 5436383241)) (node (lf 7852564517) (lf 7453313342881852227592) (lf 7852564517) (lf 7852564517))) (node (node (lf 1663115) (lf 3391835) (lf 108858631045168) (lf 1663115)) (node (lf 837764100167843978) (lf 119858310889516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7584096337) (lf 945860936517435434) (lf 7584096337) (lf 7584096337)) (node (lf 17181843664) (lf 801722100888240148) (lf 17181843664) (lf 17181843664))) (node (node (lf 29139004465157) (lf 981891931620196380) (lf 9002857885863061717048) (lf 29139004465157)) (node (lf 33538661834773) (lf 1080980466318344244) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 122609103093828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 1098959680724369428) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478164982626875818004) (lf 8855274904083629555728) (lf 990906273405468740) (lf 10478164982626875818004)) (node (lf 138001260044443) (lf 8265123246295321624660) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766869) (lf 6124985639985762959368) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 7674755351953225105444) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3178809) (lf 7674737340853250474026) (lf 1335435)) (node (lf 819747502366670982) (lf 102265856147496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1053955576127045770) (lf 860290893927120932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121032807) (lf 990866690986770440) (lf 8121032807) (lf 8121032807))) (node (node (lf 94568470151306) (lf 3342691) (lf 1098993765584617520) (lf 94568470151306)) (node (lf 11068316686594672508964) (lf 9298276000423524368428) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430928) (lf 114355585286192) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727597867093) (lf 7674647256766074994708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1597492) (lf 909828287046959160) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 131953610063926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843413) (lf 134148203995204) (lf 1843413) (lf 1843413)) (node (lf 16846250203) (lf 9002776810074652622884) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 756690502795198492) (lf 936857581392625734) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 9298276029010826690656) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 6789140484234552836104) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 765703199339659302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1351813) (lf 3227975) (lf 97863514603568) (lf 1351813)) (node (lf 31339370061861) (lf 8855401018067335692328) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 105014500917286) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 936823496263729160) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 26940249612297) (lf 3309941) (lf 8117414167024857743410) (lf 26940249612297)) (node (lf 26941189333009) (lf 14227767342) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 945860937054306354) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 7748479269057321205780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237129) (lf 16107724912) (lf 990895278289092668) (lf 1237129)) (node (lf 7010591510958326464662) (lf 117661569302606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 990902975072010314) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 7674647265562168016932) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237135) (lf 1008892084880834588) (lf 1098989367538286666) (lf 1237135)) (node (lf 516151) (lf 860288693024784392) (lf 516151) (lf 516151)) (node (lf 17248821457) (lf 747672311913824264) (lf 17248821457) (lf 17248821457)) (node (lf 3326229) (lf 7305739406784581795878) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 936852081955274800) (lf 7305658333200028598407)) (node (lf 101166412513444) (lf 11543150636) (lf 101166412513444) (lf 101166412513444)) (node (lf 8781650092566125297806) (lf 105014501376038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 7748371182666264117268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812111379) (lf 3506557) (lf 936846586276347954) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 954865381221548084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 101162318291000) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 7674755343157132083220) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 774698304234946576) (lf 990895279094595644) (lf 6107144219)) (node (lf 136351858475176) (lf 138552827412566) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869853) (lf 115455701016658) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 8117414159328276348964) (lf 974959) (lf 974959))) (node (node (lf 417827) (lf 8265123215508996046876) (lf 134148204101736) (lf 417827)) (node (lf 98531217821735768159698950) (lf 105012488142856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 909801896485978120) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1098969576328986662) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 846770192997908522) (lf 155659)) (node (lf 30239724216359) (lf 837761893560385576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477224662940811272) (lf 990896931314827284) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1892455) (lf 828737105475076104) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3342685) (lf 990902974870536240) (lf 13624369291)) (node (lf 1053944578863022218) (lf 138550008840236) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223377) (lf 105014769844266) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 891794094777827348) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 819747502097350696) (lf 990893079265837112) (lf 10182981046450943836164)) (node (lf 64324987412501) (lf 1008926169741606964) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134423) (lf 115461539381316) (lf 14430134423) (lf 14430134423)) (node (lf 1153058410315284664) (lf 747687702660694052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478164998020239958036) (lf 117657408552976) (lf 990907372917112900) (lf 10478164998020239958036)) (node (lf 9224227824150619963546) (lf 9298167936022699835476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890928797) (lf 6789068426640514777096) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034785) (lf 8117504231320823922724) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3326265) (lf 909820590465564714) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 119858042454056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241787979) (lf 891802892548751396) (lf 6241787979) (lf 6241787979)) (node (lf 7584161833) (lf 7453376393276635529224) (lf 7584161833) (lf 7584161833))) (node (node (lf 3154255887) (lf 3244397) (lf 7248609328) (lf 3154255887)) (node (lf 11611234469) (lf 116553870114862) (lf 11611234469) (lf 11611234469)) (node (lf 102157552558725185994768402) (lf 6980100144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 6936804515414115024916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237127) (lf 13087752250) (lf 936849884542795832) (lf 1237127)) (node (lf 30239992635415) (lf 113262180548666) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1004417079401119814) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 90164517273636) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 8264898035527627112476) (lf 990900776921169990) (lf 221207)) (node (lf 103916399599773) (lf 12818677855) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827031) (lf 8117306057544056471560) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 846767993437683750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 101159633616944) (lf 4764803079)) (node (lf 57728185999397) (lf 9298167911833444024360) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300615) (lf 860290894061338662) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 990866691792273416) (lf 7584194605) (lf 7584194605))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 936846584397201458) (lf 82209907429036952849072136)) (node (lf 62125695672361) (lf 16107044910) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 105015306715186) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 891794094777991188) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1319061) (lf 16913031292) (lf 7674737350748855124028) (lf 1319061)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 111063493083210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 9002812838871671652388) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830097) (lf 102265050841116) (lf 990906274210873424) (lf 2214830097)) (node (lf 565315) (lf 74773166587912) (lf 565315) (lf 565315)) (node (lf 942181) (lf 6789167505832317108232) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 846767993974652966) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3277139) (lf 103361341259824) (lf 9740061023700435124228)) (node (lf 101166412497032) (lf 981879282806980652) (lf 101166412497032) (lf 101166412497032)) (node (lf 663631) (lf 1098983323579875366) (lf 663631) (lf 663631)) (node (lf 62129722695729) (lf 9002749779680795328532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 3408255) (lf 990889781536456754) (lf 10134659219)) (node (lf 133602945163411) (lf 14227767348) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416787) (lf 891816086688284732) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 8117504222524730900500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 8264916043329066860560) (lf 1098981670956892220) (lf 12550643867)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 120953259155548) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 891802890871013412) (lf 2105583) (lf 2105583))) (node (node (lf 1466531) (lf 9298167905236374257692) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 860277698713649172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 74773770403848) (lf 1990851) (lf 1990851)) (node (lf 3506473) (lf 93463052156970) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 846770195682263082) (lf 1204357)) (node (lf 56628540203047) (lf 963862685005807656) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 105013293449236) (lf 6107553867) (lf 6107553867)) (node (lf 7986798631) (lf 7674692286165279014920) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611119755) (lf 3440993) (lf 945870276460675120) (lf 11611119755)) (node (lf 59926672416811) (lf 9150539918246993887276) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573265) (lf 105015708942384) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 990873288056373268) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 11543085091) (lf 7674737348549831868472) (lf 10182981059645553156100)) (node (lf 31339638464533) (lf 1135039055815114804) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 6979878975) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 765702099828031524) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 136349106503696) (lf 120953527566404) (lf 14832345243)) (node (lf 33539064504349) (lf 8855419057754612645974) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 7674512142180183867400) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 8117513238520078680100) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 93465736970282) (lf 4630585349)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628107) (lf 945860936114782244) (lf 7315628107) (lf 7315628107)) (node (lf 7315742795) (lf 891787500258377736) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3408241) (lf 7674674294856513683506) (lf 9731956875)) (node (lf 26941189349415) (lf 12214255662) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 860290894866645042) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187076642734132) (lf 8117396136133673811988) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642899) (lf 14228676692) (lf 990893080339775544) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 123157785346106) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 108864469794886) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 990882084149395492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 774704901304713244) (lf 1098987168515063878) (lf 1319067)) (node (lf 103916332482716) (lf 738665112055087112) (lf 103916332482716) (lf 103916332482716)) (node (lf 12986944728738600452128) (lf 6272640657369000624136) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 91266444820518) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 945857082320945200) (lf 10134560903)) (node (lf 57727649128457) (lf 819749693805674540) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 891817740720455718) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1098953083654602760) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059465) (lf 3506553) (lf 97863783186482) (lf 114908697059465)) (node (lf 91882494582086001678942224) (lf 837769590141796404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327135158341) (lf 101161445654584) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 990873288056537108) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 1008926176385433690) (lf 8117477222917199183932) (lf 12416458889)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 945870277333106768) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975676) (lf 7674674287159932289060) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805813393) (lf 119857237147676) (lf 1098992666073170000) (lf 10805813393)) (node (lf 1630403) (lf 936823495659749384) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7453250292487068925960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 990883183661187110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3424597) (lf 114354578554928) (lf 11342520453)) (node (lf 58827831877675) (lf 100067101294636) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223439) (lf 860290894329774122) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 7748380189865518874644) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 10939924496) (lf 1098976173398786098) (lf 12013723795)) (node (lf 1089971177395601554) (lf 16107044916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 990896933999181884) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943288) (lf 8117513229723985657876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 9664102416) (lf 990900775847247940) (lf 12550627467)) (node (lf 103916399648939) (lf 136355548954736) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 12818677864) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 990882084149559332) (lf 2056431) (lf 2056431))) (node (node (lf 88255274414894044227608610) (lf 6715389554328785485864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 860285395295158292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 7305712368694143107080) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 990885382684278826) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 936842186350690346) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1134999473396023336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 860280998322323492) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 9002857859474782650376) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119749) (lf 3539297) (lf 1098992666072973360) (lf 11611119749)) (node (lf 33538393350181) (lf 8855446056262632734764) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329751184) (lf 108858027065392) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 6789203541226405904404) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 1080958479508570156) (lf 9002902921859335503928) (lf 10537312389)) (node (lf 64325524299813) (lf 116560447045686) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711950551) (lf 12818677828) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 7674611236765148987428) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 8265123208911926280208) (lf 134148204101700) (lf 12684861589)) (node (lf 68723570860061) (lf 9150666042126304673878) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 6125057697579801018376) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162371) (lf 9003001990056021557284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3350935) (lf 97861098684464) (lf 1122437)) (node (lf 57727649128487) (lf 8855392010868080934952) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315628101) (lf 105014367191076) (lf 7315628101) (lf 7315628101)) (node (lf 16040943787) (lf 909801898499457032) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3506545) (lf 846774591044419634) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 954865381221548078) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953375891) (lf 891817741525762098) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 846758098370002964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 14631329882) (lf 1098979471933669432) (lf 10134659209)) (node (lf 101717107859607) (lf 8855446063959214129210) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1098987173548294214) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 6789203550022498926628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 10469408796) (lf 945866979402203210) (lf 1269911)) (node (lf 1135011022429847708) (lf 765686709819359240) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101305041) (lf 747672309497905160) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 801732000385220646) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1098979471933243440) (lf 13355835527)) (node (lf 92919941079177) (lf 1008900880973807660) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 936853736994242598) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 6936714443421567451156) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 3391869) (lf 909824988243640370) (lf 114909770817673)) (node (lf 32439284441139) (lf 1008906378532012084) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 945860937456959544) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 7674737328758622568468) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 8855139796094808195088) (lf 936852083566051388) (lf 828750302433935496)) (node (lf 12416639145) (lf 119861129461846) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 114356457824336) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609204125884) (lf 846766894463025188) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15100813457) (lf 138548935098396) (lf 115455969525842) (lf 15100813457)) (node (lf 1630279) (lf 990896930509520904) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 828737101985349640) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 936839988938145830) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033517067) (lf 3424599) (lf 7248314416) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 7822257251347178405932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 891806191083634730) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843694) (lf 765693303735009300) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 7674692312553558081592) (lf 14161436819)) (node (lf 31339638579237) (lf 1008919572671742004) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 108864469516356) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710125199416) (lf 990873289130475540) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 1080943082922737680) (lf 936859778536783940) (lf 1286173)) (node (lf 138001394393259) (lf 8265105228598277226574) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983196) (lf 134148204068959) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958111) (lf 7674737337554715590692) (lf 1958111) (lf 1958111))) (node (node (lf 95119098552453) (lf 7895981175048344272936) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094343) (lf 105013293121556) (lf 7047094343) (lf 7047094343)) (node (lf 7852630117) (lf 9002812823478508863496) (lf 7852630117) (lf 7852630117)) (node (lf 3506477) (lf 6789203553321033809962) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 828755796904312874) (lf 155653)) (node (lf 1026913085091496068) (lf 954855485616799784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7046995977) (lf 909808494965243924) (lf 7046995977) (lf 7046995977)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3473755) (lf 108858899480624) (lf 11476787339)) (node (lf 1053944578930204834) (lf 123156845821996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223377) (lf 990896932791222314) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 828743699055116308) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 1008913529384468508) (lf 891813885987291192) (lf 46732801187861)) (node (lf 64325524299827) (lf 1135023662652096564) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 114362027737156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 747687701318516772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280084) (lf 9297996761853464100880) (lf 114356189265988) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 9298140914424935563348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 6272559592575707807752) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 8117477209723059650596) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3211577) (lf 891806191687614506) (lf 1597579)) (node (lf 1035927981128999074) (lf 113260972589096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1053962173196812426) (lf 105014366863396) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500754985) (lf 74773770567688) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 94568470102148) (lf 3211625) (lf 120953259130928) (lf 94568470102148)) (node (lf 11068532865974057410602) (lf 100059182432302) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1728595) (lf 115461539381296) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 801722104512135188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 12215148598) (lf 9002920936257845018680) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 136351656640566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040021) (lf 909835989198389318) (lf 2040021) (lf 2040021)) (node (lf 16846250171) (lf 801730896981262372) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 92369446043676) (lf 9002947965552190685254) (lf 270363)) (node (lf 11658900734477227950124) (lf 105013293342740) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778319) (lf 738665110243147784) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 765703203097755686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 97863783039024) (lf 11074183301)) (node (lf 26940786647049) (lf 8265123222106065813544) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 860285396503117862) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501035) (lf 936823496532164616) (lf 8389501035) (lf 8389501035))) (node (node (lf 10035389081661512728584) (lf 3342709) (lf 846774593460338738) (lf 10035389081661512728584)) (node (lf 62125695688745) (lf 14362001454) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 990896933328093234) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 846758100785922068) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1515671) (lf 16644333688) (lf 103361072889916) (lf 1515671)) (node (lf 9076653869361651925158) (lf 119860592590926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 111063493050442) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 8117369123332002562084) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564823) (lf 1080949679992504348) (lf 1098989367538319434) (lf 1564823)) (node (lf 516143) (lf 828737104602660872) (lf 516143) (lf 516143)) (node (lf 15101206689) (lf 747672312182259720) (lf 15101206689) (lf 15101206689)) (node (lf 3211543) (lf 7674674288259443916838) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3162451) (lf 945859281344233520) (lf 1122313)) (node (lf 92919873962120) (lf 927836086473228332) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125265038) (lf 91266445205542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 8117306064141126238228) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3539325) (lf 9002947954557074407474) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 1008908577555300404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 1098983324787834936) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 8117477200926966628372) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 94567664025616) (lf 990895279363031100) (lf 6107389979)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 115455969452114) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 846766896878944292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1351843) (lf 8855419025868775440412) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 74774039224328) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 936823494652854280) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 1098969576329019430) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 7453331375972059414570) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 11274715176) (lf 30239321546759) (lf 30239321546759)) (node (lf 1477237857751449608) (lf 990873288258060308) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7047274567) (lf 846751501300236296) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3318163) (lf 111057654333488) (lf 13624500363)) (node (lf 1417261) (lf 8265069181109560524844) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 93465736896554) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 909808493555744788) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156114) (lf 11274616867) (lf 101162049634360) (lf 10182981059645553156114)) (node (lf 33538930286629) (lf 1135026961187029044) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577650887) (lf 115455096930372) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 7674593222366639472676) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 119856431841296) (lf 115455700910148) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 9150666041026793046100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218653) (lf 6936642379230459625480) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 936838889426518052) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3359035) (lf 936842187961401386) (lf 1089541)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 7315529803) (lf 909832139095752740) (lf 7315529803) (lf 7315529803)) (node (lf 8121032745) (lf 7674737322161552801800) (lf 8121032745) (lf 8121032745))) (node (node (lf 5301739535) (lf 3260781) (lf 134148204068912) (lf 5301739535)) (node (lf 12684992683) (lf 123151745187886) (lf 12684992683) (lf 12684992683)) (node (lf 102158438002440724053245970) (lf 12818677808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 828743699860488212) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1499287) (lf 13825761358) (lf 936849884811231288) (lf 1499287)) (node (lf 65424633258007) (lf 116560715481146) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 945864786217418822) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 891802890870849572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 8855193845887406506012) (lf 9003002008747719229510) (lf 221199)) (node (lf 139100906021037) (lf 860268901815189512) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 738665112659066888) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 91264028901414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 891813885987192880) (lf 2617434119)) (node (lf 57727112224777) (lf 9298239969427482083368) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 846767995786592294) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389500973) (lf 9003001974662858768392) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389090458612408328) (lf 3424633) (lf 945853783786160178) (lf 10035389090458612408328)) (node (lf 62125695672337) (lf 16643981358) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995625029) (lf 1098983324385181746) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 909808493555908628) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12416360585) (lf 963883583041880142) (lf 891816087292264508) (lf 12416360585)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 111057922941002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 6936804524210208047140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830173) (lf 113260167282716) (lf 990906274479308880) (lf 6509830173)) (node (lf 581699) (lf 891817738707189768) (lf 581699) (lf 581699)) (node (lf 876647) (lf 6936741458422261956616) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 846767996390572070) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3293523) (lf 1098981670956531760) (lf 9731907719)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 105014769352746) (lf 6510223439) (lf 6510223439)) (node (lf 70926084186161) (lf 747678905225494548) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 3441023) (lf 9003001997752602951730) (lf 10403094675)) (node (lf 133603213598867) (lf 14362001460) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295916693) (lf 909832140706365500) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 936830093333495828) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 8855211853688846254096) (lf 1098981670956924988) (lf 14698127515)) (node (lf 94902964506261946789871642) (lf 131956428636256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 120959097733212) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 909817289648930852) (lf 2105567) (lf 2105567))) (node (node (lf 1351717) (lf 9150666010240467468316) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 860278798225293332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 74774038839304) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 891806189405732906) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 9002857878166480322602) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 981877083783725096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181295691) (lf 81371108990996) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 8117414143935113560072) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279621) (lf 3473761) (lf 990906273405468720) (lf 10537279621)) (node (lf 33538124898341) (lf 9298113870836938735660) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178595473) (lf 105015977410608) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 81370840170516) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 11544059948) (lf 8117459206319666413624) (lf 10537312403)) (node (lf 64325255864357) (lf 102266795671606) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 12818645060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 6789167521225479897124) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813397) (lf 138548129792016) (lf 1098999263142838340) (lf 10805813397)) (node (lf 68723570860085) (lf 8855446079352376918102) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 666607518621007880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018097) (lf 9002956954059747770404) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 1098971775352274986) (lf 2483200005)) (node (lf 57727112241189) (lf 7822347321140702724136) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241787973) (lf 990896932388569124) (lf 6241787973) (lf 6241787973)) (node (lf 7315742763) (lf 9002902895471056437256) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3441009) (lf 828760194950823986) (lf 9731956871)) (node (lf 61026184060967) (lf 954863182198259758) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410819158163) (lf 846774592856358962) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 828743702276407316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 14362632278) (lf 9003002001051137835064) (lf 12282159239)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 108858631249990) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 90166933192740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 94568469331996) (lf 8117504252211544850506) (lf 1319063)) (node (lf 138551150198956) (lf 860278797419986952) (lf 138551150198956) (lf 138551150198956)) (node (lf 12987084341976450695200) (lf 747672308155727880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 1098969576328527910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 990893079265738800) (lf 11208302727)) (node (lf 57728185999369) (lf 837764092583591980) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 891803992060379174) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 738671705970737172) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3187075) (lf 1098976173398458418) (lf 10805715081)) (node (lf 11216124826914795094032) (lf 12214255668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 891813887665029176) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 81370840334356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319049) (lf 1080987066810892384) (lf 909830485801779260) (lf 1319049)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321755) (lf 990906273606893648) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345000124) (lf 828752498369429540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100813469) (lf 123155772080156) (lf 1098992666073202768) (lf 15100813469)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 765686710423339016) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 91266444984358) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342585993) (lf 3539285) (lf 115454224400432) (lf 11342585993)) (node (lf 32438747488267) (lf 7822239236948668891180) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 105014769516586) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 747678908983590932) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 13087408144) (lf 846777889579302968) (lf 14161207443)) (node (lf 1089973376418857106) (lf 16643981364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443482325) (lf 105015977771068) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 945837292588253204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111115) (lf 927820693310439440) (lf 108858631045188) (lf 14698111115)) (node (lf 103916399648923) (lf 138554572243056) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 7248609375) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 90166933356580) (lf 2056383) (lf 2056383))) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 801722103908155412) (lf 5436399685) (lf 5436399685)) (node (lf 7852597349) (lf 7674647250169005228040) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 93465468076074) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 93465468239914) (lf 1335431)) (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 105014366699556) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 891787497708224520) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479498884) (lf 3162467) (lf 990907372917112880) (lf 774704907479498884)) (node (lf 59926672416805) (lf 9298167914032467279916) (lf 59926672416805) (lf 59926672416805)) (node (lf 131955422773392) (lf 111063492804656) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 6936777493816350752788) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 1335342) (lf 7674755362948341383224) (lf 14295474325)) (node (lf 64325524299797) (lf 117659958689846) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843415) (lf 7248535620) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 8117333094534983532580) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 8855446040869469945872) (lf 8117477228414757322822) (lf 14832345237)) (node (lf 33538661785629) (lf 9298167939321234718810) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 6272631650169745866760) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 90167202086948) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 936846584397054000) (lf 10000343173)) (node (lf 31338833174537) (lf 9150539916047970631720) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495245659191197764) (lf 1098983323445657636) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16846250187) (lf 909801898767892488) (lf 16846250187) (lf 16846250187))) (node (node (lf 927820697673220230) (lf 3539313) (lf 7305757427780161077298) (lf 927820697673220230)) (node (lf 26941189365801) (lf 1080966172666970158) (lf 26941189365801) (lf 26941189365801)) (node (lf 133605092909203) (lf 909832140035276850) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 7305757411287486660628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376981) (lf 15033720928) (lf 891816085010546748) (lf 12416376981)) (node (lf 135802102669479) (lf 9298167921729048674362) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 1098987168514957382) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 6936777502612443775012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 927827290380206108) (lf 990902975675990090) (lf 1269903)) (node (lf 138551150084252) (lf 105012487651336) (lf 138551150084252) (lf 138551150084252)) (node (lf 17248821469) (lf 7453232278088559411208) (lf 17248821469) (lf 17248821469)) (node (lf 3227925) (lf 9002812839971183280166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 103358656905264) (lf 11208417415)) (node (lf 101716168335497) (lf 1135001672419229740) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 936839988334166054) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 738671707312914452) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233928) (lf 3416479) (lf 909824988512075826) (lf 936836693155233928)) (node (lf 32439284424723) (lf 1080963973643681844) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 105015709335608) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 8117459186528457113620) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 92368640737296) (lf 936852083834486844) (lf 1269787)) (node (lf 136901614297257) (lf 123159664394326) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 1098992666073096272) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 7305757420083579682852) (lf 1056891) (lf 1056891))) (node (node (lf 303139) (lf 8043735265026314502172) (lf 1098993765584797778) (lf 303139)) (node (lf 5839118407) (lf 990866691188293640) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 846751500763267080) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 9002956955159259398182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171595) (lf 3490135) (lf 134148203774000) (lf 1171595)) (node (lf 90068884532266470469812234) (lf 113261241024556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794705) (lf 909820589593149482) (lf 794705) (lf 794705)) (node (lf 16175186128) (lf 6936741465019331723284) (lf 16175186128) (lf 16175186128))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 8117414170323392626744) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 963886874261880884) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364884) (lf 108858027065412) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130805) (lf 9003001981259928535060) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537319477269) (lf 1134986279256490000) (lf 990902974870536260) (lf 33537319477269)) (node (lf 138001394393243) (lf 9298167932724164952142) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 134153237332076) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958079) (lf 891802893152731172) (lf 1958079) (lf 1958079))) (node (node (lf 125905692598437) (lf 8264916056523206393896) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399625) (lf 81370236354580) (lf 5436399625) (lf 5436399625)) (node (lf 7315693637) (lf 6936804508817045258248) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 801734199408476202) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 828755797172748330) (lf 90119)) (node (lf 1026915284114751620) (lf 1008898681950552104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094281) (lf 936830092729516052) (lf 7047094281) (lf 7047094281)) (node (lf 16443547813) (lf 8117396129536604045320) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3490139) (lf 1098987168514752560) (lf 13624270987)) (node (lf 1053936882281627786) (lf 131952938975276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7583965201) (lf 105014769811498) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 846758097833033748) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801122309) (lf 774711505823563816) (lf 909828284765208632) (lf 46732801122309)) (node (lf 29140480991253) (lf 1008923970718318644) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 114355585286212) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 6789149506826970382372) (lf 16712114361) (lf 16712114361))) (node (node (lf 10478164998020239958042) (lf 113259361976336) (lf 114356457701444) (lf 10478164998020239958042)) (node (lf 9224227824150620029098) (lf 8855446078252865290324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 666607514862911496) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 909817291662245924) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3277113) (lf 891806191956049962) (lf 1335443)) (node (lf 1035920284480454790) (lf 116559507521576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634058124478159274122) (lf 90166329376804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121098345) (lf 74774039003144) (lf 8121098345) (lf 8121098345))) (node (node (lf 94568470151300) (lf 3260777) (lf 120953527566384) (lf 94568470151300)) (node (lf 11068532865974057410596) (lf 102258474123310) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 50033618231379) (lf 120959097602096) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 801722104780570644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044238822162438) (lf 13087719478) (lf 7748569360841078079544) (lf 10256777044238822162438)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 909835982755938374) (lf 2040033) (lf 2040033)) (node (lf 16846119099) (lf 828752495148138532) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 7822176177757792567324) (lf 8117513257211776352326) (lf 270359)) (node (lf 95509714816837451367415836) (lf 12818571332) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843423) (lf 7305649318299359805448) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 801731996492890150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1098976173398310960) (lf 1105927)) (node (lf 57727649128485) (lf 9298140890235679752232) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 801731999512805414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 9002947931467330224136) (lf 8389533805) (lf 8389533805))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 9002857882564526833714) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 14630469678) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 105015306682418) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 846758101054357524) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10805747849) (lf 16644595832) (lf 103361341325372) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 123159127523406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 111057654505546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 801730900605157412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 1134992876326256668) (lf 945870277937086544) (lf 1564815)) (node (lf 1564859) (lf 860290892048072712) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005126304) (lf 9002758780282980319240) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391773) (lf 828753597881057318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1140924423) (lf 3195219) (lf 990895278289027120) (lf 1140924423)) (node (lf 828755251310133384) (lf 954857684640104492) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 105014501408806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 738671709728833556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570207763) (lf 3359103) (lf 8117513246216660074546) (lf 5570207763)) (node (lf 102816619585683) (lf 1135009369000722484) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509764628) (lf 105015977476156) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 909808495569223700) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 7600833256674315042832) (lf 9003002003250161090620) (lf 10537361555)) (node (lf 33539064487979) (lf 131956025983066) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1098993770618060882) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 846766897147379748) (lf 2105595) (lf 2105595))) (node (node (lf 1368227) (lf 9298140883638609985564) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 1098983321566609416) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 945830694041813000) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 828755793683021866) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 7674692304856976687146) (lf 1106053)) (node (lf 56628540153895) (lf 927833887449972776) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477237857751433224) (lf 105013293416468) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7047274535) (lf 7305757404690416893960) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537279627) (lf 3375457) (lf 111057922768944) (lf 10537279627)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 1098983323848310826) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 936830091722620948) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 11275624488) (lf 101162318069816) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 1080987063388209204) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 120959097602116) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 747687705076613156) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 123154966773776) (lf 1098993765584617540) (lf 103914386186389)) (node (lf 1548349) (lf 9298239993616737894484) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 666607516205088776) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 936838889694953508) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 936842188229836842) (lf 1409359877)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738821) (lf 936853736860024868) (lf 6241738821) (lf 6241738821)) (node (lf 108807751488355205487820840) (lf 8117459179931387346952) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3154239495) (lf 3342701) (lf 134148204101680) (lf 3154239495)) (node (lf 12684992677) (lf 131948911951918) (lf 12684992677) (lf 12684992677)) (node (lf 102158438020455122562727954) (lf 134153237332016) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 7453313349478921994260) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1761431) (lf 13826023502) (lf 9002947957855609290808) (lf 1761431)) (node (lf 93696104730989123407855654) (lf 117660227125306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 936838887815643172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 188431) (lf 9150341751067296202780) (lf 108858899759174) (lf 188431)) (node (lf 139100906021021) (lf 666607518017028104) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 738665112927502344) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 936839987327270950) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 909828284765110320) (lf 4765048839)) (node (lf 31339370061833) (lf 9298275998224501112872) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 105014501081126) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 74774039298056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 3449251) (lf 990889780730953778) (lf 9731956873)) (node (lf 62125695639569) (lf 16912449582) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045651) (lf 860290895269298232) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 936830091722784788) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 981897981551394894) (lf 891816087560699964) (lf 1220745)) (node (lf 31339772813353) (lf 117661971955796) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 1098989372571549770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 828752495953510436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830161) (lf 116558702215196) (lf 9003002014245277368400) (lf 6509830161)) (node (lf 614467) (lf 891787499385962504) (lf 614467) (lf 614467)) (node (lf 942183) (lf 765686708007419912) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 936839987327434790) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342520455) (lf 3342675) (lf 108856349327408) (lf 11342520455)) (node (lf 32438747504683) (lf 1080958476085526572) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 860285396771553322) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 6936723450620822208532) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3473791) (lf 97863783481394) (lf 12013707411)) (node (lf 837769598262853778) (lf 14630469684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 936852082962071612) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 936830093601931284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 9664053264) (lf 909835981346619460) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 120953527591004) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 936838887815807012) (lf 2105535) (lf 2105535))) (node (node (lf 29140078370853) (lf 774711497971826728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 860280997248581652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 1098953083654111240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 936842186350526506) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 891806189405896746) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 1008898681950601256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302214667) (lf 1098983322371915796) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 846751503716155400) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611021445) (lf 3490145) (lf 114356189265968) (lf 11611021445)) (node (lf 59926403964965) (lf 8265105209906579554348) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 12818350128) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 81371108605972) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 11543273516) (lf 891813888269008952) (lf 14295408787)) (node (lf 64325255864341) (lf 7822257256844736544822) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255893) (lf 6980100164) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 6936741473815424745508) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684894365) (lf 8265069165716397735952) (lf 7248609348) (lf 12684894365)) (node (lf 33539064438813) (lf 9150593984532266614870) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 666607518889443336) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 990882084955062308) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 828760191729549360) (lf 4630683653)) (node (lf 31339370061863) (lf 8265069178910537269288) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315529797) (lf 105014367158308) (lf 7315529797) (lf 7315529797)) (node (lf 7181262891) (lf 7674755336560062316552) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3457393) (lf 828760195219259442) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 1080963973643681838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133604958691475) (lf 105015306387506) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 828743702544842772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642887) (lf 14362894422) (lf 101162318364728) (lf 14429642887)) (node (lf 101717107957911) (lf 136351925076026) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 108864469827654) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 90167201628196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 85765397004316) (lf 936859780147445834) (lf 1319055)) (node (lf 138551150198940) (lf 747672311309844488) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095471648) (lf 6789149491433807593480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 6789203551122010554406) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 101162049536048) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 11543101484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405532717255) (lf 909832139229970470) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 6567779561946705330196) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940553) (lf 3219847) (lf 891810589734125618) (lf 14026940553)) (node (lf 11216124826914660876304) (lf 954863182198259764) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135158293) (lf 936853738202202168) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 81371108769812) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 702640709794234384) (lf 909830486070214716) (lf 1515681)) (node (lf 1405154423445291048) (lf 136353669906516) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725987057755) (lf 114362027933776) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606779068) (lf 828752498637864996) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 131951865233436) (lf 990907373722501202) (lf 1319057)) (node (lf 1728707) (lf 945860934235734024) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 765686710691774472) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1098969576328691750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 756683911430455428) (lf 3359063) (lf 120952453627952) (lf 756683911430455428)) (node (lf 58827831894059) (lf 8264961094718503436332) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465169) (lf 93464864260138) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 747678909252026388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 7305757431078695960632) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 16912449588) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832803989) (lf 105015977803836) (lf 14832803989) (lf 14832803989)) (node (lf 13872496543863466164280) (lf 9002956945263654748180) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 954842291477315600) (lf 108858899480644) (lf 14698373275)) (node (lf 138001394393267) (lf 138555109113976) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 14966161512) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 90167201792036) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414891845003001860) (lf 7600833269868454576168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047012421) (lf 860288693830090772) (lf 7047012421) (lf 7047012421)) (node (lf 7047258181) (lf 801715507442368520) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 93465736511530) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 93465736675370) (lf 1597575)) (node (lf 127005875314855) (lf 7896026211044618059816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 860285396368900132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 909801896486141960) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771571773572) (lf 3195235) (lf 115455700910128) (lf 85771571773572)) (node (lf 59927477755949) (lf 9150666019036560490540) (lf 59927477755949) (lf 59927477755949)) (node (lf 1080987069898670224) (lf 114354578513968) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 801722102096216084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 1597486) (lf 8117477220718175928376) (lf 14295408773)) (node (lf 64324987297813) (lf 119858981978166) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 14966161476) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 765702103586127908) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 9298167898639304491024) (lf 909835983359918150) (lf 121508719730837)) (node (lf 68723570810925) (lf 9298276025712291807322) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 738665108900970504) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 1098968476817358884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 945853783786012720) (lf 11074084997)) (node (lf 57728185999399) (lf 9298113868637915480104) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495254456089575498) (lf 860280998456541222) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16846250155) (lf 9002920909869565952008) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3178869) (lf 7674692309255023198258) (lf 1187857)) (node (lf 26941189365777) (lf 1135009369000722478) (lf 26941189365777) (lf 26941189365777)) (node (lf 133605361344659) (lf 936853737799548978) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205973) (lf 7453331363877431509012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 15033983072) (lf 909830483788464188) (lf 1237141)) (node (lf 100617327796375) (lf 9298239979323086733370) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 936859779543466058) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 801730898189238308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564827) (lf 954848888547082268) (lf 990902975944425546) (lf 1564827)) (node (lf 1564735) (lf 74773166424072) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 7748380183268449107976) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 6936804525309719674918) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 891816085010481200) (lf 13355901063)) (node (lf 101716168319113) (lf 819749693805723692) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 945860936248999974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 7305649324896429572116) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3441021) (lf 9002920932959310135346) (lf 1204243)) (node (lf 63225878470707) (lf 1135007169977434164) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 101162049855544) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 891794097059708948) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378251) (lf 8264898028930557345808) (lf 9002947960054632546364) (lf 1946378251)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 990907373118521426) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 7453331372673524531236) (lf 1056887) (lf 1056887))) (node (node (lf 319523) (lf 8265096193911231774748) (lf 120953527664732) (lf 319523)) (node (lf 6912860231) (lf 105012488110088) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 74771354484744) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 990883184466690086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1269899) (lf 3539287) (lf 936857579513495600) (lf 1269899)) (node (lf 102815948431499) (lf 116559775957036) (lf 102815948431499) (lf 102815948431499)) (node (lf 925777) (lf 936853737262678058) (lf 925777) (lf 925777)) (node (lf 140753663541456) (lf 765693305077186580) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1220629) (lf 927848736091652124) (lf 846777891995222072) (lf 1220629)) (node (lf 64325255864371) (lf 981901273039798324) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 111063492804676) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 81371109064724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384602653) (lf 100065222246416) (lf 111057654333508) (lf 51131384602653)) (node (lf 102816351084699) (lf 8265105231896812109908) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 134148204101727) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 891802893421166628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 125905424130181) (lf 8855211866882985787432) (lf 125905424130181) (lf 125905424130181)) (node (lf 7047012361) (lf 891817739512496148) (lf 7047012361) (lf 7047012361)) (node (lf 7315693605) (lf 828737102790721544) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 9002812842170206535722) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p39187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5420f46cd83d61b32230c5ad08c1117e2d6845e88cb16b4232434587920d121a4c3c906910d2e1e4834a89830f5c260438d878e0e321c3c3c7070d0e161e383848453079c114422583ce0892115c1e704550a260f4828885df07ac17742f383d60bca264c3d70991130e1eb84c28447079c11143f187a60fc228ac5ab0a290d0e1e48342868f0f241a342f783d60bda178c1eb05e10bd60f582f4851707a414543f387a60fca1f7c3d307dd0fae1e983ea87db0f4c1f6442387aa108a212c3d50849131e1eb84c68a9f16a42a7454b8b52152a2a4c5a90a9115362d4854ca3f30f548fc45c78b4e171a975c35f25d54b061eb92c0a56307a495852818c0e4a02927c1eb249d48c61e492308f73039417187b902214bee97680dca5f305840c352e3805605cc971418f831e072297bc5e10d894bd640f887d913221f240ec8cf10394bce02c81c8a5e3075c06e4e798446089400785d5040939ce7398e78a5df1f0446152ed80b2089a975c3c90dbe04b41a351f782e647da7e8c2c905962642262c3d7098939ce9758e7309be3f42975c4d709a639c2974c4d723154b9e26f84d723194b960ba92e38166072244dc78b0ad64b4c0e6889b030a1f3641e87cc8a5f059438a84a70a5d4b860eb815aa5bf1c741c34e659cca3dc472e84d11ee516e62cf85b8a5bb196c32c85eea5b70f240968342a5b3059c01552d78de24b5644988cd919e2332969c59f039a15ac2da51d99dfa465426a91d8a5a31da43b88750898b1a742624fdd8f221d4a73cce791fba13547eb51619d92458426a9148a59f41f474c84d52145131607d84c4a59b15d42b389e8a5971e4492a92bf0bdd0e261e38388a59306cc0dd815aa58f4af4962c1d10376068a961c0f1098d4b062d485ab09814afe30e86190efd0b8e0f182e2a57b07440ad52bb858e2b3295cc3d701e213127c9c71d071139967c98e63099a39927c9c4db09aa3e4a92ac79124a94ade1eb84c48f5b22343d652b5825a0d2215cc0ab05710e2e1e3838aa5670f1c38e838aa56319040468288a55f163425152ad8f061a9439d420783ca181c10352ab83ca09641a3822aa55337146f6823b1c9d4a9e7d6824120f14a961e3868f0d260e1a951c1e100f609f2950c1e5055e4a5a94fc6070d894a760738035063e135c915929b8f7e043a3e0c88d0f814a660218200a52f010c10352958e9e4a4e27a86c68f8720ec3e14e499c9239342698e228e53177c2f08728a523175c2ec8728a413187c904528f820a0612231c5a7092602dc231528d8caa0f1416380ab056d4a2e2cf878d091e16da3adc09901261d6c02c802aa48f17ec0189246a5130abc82e52878fda1f523dcc8090f714a16934878f0efd4a0e03d827a90132354404528183ca0114102527f858a25ba93ec6030bfe466a93dcf770bf63de293cc0fb09910cc61e1833085d700ac90782eb068d49de15592758086029a939c083084149c62d592110056059c0e447fd91d21ff2937c59f0b6e060c936c89124d723743e352698e321c5c2f742038c72198a053c1e50405028e0518011014d089e0f38226a4cf020c211520983ce4822932d0990862422271bce211c8a10c471b52638e36161c3ab526182c614c292fc083084949762c383b10eb1225e44c8896a4b7010490e802aa4b31c540b2836ea4af0f1c39292558cb21dfa929c5a9078e1c9c3bf52518d7a1d52927c69d01f60bca926c68d0bde1b6c364524b8616137c0728110a49317e40fb524783ba491618d82a103f1490e06b809ea4831c743bf523f8342029291ec24d03e948ee123828f03e948e62ed85d507dd48de39884dd0d6122ae46388aaa46b0c6c919c7330d611e8e3d188c10d6148c63748139068d48be0a3813b039148b626b80e7022148ae301831f03f148a60e681b10b6a1f3c474888ea44f0f4434380e7095d489608887bf8fb622c43df52238cba19fa910c81b11d2232290fc08101391a0e1ea921e8cfb19f43b58682a43f19040468422a43b03b407581c8a3d3202446a88be9e3b0a6478e475b831a065404981c901d647a23acc7590ece1d6a8f4c1e7013e00ac0c6819523d147ee0f591fa909f41dc21990708fd316b423147a78f4e1fa2422c7e7111a211241fc8d5109d1e763ce883e8fdb23543f6521b886641da80cc12f039120ae3d3882a914b18d4319901890d71e8c435479f8f3e2292406c7a3101921063cf88408fc7235c3f1480b8fc6235c3f747e191aa1f823f8c80b118e1fc290cc1e5040d485e07884ed024148560669213912a1ece45c87b2a42304cc09b802aa41f04d4098802aa41b04ac094802aa4171c6c0b6854aa41301841145207905a23a446c520589061e342d080ab039e16dc901c8950f531ea43d980c88d9b03bc17946c78d9a17643635201a4022c941a78a30a4030d441aa8a1ca3ff0e4459651fd887639028fdc0ef0d260bca8fcc16902da10928fac1e7003e178c11541f583ba07d28f8c1e70bc20ba411551eda3e247b48fa8f6905f6431a8fbc76f0ece09fc1c551f1a3e20c4417c830d1e9547be8f78311061a3ce28fac2ff062a3cf28f9c94311ea0b1c48f51eda3da47c68f8830506363cea8f8cf59060242e28f7cf270636416a8f6cf4d21620c24881499788fa12042358996a3d701648f4c05d0391479e0208120a3cb0a6414f82a11e25) (ReplayFast.packedGroup 6 0x4c0c97e53d589de153a9e9c6d3279a234c44b887d0b72069c28153d18c4e293a9e7c1390a294f3636986f481eb03e407a81c8a79715b42b7855513cd4f262338498a78f15b42b7856713c14f16007801901494f0e1e3816b03914f062c085c6a77f05ac1c553bd8ece19fa9b6d1f126d94e3e092938ea62f09bc98b53bb81020a1a9b4c3af26d14ee60b58f92a76f1a4c36443718e2a0dc29bac1cb0f0a4dd29dac1cb090a4ece9019344903f207c198486b822e047c01547a18f4221ac25753a3a74605c417753b1823a068a9d1d24f27460bc29d7c5d925414eb631f8288a75707342419344a7531c4439e53a7858e19d29d2c56d0af227a29d1c69b0a954e860988342a73f218444a539d86861b8c17a539b85b649629ccc2db06dd4e5e07782eea72b4bf49c9d26f0e754e4641088a2a713132427e528d87ae0f542a4437184de4a349c48370a71f1b5c198538d8d52041477e533ba676217a9c5c171039123964728186a71320bc3ff531982c21c4c98c8186a70f010404e47c78ae21f1a9c2c7750ead4d0e0ea9342a7071c94140838aa70300f4928802aa6ff06f406e5265a4ca41ca9bec5d70bce1b229bdc27f26e14de64418890a6ef02b406453758c8e1eda987c793261d4dce0978514a6e30b9c0155271812a49c29b7c16702d200aa9b6c33f05e54dae441885ca6d305ac959536782ce04640d153658ed21dc43ab53638f261c743ab53618dc21dfa9afc41326bb195c223535b8d2e1dfa9acc657056d4d5e0229218a6ab1e7c3eb5353a3f2119a9a8c63f05154d3e392838aa69b1c6c2bf87568f6f02ac32a87b6a697212c206532387364c8a9a4c7b3112a16ca9a3c88f0b654d162b887870b6d4d0e3cb85c6a03316ac80c5341909a225299fc11b022a00aa99ec5850a514cee43d8504a673058499bc187266b49ac44885b2a667070c0ad53318a461b22298c715082614c2997d20f06914cb60588448a65707642e353058e4e153a3d4c1cd091e0b349459305112a06b43d45329812e0244015532787ba4c9636b81250a094c8e0b08571039a4c0a990c12d068d4c7e020809ea63b1c840b782ed071920ee32387850af2058c38884130e7a20ec298531b82ee153298cc73d11cb1f34472531782ca1c541b8531581520722989c055044d4c46143838ca61f07542c685c6a61b05b42a6530b8c3e0fc241dc83b11c54c160e69304a61305dc393854ca60f00fc1025305a5164c0e448926b030d4c0604180a4a5ff061c93685b6a5cb1c6c2a652cb8ca60f7422452b5827e0722955d25100ed4a7644b88baa507377c6f784df1b0d49fe15792988f93072c0c380cd0f661f22937c8c1112149861208f34a4ab2274447525180a2014c0e45215801a1f3a45ec48f242a4a2a3dbc0c90cea1edc45e524b8cba1192463c711118d032e05680caa49300fc100523b89a63a2291bc82d06dd48d607d869d05e948ae007801b024148a60f392ca8eb701043ad5205a556089a175c3c905d523c62cf922891df155490248ed87924ad2475c1cd24dd16d63c585b491d317ec91b48e78c0648d246ec5a925c914be2d0852e91b71c6492a42b9878a0ae246bc2cf24fd23560ee929c919f18dc94148c78b42498245cc035245522660ee9248911b00dc92548878f1e494241ec5f924750b860f182e083e307740f842b7878a0ada13cc1e104f109f60f0827c84f7078413d4419879e10622dbc59f0b6d0cce1e183328437077c10d421783be085a10cc1df043108560ef8214865f0f0c19742bb878a0aea0fbc1dd03ed07ce0ee81f283f307740fc42e583c60b92256c3d109590f8e1e683e289530f4425444b187a212c2255c3d1095514c62d08530888f16942234821907a208240cc83d10311ede41e87b6836322640d847cb91321f2a42cc89910b1218e44c88629077226444347b591321ed241cc83b10711f7e41d87de902320ec408400d911a0032436c88d10d922de45c88b690c322e4430484d91722132400c8b910011fe645c87f890e7233c4394817919e205a43dc8cf10f5212e467884a9183237446d488391ba220a42bc8dd10ad20be46e882e902b237440a47f791ba1fda44ec8e911391e9647487a4910323a4440487791d221da42dc8e910b520b6474882c903723a440d48b19162230241bc8b1106d209e458882690a3231c4284807918e201a093c8d7024d209646b88248fa723543e9479b91aa1e6a432c8d510c91d964778764914723c43b248a191d61d9244fc8ed0ec9227647387648ba7227c2e947d3913a174a3e8c8a30ba51f3e45085d283631f4c0d847c58fa206c23d2c7cf0361049e3e28126801b1e9400647a18f4200323cdc79b00191f1e0e6859f0b6e224446e87c702c2061446d87130e76223c474882d06160dba922c1dd0bf649121b6c3c106d90dbe1e0836e86e30f041b845018b461402281c5a30a0514162d185048893169422444af87a212ba97ec59f0b6916c62cf85b08b67167c2d952df878e4b7a7c9c3c71f254b0e1eb92c2a52f079494b529983ca4a62945c1cf25154a8e31b92a2a4e70f5493952798d3a49e292fc3d524bd48e602b9238a4b30f0492c526787aa499a905c587241508160f282048403079410044678b5a119a141c1e905050a1e0f48286850b07a414245478b52151a213c3d5084d10861ea8420883f)) (q (ReplayFast.packedGroup 6 0x19169aa862e83c72f6ca2186450d12515c6968c29080a510c69b843103c6329431a944f18f134b61fb94568c8b2f6ca2186451a6630dc6b98cc70072315c69d8d61045a1a1c26981f70fb622c447383f907ea10ec2188cf517be355c6b48d450076035c04181a1013d19161e5944307ee30a465d8d3703ba00e462b8d3b1a5a08b434384d303ee1f543ed88b1080a1ac4a2e86450fa534ee1e383c90446089400d944697b72f6c69d9458a8cb0f1c1e4946385e20bbc2f09461803608aaa2fc3c70792517a69dc3c7079234eca2fcd21176a32da69dd443078e0f241fb8cbb176a34eaa2cc3c7079235e45da8cc697b72f6c68a9457a8ae51645ef545b81020a2aa2cd44307f234caa2bcd730efa1dbc33d843b086e35a46ab945381ae50a62dd84a297b70f24a29945728ba2f6c6908bc91a36506c12e8055045a325c668822b053a19ac17d85d50bc207cc3eb879f0c5e1bb436484cb09f22fec01a942897b7510c5ed83f71a6d349637686c897b7510c2188ca5289e2f6c31a83f718f12f6e2188ca503c61a143458bda994b510c1fb8d2497b70f24652822d04460894a0d80190bbe2f5c212853308762f6a652d44328be00e4a2e94430792015411585d50bbe51640fa87d90fae22ac3cf945b0cd6329421d8c67194d516e317864f07ee1bb43958d3b1a5a13ac36141e380720f2ca2e81e3078e1f443ef9461045a22640fa82fb051a0a5ca2d92b118e209745dc5461a886506ca2fc3f717995176a2183c90c16183411580551799516e3ba83c70efa0f2414694590bbe190c1158019050551661e3828d053a0a5c1428c6ca8af510c612945587ee30a2a29d44307fe101467d54518bbe08aaa27c3c7284b020ca12544d8c6a1f4aa25c79b0faa07daa24c5df0845511e2f082f6a85303941839428a88b21b43ee54438792510630f8061045550fe2ef8019045550d600c809ea8470ac40524c6b88961a0a633c53324bd318e2838c6180ae0fc262fc66b0c9d316e94d81f898af0f1c1e480fb0d3a0bda625c8ab0c9d3116001800504fa1fc41724c43892a037261fc993057e2b3260cc3c728752fb634480e5286a0d4c08792ef0d5d0aa662182a917da30646258c3f2845306662f8c19188a1dd41e3876f055e4a841d9860718a706843a84c49838a06e40ad4c4598be30641e382af076930fe1e383c9063a0c0c6358c45176b1a4c17842a998ce2ed463583c9078e4e5c62287750ede314c15483c718be306415783b285532ed41e483c7272e311462f8c19008a1dd43b782a92432175c1428c67187e315c0cf875107690aa663383c9078e4e5c6228bb5055230fc6248c5f183207f49508c5798d61dd41e3876f18961d4c182873306ce2b9a154cc6b18be30643ba876f0552319c629c75318960c14627c73315ed2ed66338c5f183201143038c49189e10ec218843718c2315c62d84fb033a020c04f8075176a50fc36485e724ce112c62983ff18c550fe03a836104d1509e1b382e4a84b19041454c5f98be3114a12830717da0beca13543d833a479aa1dc081050550e63138af4a853043c3df8898a84b310ca11cc630efa1dbc633867b0cd62bca97ac03525e950760a7826098bf312411683c707920bc4177924f272e1a4c06f8c5f17da31ac26b831f006a180c97ad29b03ed31266248c1928460f2497a8ad498934bd41e49425285a311462792f518d631245f69429006e137ca0e8689286b0b8c40794318f82043aa16c3c707920bc417785d900260812a0ed41d06163112624cc6b078e0f249cb942d188a0bfc624942fa8560d8aa12d42515a950a61e383c901be03941778c44a5eb50d41a69431183250bca1481590a3e318c5da824d07fe284c36b812527d64bd428254378d224b0aa1ad429189250c460c8c6304962832a19d21327d950c6a1781c5037250c49408607040a00fc383815aa863313ca188c6302b210145da5431a85e1dbc3bc870aa85f50a41e48af506c631241a98a0ca85b31ac1e48c6328562bd41b186ef189150ae3b7877902a21c2aa11d41d188a0f24a115429a83a31141e494291832508e17d83091892508c6355429a83a3114a128c6b06160bfc5f6942782a23122a12d41d188a0f249408bed05fa3124a11c70706c5508601f941f8c0e0812a0ec3c707920bc417793970bb21a4c0098bed040a31ac18f8c18a8370f24a0cc05504454e9e32a93a6a4971254925541787821c4c44e54158bc20fbca09c4bd0a2950463ca867aa6b71a6c9ad540f8e261cf2a06ceb1225e0c7c7a9540b8b76126a0f8c03503e123be16388eea813072c0c354078f2e076c24b85c6a80b1b4c378535d81624d72a01c7690eee19eaa00c5570e221e1c0e6934507424e4a9ffc1770e4e152a9cac78727294ff605980b500554fee0b4816727f301c4036802a82bf057c0c353f7875a4aca9fac6e706954fce3c385570b6d4fc62aa841308da46d29f7c1cf08f64dda9f6c1cf091616e29f5c6d7024a0cca9f4c571030d20c640e8830a63315e498c48a1905e22829f3d08307f241e29f2d0ab1c9e09147ce53e384923cd2937d26f0e814c661cd9318a7c34f849f18f55048a415a9f1c253049a3c9a9f0cddb1c12091c6d153df9126225446688b70df21d8c33953dd81ea00aa92dc08103d2496a9edc08101494f66021826aa7af07340b185592607) (q (ReplayFast.packedGroup 6 0x1b1a3ddcbef09e3513c601843118250ee63e78c1f07721eec5f58c23060630940f183c709e2306c1b388e88f771f3c61287bb02a23082474cc4f154d13c6a278c2d086230ea1dcc7cf184a307c3dd8c21077230cc3458ad1078e30ec0a88beb09e230d41db44f1987617f43958c2f187a0c2c67086b087731dd41e3876f07722fac020819b01e20edc09084f309e21d421dccad111d2230c6178c3d0d120c2c61483b8985f0f1c6174c35834210ec61a48e9878e1f044748c3d185f30bc1db81a1288530be3a7944291d30f1c185888d185205ec1d943b98c020f1c358872b0772068461a88e9187530a63448601006e0f2c0f181df055a30ec60d863519c223a461a8d610fa2185421b8431185230bc616844b010614cc2104d6181ca342e3e1810e99c300dc072943111852b466708c3309960f1c5688c3503420edc3a78c3d09be2fac07891e699c313540a88bea8f770f1c3dd8ce11a16358461984d517d6066c1db4d619a1633841e38ad1076e068461a4d0b9a16307a670cc1f19c2342e61182f903c60ca45dc4ce1983e338461981e306520f1c1e48ad1186a1d3c0d08c3d07660bfc1568aa5189e306a568c4db17d601045684ce189a6133461e874f1869315e2eb85e70d852ee61e48ad495a3066c90b47bba88e307c3dd8beb15a2078c19483c707920be4611819b07660ab460d8c1d05662aca568cbeb03c60ca45dc80e915a230ca5dccbeb03c60ca45dc8c330d160b8c407880910da22fc2578c57187a13e41e48ad698af14ac358872b0ac230d40ce84f70b312ee60f1832915a30f242768b1a8f77307c0f18329183a08dc17e803701ca043c3dd882506ad1f3e5dc8d0b15a21f3a629c03702211f3e62b8c33184a0f1c1e482ef272e0bc406f802117d61a142f3828b0f9e306a61bcc5307651f3e61d863519c20f2c0f181df0f9e183c61b4ce189aa21b4257852b0862497c6164c4f85663072568c1e3078e0f24a2b946d05de0bc4a1680210bce17641458ad128d6305c64792a119f232bc1598be319ca097c5f384051af12f8e1878aa895a30f1c1e482f10bb24a84a2b946d17c60f241e382f10bb2179c177802105162b4467087750ede1d4c6b08c4f18e5358618b81e315ee1ccc6b082b31929358618b8aa899c3078c3ba876f17de4a843a98bf917e20c44a374ad1878e0f2417782f10bb2179c010828b17c651b4a2b81e30eea1df43b78ce117de4a843a98bf917e2303c33d8733056619ac5684ce1878e0f2417782f10bb2179c010828b285a2f8ca3681e30eea1dbc6708c7525421d4c6738d61192d51be39982b3156133869508ce09ac30acc18e8733156133863ba876f0ea6313c667825f178f2f1c2028cf4989f0c746274be3a8da35f4a2b8d1b18262f8c67083171ac135ce1558c189ac3078c1e383c905e2179c66d8c8b1ac232b25f1d42d04be2f8c2028d72a8bf1f8410c4d6185662aa2685cd0b0c0217ec68d4d0b878e0f24a3585fd176a35f25dcc2d917721814301945e97732ee4a2b8d0b18ae078c6078d6128f251bc1178ca8a8df00e4a375479a8da35e2a3bc019014151d60098021013d51ce1e383b501320edaa38c39b162951be18f946903ed0aa60fa82a90fb951b61e383c91769342ea2b8d0b17f551a626b80e7253548ce26b86872465342e64b82d918ae342ca34828d11aa51ae16c945ea8d3306463a828f11aa517aa2bc3c707924e5a13bc21304ee1f4aa2ac1f7045e08c464942d185660b4266dc3c728b52ee61e383c9272e2ee2641c6ef0d5d2ee6a348c57078e0f245dc8c091906134c66d4c83990610145d64c83878e0f246418cdb976a305a641cc5718121a1c5eb815928a92f5e01c81e3046a22643ed88b10d5e1bbc0ac8bf6977351a401c81e3046a315c1e383c928da22643ee87db0f8222c45dc84df080a515c5eb8159021e336c06f86ef05ee1a143574bb98072078c11a88990fba1f04a358bb9078e0f24040828b0bce0bc25dccc57078e0f246418c8f01ce13543498111080a0bdc0bd8bb90802004c010809f01ae31faa35c03903c608d444c81e30c1e0f1c1e482f10d0a1a4ca35546da8d200e40f1860f078e0f2418f82ef05e2008434285e70d260a2c647946b107a32baa35c3cb03c6077c3ea87d30c6a35f2a34c2d9078e0f24a34939728be0c7c5fd546998ae342c1e881e30c1e08d40ef83c707920bbc9cb82f100422fec34285e7006a0a2c44c8c750faa1f4c31a8d1aa8cf0acc64b5465853a0a5c6364c4586ce3112a2ec2bf1595516634892b6a8af039c0875455862a0c7c5fb54478bfa30eaa21cc35087630ea69dc5e7051533ee39b83a8994b0c540fb4bcd89ee0482154c7ad00d5078e1548bcd03c52f7e27592b6979b2f7c69d9443179a329467d543f8baa48625e6d4431a762f32a17c5d5252d34ce3039296979b0fdc2028bcc97bf34eca218d151a660fe45ef5355878e0f24142943f050534ee12d941a83c7078c69d85f90bee309269dcd150c0a30da0f1c1e3055134de1638ac29a5b03940874cd18dde2bd265dc5e1044931e62f386c497b70f24a1741e397b6078ca328c79197630dc1848cc69977510ca2a946528860c241fb8cba98f330941848cb683c72f6ca2181e319f634546128d1b18f232961ff8bc898f3510c67d860d283609741168c9719a20a7433586ef03e6) (ReplayFast.packedGroup 6 0x16440b6859a8e5f16442cd872d82da153a318c3350451184619a82f28b9b342c43744f1811602341c543bf8dd24f3a16fc01908450b4e01c81f884ef09fc0b9838484eb03a418082e504ee07e2139c03506ce039413e87f30fda20343ea82e50b9607e2138c21905a6201c3f2421380820484106c0210149077e11781f482230ee43e7820d05be077c109827102220c041838bf8822309c43028039099609cc5fc8c2901ca1f543ee88650f82044426584eb09ea33c41df8cf284e709c430280390996307c3ee87c11a5a078c1e3827284e3181401c8bf319660c6460f87dd0f8218440c0872c8427181401c87d1042632cc60f87dd0f8232cc5f984cb021e044c5f980e71986060452c42138c0a00e41e584cb078e09c460b8cf901ca307c3ea87df15c22ee41b38213191d09c60f183c704e22fe4139c4f117de0d9c60d8aa684e3181401c80e504e24a6c614427181ca1a243028039183e1f543ee87db10121f0445882e5111a0e6c35841df85be08341dc87cf03be09c43e8803909960f1c10785cd0fba1f0413981a107660edc146872b0c62078c5dc832904ea2fda318c6050b9a1f6445581e3041231bc6588ccb192208c421b86350c9e0acc5008cbf0cca514c13042738eea0f1c3b782730ea20edc0bd87bb022109c61388c350c6109c61388c3504e509c62e68271199610ec396c4f519891846265811101ce13ac66145cd8c0a00e4a2a81e284e3039401c8270877f158c61641df87720b7c10687cf041e0d3430280390796132c0f181df077e17343e88aa517e62e945f78c13182e0a5c31a868903f22f5c3ea87db0fa622c430986110d621abc396872f113a232437c4aa58b9a1f4410784cb154a181401c8ab5157609d40fc4abb841e34846454ab5841e181401c827528ca07e2552c7d10072078c0ef8c6f1996333414b88b928d2330c21d8a5989d233123e8cb1717e60c7c66645cd986a1734318c63118260c1c665463184e60c1c61d45cd8c0a00e431887dd0f8209cc2e687bb81ca30ec665427384e6302a318c3c7079207e40fb828d045a0ed435e83628b9b132c08742df841a132c1dc87cf196e2fec01a830701ca0b7c1078c750b9a346c14b8c5a85bf32dc5fd8307006a339c16f8c1f0b9b17fc68d42df996e2fec0728307006a09c6265929a841b1eec106827117f50b7601080a084f3180c34481f705c609de40487d484e30ee43e78cb7060e2aa41078c7528ce078a106c7bb07721f3c10642118e0e4a52106c20d04222fcc26d84df198a30d46664211841a0844138827709b6303a13bc20d042209c413b8d6909be135407283070422181401c83cb03c6077c3be81c7034209e40fb87d5186a359c16e815917ce01243cd807b1a9e14cc63392730b26179c2dd84c10a0e119216ec1e3079233941948aa5056632ba13cc1e3045e30d4657427783c6302c61a8b17182e31cc2698c090c0a00e40f181f704ee1f542e6860b0c2a20fc5ff850707d60fc4221801b098614ac2998c0300f61062138c1e3046a183c1388273181609dc61a8c1684ef181401c83cb03c6077c344830909a607dc60487d50fa618c431b8c67180509ce21d8c1284e3078c11a860500720c1c07284db09be07dc3ee87c104e205ec084427183c608d4302803903ee1f6445587d50fc21fb43ef83cb078e0ecc0f1860f03be0a341388d7d195e18d415987d104f20b7c10b4271878e30d41db8d6d194e1cac31a8c5e8423083c5f784db09be321461a8c8e841b083c1068bef041e31bc1838aea841f0ab460c420d841a078c13b8bf3199a0c7c64882b31555083613b8211162e083413b8b170c0a00e41e58c3d051e32ba106c0e50c0a00e41e581e303be0f1c3448275117207dc1468ab5041a083c1058abb04e209cc90a427581ca4a6a108cb170c0a00e41e58ce1189e2ad40f183c714f6296416e827504212f5e302840517ae2eb258bc309060e305a13bc277162e30d42178c0a989f0a5c6094b1780f6078c2188ccb060e03946768ab51556084630280390796077c105821128952ad61e383c9162e2ad41378a7484ef09dc3028039079632f460183071a960a5c61e4277989e304c665860500720c1c13b81f91a430a3c6564277879609da676c60500720f2c670c28d1879313e14b8c4f17e633843ea88650876302c0d0874f0b3214ac2998c09185b03a46164ce18c0a00e40f181f518e708d46074c4f852e181401c83cb186a30ec1838c3d83f209de13b87d4987710ec6624c35878e0684619c74f076d30b634584ae8f770ee43e787bb1966339c5fc83cb007218141838c290faa33dc1ec843119da513c639827783c6077c1e383c915ae2b8c55582df04ed30a60f181f7045e3252109c1e303be0f1c16f8aa9042608443e8879b0c6201e414547bb87721f3c3dd8bfb0f9e32dc18081e3078e30a463a836728ce2a9a614c0e5006a0c04a278cdb19fe346c31885d70bce0f3c2ff8c1f0faa1f7c4048c2d0e5630a2617c32906b130b60f181df0d96348434487330fa20b8c1098ab0985300d418085ff0542307c3ed87d9106e22ac6148c7519b618c464b864f0cd63452614c3670749308e00582e4983f078c0fb81f9045e0a3414a8c1918d9306e1598bf08f770f1c1ec8c1b17e60c0457183670f75306e18c8aea97d71f743e0810895a31c1c36448e98e0e)))) (q (q (ReplayFast.packedGroup 6 0xec7f250dd810202827fec5d90bae1754a42833528c20bca784c80b0bae2a1c3388f8f1ffa09947b394c5050a00847908ce51e113ff67b385d90bae0a1479092151e1352c47a44e7789e21824405c60704b2097c0ff8f09150e19c473b8fe510152a8e35486a715453f962eb87732965202e2ec8a631fca202c7298305063a37e46b38d969d03175c2ea844d0cc5202e2ec85d7050a530486e880b206a0c1418e8ffd1ace3a02405c2b3119e202c6bc50dda38a0c1418e90dd1ace3ba27f2d1d5060a0c748718d671ddd39de3b985d90bae3f9473b94b3a7763c427ddc0f305e53c461c593bf02e6029273bca63060a0c747dd8d671ced3c2612f89ffa28e101470c44f1a5323c4433584f104762a1c14f82931e12522c78b44f18bae27fc14f82931eb63c5c2188437050a3d7c2788f609e234a642eb8f671e22531c33894b329970a44a64d3bb1e41531e94c8f8f1ece27d41488f2101023ddca6284051b5d531606b803b014113c63b9844d09e2108aa61c64d149953062269266a97f28cc1cf8a0ca96f10141fb94b71c3152f602b83eea96727fc788c23b04a652cc78854bb8bb2175c3b9948b290a0e2c19a80f705e552e65ba839f15e552de8a7923988a248e2a45c5d70baa522aa5ac045040152ce2ea93131b5d52c61b38a78a8af0394a2b548b844e006414354858ee651b61c3838901120a1a807c5d90baa0cd4318801b05ed353e6a7829f052240ba6a7d15d0526403a3adc1e70eb50aa601882a8986b135c6a742758d1609d25dccc35177109ce181827297db0c5c5f653bd8ee64ef23dbc2c70f6d0bae2f582ea990717d464153798aa64de2919c31d246509e6184827897f71e0c5fd536d80ba4db29f4c1cd27d14dd62439374a71b15dc9c647c7872a1f1aa25c0f7291550de0e69484a407073c90154138ab251b293cc5f924f14f0601a944a97bf0f1c5ef535f81624d7a298c1650a614b2e23a92ca9cf3079473c45b58b3e16d28d0c135234134ae0188d2a97af04b45eb53458dc2504a925c1d5278122e60e6934483bb077445c44f389e650da905c0b7249516a62d4920aa95f40b41598fdaa95b0fec2008f6aa957243c15e8914a9530ed4a53c3bd02d60e32a32c4d728c952969f0824304a236b2a51c5330849067e022819f0241528690e8120985f08c417d8c2ea75716149d543318daa0cc2a4fc5b7293b4e7c22453ab89665262937c78d0c8e49bc9d5549b8042004c06c8199013d52660b6854aa92f1ddc3b9869f25b9525602f83eca82b006c0999414a91b185c1f753e380b607224cec47d090211fc4ce51a1843a0d228b8c24f04aa4f8a716c1d3016a0722710c4d909be3be270ece1d1c4246841ff948c9c4338747168e2107f6389270ece1d234245c4a464e1d9c5a38728b8d1a1080e45c2a46d48d2309468620191a09ef70fdc2008f7aa927524c1fb83f523a5524e8d88401234948960729224a923183c10c4ea19d420c241838ee09d433a8418f90d8a91f523c878831f1d49523e18483071e01468620283f92341523620383fd22e938b6a468e4307ee38b2a46c40107ea38c2154c2330551522e0e081bf29134d6c17a54878b5a02dc0e454858ab24bf28a9d485087610c48a95485a28610cc89f4b978b3e168c5cb54838c8202342c384249f171a04132865b04553bae7758f8b063e473aa40c65f0bdd480e16380ab091e480c945547f8ed61dcc3a8547d83ae23749c593f8a8f705841c9878b039a156497e8893111e2244466882d24d61bec92c830b03094e2e2d4938aa8f3074403a8095011e51be906815aa8db058ca3453798a5e4de42d9546b839a0612a34c1cd030d519e3c593cca8cb00d418f8d4ea8af1a2417154558d261842a27c6930d89489601a922503ed513643b88c8a8970c4c0fb54478c0e096410254438f164f5aa18c25b00ed50b62ec8204a79f181c12c935980860812568c60715a14a1e94392a2a61703bc09052ef8f7e4902960cbeb03f14a7618b8cd0a53700ec04092428d5f135c357529584b6508293cc24d03ed490601a810ea47b09ac11448cf83c20a4415988cea45b066c8f35215866a0bc245ec1cf117936860f085f3289935f6179838c973f15545cf4c3589d630d25c7c6a7171d09c615982709af3183c0248241043134ae2fc923c97ab10141fb84011a56342c5ea4675a53a19d26bbc6931acf03bc17a42d38c0a0b4a6b0c03f2431227e466889e9a9f1a1c661922c9a971dec3b68d498b4e16b433d84989a5b4b5437c4d19991635246bb84311a3134861578d329a1716ac2d68c1299e317841794ced8bce1322672c69305e933863958596999b13d43a94ccb919a1be2661d2ef0d6132fe0589358997b01141034c8b8b5216b49394c738df64b542d84c5f87621d5a62dd29d0ced228638a88a12735313e46988c90412225c40d8333187b069c2dc4c3b8566086261ac691258130a607884c2983f0f5c93c4c1b863e07da609c05707d9302e3c3874098131c9c0bb838a9807079c0f2826297ff01849854bfb8b3e15a435185b517cf4b5437a4bdf8f2249025ebc35b06912ee607a8bde974b013c10c4b17962e0c241858d80962f362418f8da0957721b44074ab58eee19e2552c71b0a8d29662ef8226901b190421248078b7612623f9c66509451f96025806a8fa3055c0a281c88f77) (q (ReplayFast.packedGroup 6 0x382c202910e9e8308443044e5f9f02397c1858f40a9ff01fca7f54b7810602827e8d4b71fa20b344ae464982b2192278cc25f24910b2e165950c8c93521432489ff2a26543c13285d50bae4eec78c4f8982ee0e327b6cf6d1f123ddc2178f98aa27544c4ff950daa1a28baa8cc061044d545e6cd823b1b5954565a4847316d9544e4ff82cb85960b04501548593fe3c7ea89945c9e3353cc6cecd9d290a0a4c78f83ff1e31544e16082cd12dd36766d782931b3936c658b8db09e373e3c1498f1aaa231a945f385b8971f1a945c74bfb8daa2fea71ace351ca20fdc71443bb82ee05b41dd48a380be143c1f848199032228aa71c37505e9531e5aa8b670aba2dd2324c4f113fe181c324929928ba07fc2ec85d70baa1dcc3b58663016e0d6c0eb94e3277653c4a63838d186d543e2eb85d529995176a2e8990aa1b0af456554b7a96e3f444b055098cd6461aa83d5092a0d532616d83308c9353244ff82c1059a181c2eb85d50ee61dac4b7866324722aa43138649159e1d442a894d52a1a2b22a6ac49329a9543631387890ca212242d88895116e192c339550b9daa388478055098ce219bc77f55079dde19ac776550589320372324c6490d4a478aa7bc7830d4a1bd24ffc9ff150d522e7c882ff1e8527fe4ff94f72915540ea728a88a8c351847ce548ba916539c13555018a4e2a22a7fc191013953f600794f0a9f71c1c30454eba9f619bca7554fb9f3a19c47c754f98b761d42a7bc9ff02b21754a77866f0cd63e346d6948b04ca53cca7acf7d07f23dd2a79c45100c20fbaa78c07f03220292a77cf9d1b5e10147bb54ed8a3a0faaa42cf9d290a36baa75c66b1f194d2e9a5885ea9d3146453f54e780ea4aa29a0d3410b7153560ed85d70baa5352a6ec84d11a152161ff8f7ea1c71e2ca6149ff950e5374871866f13fe181c27892a929ce298c2eb85d50efa1ddca7494e5290a04b499083b303ae0dd4a438662a9d3175c2ea910d2256198c22684312241539e30387770ed61c2c54454e586a229caa71c77d0ef60bcc178837501e60722a6ec4f121c627fc94c825f0cda19bc30394dd25520d342eb85d506b6075c53986d5290a198c4da80b701ba124c54294e1839a530aa6ed4dd253152160d0947f2909537e1ee8504a9bb0d8454454db8daa1bd24ffc9ff21c553669dd9020a1c713c487194d9226e181c8f18a6305fe0c5c8778eff01de1dcc3b5819b077a479c27b8750a9b34a6412f8e4f232e175c2ea866329b2100c8e854d988a2535e1fc91aea9ab037405b8662a9a70ffc2029176a1c7438c54354cd8cc602dc97850e3a99a181c3bb876b0e16438a6bec02100fe35f2a68ca67152a1a9454954cf80420272a66d0e329930d8494c54c78bb2175c3be8773076a0ef40b58197290e023c1438fbb07194aa652b82c712c93e160d080a29cef03d42644a9f84a64aa2278c4f11cee2a7c149829f0bae4eec8084a9f89e239dc7c28a9f150d530e69685b8953f3d94337876b153e1dcc7aa8f8d0c8e2a2c3a987570d761b045448a6305f20c3c1aa8f471cce27d4077826b00ea01cc95781209f0b1dac3b986070ea652145434a9f953e181c7b2829f1f0a2a1aa5dc44d0d053e1654f86071eea175c3378f8d298210c47c34ccb999616e254fc7730ed61d4ca5d8a9e9ee71b5437c4f6d9f0a3dcc2198f6c9f0b10c421d8f849997224c36a8ccaa9770a7c543829f29092a7e54f8f64a97305dc2a754b7859228ba550c965059e27d254fd29903fe2a7c14f8293296e404254fc7730ed61d4c54f929903fe2a827f2d2d50b712a867f2900c953f45ac94c9485154229bc3528361153d52de2eb8fe505093f8e7f182391ca152163238a8a9cef13c48b494851cee1dac3b9875323c644dc1888a6329720b04a5854b3950e522e4fa82c514ad52163038f9c9f7f1e24a424e7789e245a47df8e76a90b1b549b8c6730df2403e46688b49f7f1dcc3b587530bae478c7df8291277640ca7dfc5d91516298c18e83050d4a3bfc8778a8906ba1b3273bc4f122d2175c73b82912532532273bc4f122d239dc7ce4f09912a22dc3394e7793ea39dc7f082392492393a73bd48b297640cc8078a7906ce43ba278c5d71e1227fc14f829309e2181c73b44f19e1213c44ff8293053e175c3b9876b0ea639dc3bb876b0e160a4c14f866b1f7e07fca4285db0bae2dcc579921506a240545918081050a4c848d09370a90b1ddc3b5870b053e19ac881921596ea2dcc3528af29f7f19ac7df8251145d3efe149829f0cd64004a458fbf0476530a784c5d7242a3c2490a84f10eee1dac38587730ea65214a5c9439073e189c5bb54b195520e7c5674cd1a06a0c4466854858eee1dac385916d22021bbc5b9923985822b3290ac4f1242a3d5c12889f5150e09ac3388f8f247251867bf83f71eed48563b587770c0e1c2c54390e38c4e2a22806ca631d0329e41ca8a8a90172a1c4fa8629151113c62eb880b13fe0a7c14984f11cef4eec78b44f1901613c44ff85d70ee607fca598293053e175c87184371cee3a0421882852019438e142900a93ff19ac543480b8bae202c4ff8f098c0e532c7b349ff901613c43b9876b0ea618240ff8fe504be175c4ff8e771e120a441428ffda03e10146eb4f09a96e451a4ffc25f0ce252e44ff4e77850a353a405c4f1101639dc7848ffd04ca) (ReplayFast.packedGroup 6 0xa4c6054be7839a256240ac78b0d4e159c5f342d589e2197433285d50ca21ddc52b95a9017e561423e881514062b0416a8075100a19f43f095ab2b5a2acc1ad8bd704d653cc303911ba23638d41ff9138ab5b1e2c36a86f511a6232444b8863103616e40d481a708922e9419955ab8ee61dac35086a70ea61d44561838f0aa2163c2c189b928262b1aac2c1d70bba176c2ec877d0ef61ddc1a6835114062acc03a826b025a4c848d081ff25c7056c6b380ef25c520563bb865d2962280c5608acf00ea1a94ac28ab306b64c848d0826b05b252340f68607102956163c5859f0ee619441e186d50dea234c464889710fa227445c85b1264e1c444dc85692b0956a62d784f12ad71974ab555859586561456355358bae1dcc9339570a46f19f432e85af0935174e4669534824f049c2e941a591b2069491b55a78ada16c2ad2c6a70d4a28faad1c56d2b3f1e2c352959eab431e2ca70559f8ec216c24b3c47312cd1d864498891119a230437a87612559504e0e69412a8d704140b08473039a15aca3554138b6622449359412ab3b0214143559b950656669cf935ea047408caa5828f2059565e5458acf057a28caacac53126d74dac9af502f853a40baac9c46b2b2302c499dc1252675563e2358ac0ab1b1aa457a502fa05e0a3c7c7558b919a4f32ac4cac9057a28b2259c4b316c1561e236949ea973037405a8f8a89670e7c3a0940f0d522cdc5ab84b3297156169d58ac4a6770f7436b933aaa4f28c415e8acc902b1e0c3528e350642205446595270df5560e123822f1b85560623e846b1519444e895911307ee4422abfd4f3297a0992a49d49323320fec8bc4be797ce16c2abec77729e608ac02e8514a7231c449c8557baaf655f2665c1cd199555f67c6822f1fb54bee98992faaaf7091c11d8f0caaf3094c11c82451e1d55de278864d131215cc1ec867d0b76464aabac607233555be3b9876b2add11062b983d90881532e2b3864d0d46302c14d94caaae715c42b4855712b226249d5898caae3161c986497592ea11b44bc556f8c0e53e2ab6c65d093522862d088a0aad7126c33e55698f160e7c32686a50ada1d02ab3c78b0b7155962528514aac7008400d80bca6934d240625335a66a060aab0c2c92abe259415e896eaabf2574164d55f05920b0c52b555f93ea0afc501555d82720d2aaadc54f09d2166aaacc2451ccd51ae99a946a9fa30e847e85557919a536aaaad48f1cbe0ffc58b5553824a140aaa7c4891f7d54f6032826491430f0c450526da4da4bf26d8c253048a36c2a47d48f1b6354f4aa78f9e962f2c5c6d855519e02100476c4fbf8c4e3efa807c673201e1beaaa7c30b063e3d1aaa6c3f51ee91f9624487e4a7230f0c36b939127d54cee99d8448aa973dec7c65549a4d60622954cf1f2551551e1ec840ea0473dec147902307ee406aaa2d49323113dee7bd8f6ea5f33dd41228e24872f07341cb92f8aa8715342a38171256d55063c685b8aa7f1e342d8553da91e399a3e3cb21164e2c544e4878d0f8d3a865a083dd169d397e7508e5ea5b301fc2ee85db012a4b62a9dcb5713b254e61ec81051d96363c1ff8ed4a6e31e249b85537964a2b5458d86270d4e0f648cc55358d4e1bd2a98c1af0891549e20283ff22f1409e20283ff1ed536a66d48f6f080a3e323f2c6272a6113c6a59951d00ea177427887e5051e0a740f694b30bae09949dd85d51bae40cc1ff9527204e53cc81755338582189c56655318f1a3c242dc550f8ada2a523f2d51d296601d43f254d781ee0722a6ac0b700fe020ca4388a308c11f9654385dd2a3a13c4a5994d729aa11a43f254d78bba13c40f6826b296551be2ee85db28dd5356a87951c8553012415454d38c2a0f8aa3dc17702de131a3f2c0bf045a07b42eb85d504ca198c9dd94d528f653cca608e330cd61f9471dce3b086238923f2d5330be200c40fa87dd0f5a10c43f291749c6738cca6994d6a8f702dc0f68265069a08b42f885d50ee603740d981d3150a26d4a98866b205a390c01881f50faa1fb470e806117fe141c22b822b0a9e46dc1ae8a8325462a24a3d8a62aa6307b413291d12a62189c0308a8906ba08aaa99d19f07f245fa719ce331c9e0fdc7135531a3a239141ff91a2aa5f04e41a4552d8892216c424552b807207daa2fd45f0fa954a6819901f07ee409aa93c40720655496245878b2a3d535ea6b9196aa471dcc3b59521875e1d5a625cc4b0fb1547678f951c9ffb3ff4819551f839e16e4909d21301892e9630a8ba4aa3b4aa4543551b834251faa89d48d1c394ea607b94e291cb058c47293a8a9670b2ca594b1783da2c5c6cc83071bf50eee1dd854caa1b04140c4c189034a062aa66c03503e952161838df6a8bb148c363489b820a226a7e8c571117249b40c54aa19fa22a84543523996ea2db457989d7166a1e1c3e345958a9e1652802c97f06a225ca278d51309e201d4a4242cd859a26226e5c2cd132527fe03a8f1e8c93094411b8f0e89e319244ff84f12a261ddc3b5826b0c0e1c2c02182690bae17543be90050cc64eec6e5923928ba0364a789487025604b411552398bae1754331877d059a0b0491c896f155203641a894f1156604b4a4350058bae1754a668f1ea007400c704823b1b6d400e12982391f8d3e060eb95049b973e0414990051b9610148014f81a26e))) (q (ReplayFast.packedGroup 6 0x55fc22348dd8baa394c8f183ff080a46ccaba957e8fa7138c2788213020e0eecac444e389e2084c08384b3950a0eee24b867c8427041c10982c90776149c61f43bb89e2041c10982c92ac219742ea83bb09c6261c4ca85230cfa26241ec83e10c0e55fc28e84b31315138e27881070592558432e85d5057e2b0456785230cfa2b0c1ec83e10c0e55fc28e8ac509670f747b5829d22ed0eee10983bb020e0b242919576877713c410995610cba175c2ea864d0776181c33e957f28c2111e9dd828f2a510eee10984f1057e193432e8ac10e56175c3b98aa929621a9433e916d29823e148e283bb08262b1a164c98f057e2b22109c107150a54042788107150a259416482131516148c33e8a570cba29f405885d52ade55fc220ca7f07b21dcc32887770a3a16ec54083dd267645cc539855b0aea0d6c9908a83136a1314a4c43e18ed61dcca7c42138dda084c395945c8427298c32e867d0d4a084c53e85d50a3a0fac54083dd0b7646b2109c5730a4629fa083c4f103fe041c278865d0ee61dac328877704260f8411682bd2a4e2b0455481ef0882193456786bb0ea21c2c2a8835f0a3e2acc562933b264e06a443b934688831754220860729de52f4a304441958208b43b587770e1605641af851f044a0fac5628a9f07ba46ba1f0c213020e16bc278865d0bb217543be877b0eee0f840eb844709c601d420b867d15ea2d2c2598b770882181c360957f04d609941ad822b001e006400d8059025614a40e48515014a05b42634441820e13c43e9865d16961dcc3b587530ea206844ec81cd0b6619443bb8893111e21cc42d932d26be0f6c1ee8b6916c2160c2c3812f0a2a2d5c4ec84a507b211023e9c5510ace51fc3608b5689671e1c2b683970c9a1dcc328888f1122216c460935d265a4d7c20883dd09662da2271c4f1020e0f8422382130cba289451880b1141a138c35087d30d76565a3e9c787073e15b4326874111c6225c1cb44e38ed619443bb870b06be147c50e933b1451111e5668a0300ea105a1f0c213020e13c432e876b0ca21ddcaaf83e1057e264c4c3836101621c2c4b986a10c0e1aec35f8263132a26241048787073e15a460543e18ed619443bb8acd158225bc1b081cf015a1c2c35d86bf0a3e2b3c5618ac50f0e0f82220c10509c5105e3b5877706c21c2c303826a87c315a41ee949e8427041c278865d0ed619443bb8a5714fa2a24109932d10be216c43d888f072e2a2c35d870b06be147c539932715010e5e3c395a684270f7428f8a80820f13c40ff8213020e1e2c278865d0efa1dcc32883e103ae2aa433e8ae9082e2bdc22085b1111e224442d926b26ba4cb49af841107ba2bbc576957113760e5c570817701a24062220c5510ace51fc3608aea882f1e2c328856d0c9a16c4447889110b6215c99683dd15da14642208aea87c3084c0838aa9057e25ca109ca63020f13c432e810704260b5415e847315810b562398a7c842713c432e810706aa1e2c3b9865104260af4560862d082a2b3cad586fb11a6225c43185b90b6206a40e68555088e26e456384112ae1084e08384f10cba18b41aa878b14ae29f41098a8b2b3629fc353856718e5084e3c587730ca21a9437d88d3112e218c45c85b1265a26d42b4855707ba29fc54193ab1501041e278810703ff11a433e419f88e62892083c4f12b52075c08383e105aa19743c585d50ee61dac3bb841700ea1f4c1a6835104d209ac30381ff0ea61d442a885b1111e216c0cf8b1904564d749af801908222c7ca3795710b06084a0cfc12d2642056c077819e8fa701d40eb878b0ee61dac3e989130b62223c42d891711ba1b043a98751071e160c2c78b41139a504c5a24b418ca24cb49af83dd0a322d6a48bc78b0b62223c42d8893119a21cc32887770d4e2054a3386d5163a2c6409783d9265a13841ed956491bb1e2c03a81d70fa6244c2d8888f10b6175c3be87730ed619443bb8b4116364d74996935f0f3610441ed8ea116a21d4c3a8812f0a2a55c446e8537249e4c441d949138aa2159ca3f86c116361e6e36a878b0d42181c37a8c4f04c9105e3b98651144a105c2d8888f1122216c935935d265a4d7c20883dd145628a4ab88519134a289c1ce950c882f15442b3947f0d82289a1f0c2d5020e13c432e95a903ae17742ed85d90bae1df43bd877707c201d433e8417069a0d4413581ff0f362c9c096932123424b8a3cdc78b0ada16c444888c12ad1105e3c58415082e16c4449888f10e6216c5a686510eee4cb41ed83dd16c604bc28a8519094a2d6435383d909c1105e3b985510ade15544ed8b6b02da53042a64415873e568a1f0c2d5020e1e2c37684f10cba19443bb9597144a1a941cf80b10ada302cacf8209069a23b4900410789e219742d7958109e2105432e95a9017e0b543c586650ca229f416b8913122e2014acd8a7f0d4e159c1ec85b11126223c439885b09c2139c9ae932d01ce041c20b83e10f35566e3b9876b0d821d442a885832b3616c23e9c7730ed61ddc096835b264209ac0ad860701de1d4c3a8819f89ee067a20ad5a905aa13c432e80bf078a1e2c2cf86650be2194453e82d71226245c54588050ada16c4447885b26ba4cb420a83df0fa61c3c368889cab5b225c43185b125a64d742a98959082255c44c65585817a0722605c5b1111e22443fe88c10576) (q (ReplayFast.packedGroup 6 0x4eeca49537f83664dfaa49d297042551a63be87730ef61daca2e92bf2639517606b8264a7d30bbc35c949709d251fa98ec0d704ca4f1411540278052009c98e92dca68f11f42358b46a64f11f449f531183d207ac49c8f89125111b623685b2a5ff1634a035007834a041c803481390260c82936c56f25fd487e2b8926d27d146960e78bfaa06b160c5635007a06a0a3c94b8fa0a00318ec142446f88de104c8dc4db19b624742718c043243d34b6696829f0522401a696d00105264402639c2931e2d2a5e2b788ea951b16c437a8551264d0cce0e685b71126224440e926b066606aca344a83aace1b4c6964a7783d60d2a443c58f110d296e1ec8ece91bb1ddc8d09231027252345a08514834b0694639865d020e196432d88dd0a4e2a143288a7714b61dac3bb92eb0d261c2a53bc1a518e60d7c32e865114b7147c54149678c2e53ca16ac47307ba38c42dc41a5951206942918107034a31cc28c82d512ce01d40eb865b0cba0fac3288441234a296c53b8a8d152e02c470e84692675469632e8651150729f42398a8292cf31cc32e81a50a3219445428a810f16259c52b8a7d12ca0f74a2e8e31a73e4cb24b3c48b12cd0b56639865d150a0b549888e3123494c4628c81a4a34b19743288a829c63069428c87770cb638c40ac931311d938c6540865d0cb60fac32e810724ea29f44fa83dd0c5a3df41228e3094f302c4239933a888304b41ad9346834b2a2422081a518e6125c53c807525e2070c0ec9407020e1dac3bb92972972302e1ad932102b603bca1e4441834a31cc32e86510a3a302c6398a79034a1ddc328865d14fe298c353851d26224aa4990865b07d6041c48c8a7d1502259496e83dd08ee1a4c8d2846914ae29f40588440a6230d6c605ca7d12ca11dc541ca5714fa2a04ac88a7294f3069463983bb2ac114c6a499544864b01d498841a5834a2a22191c1e703ca09820d2ca8514c60c8c6398a7f0cb6197432c81070eee0c941a694e525524c8452b891914fa0b645a085ef05d229e40d285a91506154c298846d26d5069653c86a715163a042b48713255a06949ca4325864a31cc53f8323020e302aa52c8cd0ded302e353865d14fa302c53986d508da2052a2ec1cf08f616e2605c9150cb6196448c85ef0cba1ddc096835b068e2d0434982e9294a16a420f8c0b22490c966398a7f0646197419294e714e60b5440bc6d510290c9653f94e70f16196c32e8659020e1dcc52b8915123229f42f782d5064a159c40a85b10da6223c540885b29924d7c5414325a9ce565c2b4959f071e5174740432398e629fc083832514c6196c32c87730eee0c8c1a694e526424aa48d08919136a2f5c2f794b123e2226c0b08a7886470c8c4da86a70f1653e496943238cb619643b98777025a0d6c1a392a905b226d4353878b020a4b4c4498919102e17bca588322864b298c3c586a729ce27d44da92d3064a53e6449955714e50c96353878b0cb2041c3b9810525a6224c48a8919102e233496e86f72962091c19254e786aa27d2639cc73150d35861318d6104d153662f085e70cc5302e6058a7ca99312e42d454b1871e0e4ca2e8a78a94b0ed47409102a8df0d1c1a28135044d5176174946ca757070c06e52e38ee61ddc17492e306954c9e350947ea33f1a94a3351758f064c9a639d3ab0a4e4eac291919f27562a243138a7f07b211fc8c2851d09262a0453e8c7307ba177c1f59174a757517429293ab14c5504e1158268a7571994a5994e7020e4c4433294b3150a2a24a2e93ab09061e341a6835b14e61b54a098a8b0b1e189c37c94c31192069ca91881b299229e2a09c6a50f1a504c46988970ada54fa9d5ca63150a26d40e6848315125504449878d233e075c33294b329ce041ca5293ab29ca51baa52c66529660d6c53986d5069a26d4542949f839a1e34aa08893119a46baa2ed45d0cca52cc1b094e7020e4c42a2eca8528ba298aa40c12f0a5151be4668a7328c31b548d7545d94fe2a243c686a709065184469945d1512504c8cf81d70cca52cca7381072755518644b85672a7d517653994e529b5504e33294b3069a0d6c37a86d514e54eae096934782b64d5c1355327839a1d82988d29704d54a3e0b08393251d4b8e0dd838ca553079c0f58344a38b18ec9dd51b3a5aa1bda3b0c3a10ae21a943b092fca35f189c37c519f8cca4aa2817c66129013dae2dc86fb11253c6e3c186a30de93a8623b933a9c570e844da4db18b76477a639c3d9232e46142dd91910866499c8bf4c4f8c4e0f6476a46fb919a1bec35093cc9817104c5414b45a52e099246ec91511b92d060f583d70d3a17ba48bc1930149244e6d88b1691bb24642f746fb8dae04943b9877710f6207437d47d388ee1d7e056933a8df7140c9c784a505b21a7a37bc6fb0ebe1bda278d4a5049e4f82083c4f103fe041a271d58f057a11ac512444795860af4513441786b608aa109d02f1e35041e10984e30fa613c433e8497020e197403a8af1082e2dbc2238b710bb2175446e86070d8209ac132852906b608acabe800f0032006c2639535014923760838af1082e2dbc2238b7109e219745a385d70baa1dcc3b587510c1223745a985830a32107c5b283eb16ba104c1ee8e2b233e10148b748dd8bae0f64353957505265362223c4f10cfa19742eb85d50c9a1a9446e860729de) (ReplayFast.packedGroup 6 0x24404b8099017e194428c8c3d07d6018ca2e8d9d1817302c5b74d9d83ca009c14684cb0cba199432882d7100a219434f92dd00561a1425b80df0d4236745adcac916ba2d1c0588b5a9b3b1e2c7b593cd27a6234c2578897286e16c42b689da8d3f252c6ce893e896f1dcc3bb85eb0d3e12dc015545d81ee4ca42f582f2a82704ac0a29000a71b2d4c5b88af1271a2752803c77d0ee61dec3b5900685931df43b9877b0ed60b2298ec639084548a65b695a316e948868ca91e107ee46b28d4c6271c9646968d483f92321408e59b8b4b13b251ac5ab500784d609941ad82c8a0031beca094fd18efa1dcc3bd876b0eee2f5c1ad92bf02b6198c2f4886a9ed72d8c4e8917515d9217e369885e9e471a4c94f4c3d8ee61dac7ee84f50ead217e1ee844910be216c43d888f187a537a6cec8fd22ea248a605cacd16c22d2c53c8b2496b72d1c99d8b20968b138c58c4b43958a2d0c9af8b5a951b1df43bd891780fe01f40e4475f81ee0dd417740ad80b60fba013c027015a5582271c6d307ba54c428243258c5a28ba15ec07f122d02b601394b3004e041c15e8071014e01b405681a50cba196424b948d2776138c81142bd815a009c0d2810724ea0eec28e82bd0bbe185c19245d385b64e3a056c0ad004e52ca205c0b708a24bc215ec1a5057a197c05b93bb25e2114422042bd8cc60fac31d8440815b009c0d29527020e49d4056419f8f1607347b540ad8cb619740d286510eee56240cf82bd07d602b4205931301ae55ec5018a2502b2050c53c83491439111e04481c8881719640d28325a776110215ec1a50cba067c0978519057a196432d865d034a111c0cf95890f1619441ec85670b62224c44788911096216c46094cb2b2e0c941ed95190816174cabc8a24864b069408387770a2a110419283d703d217ba2e9d32d081610241298a02864b06943b9876b0eee1454220869109720a14a3f8753075e164a15ec6590cb619740d294bd01ae4eec811419fab12067c15e8324815b28a415e8ac4804f009c0d280ad1e3d11066ce828f053a54a2056d1c5020e0694056864b2a6640cc14792971f3902b608381d700ea009c22085d3015a2b2a2e9c77d0ee61dec3b5929701ba099405a82c9a57e08aa056c02715e6041c03a81d705921104591865108d2124c5a480b1267602b45af42c980ea075c083844105910cce36a8332882b07347e8436d95e62dd48ba89d685930b2456682c9004e06943288acb15922acc55483510c96553a164c07503ae041c2208027034a0b045b6836d004e06941608b7516462dcc03a8af306a20b2405b92f108d21052164c027034a0b04579810716460b24056c0ad0ba50db60d282c1004e0db45b646fb8c3209a21b6c027034a0b045b98b230daa01d40838af306a20db405685d3016e14649788b5508d22052056c5190159174e03a86630c322d121b6c027034a0b045b98af306a21b543c58943128201d40838b5f059240bc05b86fb25e2224c5a2846904124fac9108a8c8593009c0d282c116be194453c8b48815b18ec2f3802716e606940838b550d921a9c8038293053a4a5c7914027834a1ddc01382c9187e14742e98bd706b6041c32c865b0eee04b41a38b4105b24aa40d2865d0ee61dac328836d123e25bc5608ac50bde11dc05686d307ba0ba4349844915522ae442f885d072221ec41794df24b206ac563836f0e262b3c2bf85a907661d521b6c777025a0d1c95481a5020e0db480045d38a3a197432885d312de2acc56087d31589174e32e8651057e261c4bf959313150b2601381d90eee01d424b940701ba148c0e18c0b004e041c24b80750cb6076406e80b504562d12013c1a5020e1ddc01391a5187e174c5eb835b06da0b244b7865d158211ec056878b0cb2196c083865111ba2b149f683dd29390db632c865b0eee4c845a082d9041219743be87730ef6194415f898711ea02c491482e912e626041c8826f05761ffc417925906da26340b085a912b1174e0d2931d05921e2c32e865112de2aa4559875f27da0d4436a85191126174c561531d834a0afc4c7897312fe1b541a8878b0cba261c3b9865108e629e44c5851913121a9cad688d30de9469608381d700ea11040838027234a4a5c0eb865b0efa1dcc3bd876b28ba4c7411580d1025607240c881930ead46960838659034a52c4716c65d268d009e32c865b034a041c3be877b0eee009c61f9469180638b499091a1025a400448f85ef252e09ac03982eb00fe01f40aa81c8a003196432d81a5020e0afc4ca88f512e617bc1cf86a50d260ba480083b5130209bc80a4e2d834a38b48d28aa906a22aca716c65d034a0afc4c78995130e25cc4bf839f06a238b2a34c35b069a0694a3491a58592469432e86510a321d7aa34c35b069a19740d282bf131e26544c3897312fe0e7c716c7730ca211cc53c959f2ae6262a3afc96f15822acc3af832588fa2b22013c107064a041c1ad81a50cb24eec32e87730ef638b40139347292651a40b5838d00ea075c0688b4526da4f0aa34c107252e51a2716c10706b6069403a86592776196c32e877d0ef60ed49a39493252e53045a2931d045604ac71681931eda53e6147829b29e70a7480954e795d229e4576475f8ebe2b128d2c96f159e2acc8d28ac2a9cb06340524bfb839a2feaa64c2f5069552e62f684c6a963))))) (q (q (q (ReplayFast.packedGroup 6 0x12e60ad826924560b22205c61708160faa20ac027033e05fc1b68099082a2bac57989bb1c3a189c1ec85750b76464220ac151004e067c0bf836d0a3a504c04881d70ed61df43b9877b082a06f497884930b764c74a6c9543097a006c03182f3257e096433185d70d921d44a478627097112f63b9809106da06f49788493263a1474a6c85bb2a860d343b58651200e079415582af28ba0e1c3ab8ad1097254dc3c486271ee6234c464887d10c6206c5a184e3271e0b6c59544b9a98e485491044158efa1dec16b81c886db504c04b809903ae1ddc29484b70a2a0db490b815a86db02640a8836d16da2d4c57889d5020a313a1b6c34d096e02641b68414896f185c20580ad1f0110563c58af315aa26ec3138cca86db504c3bb8515249e0f5c0a8834d0132075c3be877b06da007400d80b500c64bc40e4825909325554348902f098e1e6c29b8b23139215bc8d4436da826025c04881d7200e0b240f28bfb05af034470e417f8a46075c0bf846901ba02dc9a341ff8bae198a0bfc41503fe1464291819f004e024404b809904d6300c13481fd17fe05fc0eb877d0ef62dcc4a38b6f13b21e349068e1d0ade056c06880ff03920574475417f9806148c0eb876b0ee61ddc0bf812d23423f44175815b205e03fc27c875327b905fe28c826917fe082437d852303ae1dac3b98651282608ac0ad80b501fe485c27c84f725e21d4c24c844d0a8e0b5c0bf84b715ee2bcc578856d235105fe1b6817e882b07fc01382af04d50b5e16b84150d4a12e425bc35127a62c8220acb7113b6510c5b541ff83fe05141ad8523033e009c04c81d70ed61df43b98b450cbe02dca43840b25e2530425e8af5082a1a8427584f50eae151c4f44415804e1dcc3b5875315ea02645b9894716ee2dbc4ec84b7082a15b432383a124de0c7c7b344bd968a197c01380b725e2530420581ff06b60d3428c8523033e024404c87730d3e13ac27a85470ed61dcc3ab8651097a0b5c0bfc17f15e112f63b587730eae1a840138651097a1f1c132820909720db60bf89d507422dc20bfc78b1ed60db4369862723524dc4a61873702fe276a3e3c2ab254a4a7a25ec76b0ee61d5c328828b24720ac43e391a9253e3efc8a9873716e2276c25e8b628d3f2d1420581450efa075ca4381ff02a20d6c28c8523004e1dcc3b587530cbe0d3404880990ca21a7c25b82b104ca0a2c104837f02ee555457b8aed15aa2bbc3c19390896f02dc048809703ca07f412c902f00c6517425b4b458a46067c0eb849901ba0cce05a951283ff009c157838f028a05441ad834d0a32148c0cf80910132075c3be877b04ca401c1048bff003602d497881c9093211340ff83b706ea05dc19986a109722bd44f4cb7716de2da4a0089d889730b5c91486270dee234c4648897103612e47b59541039a4fac4e444b996ba4fac59043338666555457a433385ae48a4313948e85af2bc45779443137507fe3b983ad02f2160c2a384eb28fd067e16b826b03fe0eec33e82d7033e14a401380910cb20ccc158828b028a05441ad865b0cba02640eb877d0ef603440e482652afe0dfc0b781772afa131c2c986910eb2555457a8af115ee2bac351856d24410cce1dd838f028a05441ad834d004e0b5c0cf80910cba196c04c81d70efa1dec2948b4525e20724132957f041255f492784b90d8e555457a859b271a1e2caaa8af715aa26ec2b6833289730d6c9279007003609948fa81e702ba14a41c781510cba0eb40bc853709724b745ad8af520462e244f483d9259a302e0828ed296b751fc1ad834d16b62d4c5908af113aa2ccc2ba83d905b6433a5adc79b13922c6c44d8ad4968b1dac05a80d11f15067e0cf85231c59067e01382d70cfa1464291809903ae1df43bd80d104d60994803835b028a079c10491f5003607241a6865d0ca2302c5ad878b033e30f47b58d9d039a16e4449888f10f6207442d93eb1689067e3c5815d069a1974328838f033e3d048a883b71ed605dc6ce81cd2886487c5b551518d8251fa0cfc65d25ba067c1d693e885af0b5c33e4ad98da62b6288ed15d228210c48a848dd8862447216bc02703fa0abc0f286590cb6197404880970132075c3bb8469092e0b5c1ad812d23422374175815b0a524b7407f8c3d27bb252c49f88fd082a248a16bc49701a211a401381fd055e079432e865b012e02640eb877d0ef60b5c07f8151242e5284134957d187a47d49ee92dca723168c9c853dd8ca2302c5ad819f27a62b54a738aa8a7a70d4459384151391067e3288f6b1b3a067c25e8ad49b3b26e44e68a79139112f60cf9175164d0b5e0eb9413004e07f415782ab03ca024432e931d0cca026405f822d051a056c12c8d9d097a2bd45ab89d905ae0f6408288051d9a39c473f8ebb0fda233a5fdc77d0ef61ddc031851507ae4f7225ec4970a520d3423480990ee64f4c1c384bd16a62c8457889d516660f641c982db217512f624b80d108d20264a3486c70b361a7c5fd92dd0a0e12f40319328a8d31e2c32e87730ed619443bb8fdd0eae1a8436486910aa214542d883db1126223c466885b0dea1b54559932d16314f4e1a6924f276e3f742cd938d17f74f4c57589bb15ee2fec56a53d3a7a645d435289cf0ada47629e9cb59102e2c9a6cec1d702b60d343be877b01a2072424b8469004e0abc0f2865b0cba) (q (ReplayFast.packedGroup 6 0x103407d898b07b60efa0c5c17f05764f4c0ec88b3286a4aec3b993a50316216404f8a8d025a531c1a887ca90b3010c03990068f9705fc15d93d30a4605fc95d82bb27a650d4a6986a50f063d0428e93e9279a234c3e589d716aa15e4a86418b8f120b1ca0094d329c21a940e583a10af2535c4728741158e238c3e58859031610fc08284111a6e15f498d48b382fe26440bf92bb12e62654a3486510c8e1a9431386731166256446083a10af21d0291cc3191de148de69b8b54a42b2324a7b521395ee0d445934b318e222cc2858c1cf2acd2fee1ad865d0cb61df43bd8c4f04ca01bc0a095848de34e94803803b02a605043784b19959e2aa41ca8ab88ec32acc58c935f163d1bc6546809e8cc73aac85883071e990aee15d817f246d103e0fd946b0cc50aee909878b02fe009c3be877b23e65184601840f0576026c04981d12a4e4834242806500de00aca8f816726290aee2078485081e073ca3092130f1616bc01386510eee16e4378888f112a1ff43d994350ec20d444eb8acb298e02ac5eb80c50412019415d826b2a0209b415794d324722fec90a8571272a1c446048b668ec3103c013817f28c21bc40e792130f1616e444a87b3286a54ec3b094c72a02019406280ab159554063bb9321004e1dcc3b5826b055e07f4a9b87570fcb1a4c27a86c88de3103c0bf921328c250d40e7878b0b72224c42594e1180647cc32887770c4e1f94aa283510de2531c9ee91a1025a4c84aa7826b00ca00ec20683db077e055407d9500aa9f1ddc990802703fa009ca0095370a324edaaa2c5af2a53128c895440fa8c2300c0bf91f3242616bc0138777081e026c049920d2a4e01bc99f899d0b5e264425189732a8a189c8028eed219e0c4c7c655278136300c049920d0efa1deca93440f82fe16bc4ce817f132205fc909897312b22f9c3c585b9112621cc20789890d4e04142b5951387b2139a207c65102fe2f9c90987e50c4e1ddc01394610b5e25ccaa7900526422564a948c0323e61e2c20781fd205e1464a89440f97ce16e4449884b0b5e09ac032803b081e027c2518083086246daaa7c17f0b5e26740bf899102fe484ca3085af2a8b128c313912aa8c3484c0bf8027069a0d6ca309435298e54ee36a81cf0ed61e2c3b9953b090a16e444988cd1ee653dc37a86a10d4e189c5aa94d30b1e0ec43aa553b890a1b540e7878b0b72224c44a88cd0f663dcc37a86a10c4e1d84a9b8acb01560314032953a8ec3073c3b0546182fe54cc909817f004e55144c8835b12fe25cc1a6878b0ee6518446988c9112e206caa081a706620b6416d898102d60eac1c4546186b625fc1a69460aa8b484c0bf8be706b625fc1a6878b0b72264444988cd28c154ee9d29006aa6f1dcc3b582af0ea554d6135826300aa0b22a99c48313211d863c594e10ec2534aa93d527257a09a400d875aa8871ddc8d09321017a4bce8fa802a8cc71964a6087730ed60abc0fd81fd1fba1d5c04f92dd00fe198a909c17f2425313e3be877b189e4bcc11546638cc61a442a78592a42748dc95d5035a42616da378c48f058e073c3c587730ed61b4c2dc8893119a1bc435086a50d4e0c44a698ac3288640d43a84a838f162a0aa98c0bd23e954a60e682e91302120c2b783932671549e049933f2579548e07d84c6aa2b15fc3a85513932625bc4c3898f131602c442fc4730f16217aa80ca8d0055530ea618ad4a98f531c5915005a00a264aa73c0ad0a29538e0968c4e9d432c9c5678b4d1d422d8aa70c9d729bf0b1c4dc54d7858e500498c8ab8a9a72dd41638acea8030b1ca0054cb809e534aa63c2c71565529635394a4a93b073ca4e54c395522ba47508aeca963073c36a949d8f16122ca6154938f1611cca70546b804a027a750c0b11d4151a63c48990a8bb0f9c031543595e60b1c55454018c8e2b3a9f4d3dd13154f4e9e9898ea7bb2b141638b5ea7a74f4c5b652bb93264aec5b953d3858e2b229d5c0150046027a7c0c77705d60d1c7c092dca74b003ca1a5391a8ea0bd20bfc07502fd4dc605882baa68f0fdc72f53418f062dc2966c0fb077d49be3be877b0eee0d2c0e491f529c548a61c98b36a3eb1df43bd80f329ad317e3b9876b0b1a317a867c25f04b60d22811c34704ba0d2a807c08916b52e8e9a0840c973f2e7c5d14fd193aa2ccc1cd8b7097474e945d14b9fa74a2e7a7dfc6270f12403a7c5c6c90ea13e0601482f49b3b36742a74f6b8d260bca7a0cbfb15e53bbe05b84609dc72bcc59a839313ad38b63c58b6c9b3b153425a859a999702d40314c4f80ba0b224f2c56f0aaa2792594c6d30daa2ca261ec3a116ed2fee5ba83a113ad2d6e31d828a968b07342b793369687185c1f549e9816a04d403141ff8baa07fa3e3c30321711e6e5ba89d707362cd237dd1031d560c2c858469f9dc63bbc2188ece8cc71dcc3b586b90ea50bae8d082ea897b11ac49744b99246251c352894a896f06d49d5441583fa1822205c78d152d0cce23f9514833f1a8c8ca417f8eee075c013809902fe102c0cf846901ba02dc199440b86b604b4990815b06db03bc8f3419f804e05fc0cf809903ae504c25c815106da2bd4205851d096e54ea205c02703ae02640bf941309722bd40a8852908162d5c4ec8e1d07b204142ba85bb1da50db601381d7013205fca0984b9033e0db420a851d0815) (ReplayFast.packedGroup 6 0x54045165315a41a51f2889d113262a44341fa9116aa6f08dc1288fdaa8cb180ca3252338bf648ca9b6c0f326d94dd61639374a8d31814a9b54158f2651a29a0c78b268138b63c48e2ca65b195c99646e18dc2505293cc03124f154be38d9570aa331ba4a9754c18c3e54629a2c639298104ce0999344a7730ebc9dc504da0ae412c1fb904cab273ecc1188f34a91b1144a464fa9846a3ea2ac7d12b1f8a08d47a95589885a441aac1c1db0b8d55fe7ed82311f1955f606b867c885710d42159070aaf7015ca46557996a6273c2ac8b50aaef0f645aa557588fe2922ab9c3f508024532a8fc61708ae52f2967c0552a614776045854102f13e568ee84d51e01398e7318f951cd5398e26984df1cc5403ea8f900f259d55beab78e9909b23a22ab7c4dd09b641f233ac78d0cea54faa8bc61904493efe3c68fbe9b6b545c6da4f098f1a3c242db55699bb6415c1208fa8a11b10c48464f379bda093479b556796de0d4c5905565839a2692aafd057209610146ed51b1880a0fe48d84b8d8c5a18ac5c6555783d20794158554fa41a4b82a8bd5792b06545aaa2c6011f3d55061a98a729b47180c8574d9b9e1e36dc6d68d9b047e368a6dbcdb7049608c46e14db79b6e3822787d54104aa08f41248f0eaa8354ec78382411ea954ee12682331f8d38f671b8429086e38f2a9bc5fd0bee3e72a9ac5f90bfe18148cb55318c32089a7c1cf8f08623e0a6dbc2351b6d3e5626a8f94a4c30a5c46a4db5a4c237ac6da8d9ea4c354c49308f04aa6309341198fb2aa4f37ac1258d9eaa3f547c96755239d1a3a4c2178e88aa3f135c26f9074841b004c1064db5849a08d46da54018d0e1ac27b8cf711cba135c7bc506f9bda367c14b8dc887fb41bc83983fd1bbd41be83783fd07ea3782837d4011bc90ff61fe840320dd544684c82971fdd4cde0e69336aa032db41628ac8922324444a182c5123d535ea6b94e19bca425c2029072a9af535c20084071bbd535e6f5840320f1531e25b937f01ba521c05653e7a7ce37ac6f083f71bbd4f9e9f383ff080a41baa61d3730a51520632f925f1ddd51ae8848e05080a44aaa34c5890b8d519e76a84031b295186a308e139c2e38342008e12a8c351842038405228151868a2840322b5080e22b8202a5e707ac97954438d3a548aa09c0351b1d50061fc907ea7bb412c82683f91bb5479683d908507f237b27f4d1e51fd14e7e79a8ff5052e42aa99dc42d086e41c2841cfeb052e3caa7f6cf2d052e3fb2803d339200e41e41fa9082a67341cc83f83f7212d47968f28ff7052a3cda7f4cfe920d60a5c794533588fe3e0298dd48102b54c56889840107f64412936c77d0ef648ee07a84c2a3eb005401180a4a1f355043138c5aa17b189c33b4ef39de6134c769432f8daa0cba13cc0e504f1403e91d8e90a00f0fec200906e9fcb073499a4fbf8cea16ca7c0c47d16d9140636985009d43176417a4d9d8ee605bc8fa838c9a6f54dc1354cb582e236725fdc97d12ee1a8c2984b8f83f601cc1354b1f839e4ce24ccc1cf266d23961d8926291431b541a8878b2a2121663c58fe528cd206617985eb2419204ea6983a129c11bc624286f086df1df43bd863b0516403c04281c883570cc40d5836e8ec3160c3a846f1839e49b2236d35f273e11b2339c995074225ca207d235077d0c86027821a8577191ca07418ba98e25fa0bfc17f004e1dec3bb818b0cba0aec04d809303a20c841ad812d18064684a2180bd0bb64f0c7c043218576009c0c5817f06420abc20795348643062c33e84690cba0aec0e889990a3a2d0c3b98659004e499c5c28c5f012605fc328867303da0aac9df86f1171e204ca618ea10ec20d4419047618f061d8458a8b1f163a21841e087130b421b4c3b243218d4a1e0c1e186d510320b6c38983950641206669b8b2e902725fc4ca898d12e622844c046f185de006ca984321996a2064190467383a254d41588bfb02d62d6a207c1d101260abc0c88bfa857705fc15d812d1332076447242bb82fe009c378802702fe21640ec818b057624f45b786590cba19445908af10daa0d44207934113aa2d1c5b885a507421a94339945b16660ac416d941703da204a339c17f10b206cc3b9838b010219ca207c40f0cf921660bf88589a6f2ae40558d369e830e4c1ca89da9a6f4cec5954b8f95ea2ddc5928b6116962cdc54683dd05b642f2378c2af0de1103e20786f18de254d2450c6d5072a1e0c4504b858b024c32563d0f5220210c487c4a8d872a2cda4ccc17f2ad6062a459c03b013d1f2e2bc8b7088bb15e42b1857517090cee135833b04c9062e15d817f0efa1dec3b5818b08d24aec9e981d90b8e147429187cb11664c3c0c99293039211744cc8487286a2e3c2984999932a25cc352853088bb185c22e83ea91cb2a34339418b857605fc01393d30316317c459c17f05764f4c0ec88598ce62a343e5c12d0286504a339d3a510b2027a0c5c17f05764f4c95d818b0ce64aeca1a94d30d4a148c36387cb16a919cea1a940129a61a943c486510c4e19cc45a88cd280a14749ee418b82fe0aec9e992bb132a25cc352818b0a461b1c4cc87cb8ae60f648c485bb2329062e0bf89950316191c95d89730d4a05fc95d9469004e024c04d91f30ca21ddc3138fbf0ce60d3480288b51806549c99091a110962334032802b280a))) (q (ReplayFast.packedGroup 6 0x78c5c982ab184a08bc1078ce70f9e32dc180828d1a3617fc0f987dd0f5a04440208081078e509467f8433085a343c682819d2536027c5e480bf00922e56018806a9727306468d8c9718ea2e041498a569703078c1598c7496ff195cac84b798906579a441c0e709ae12be34384ae90f3517c0fa41ab86a20b6c36a8713242a206c41681aa8d6f1464363466982da07542c081a28b7f220c43c453f8d7e1adc2f74511839a4c0a1f9c5a30b4216941f985110a7e14745bc453f974e14441f985bf0a362e54609853e8b7f14442bf857d2c2d05d60ba96108b3b00ecafc45118b3e16941f98b4688af1e543c886c287e70fcc22b84f5174d115e1f984570e062dfc334859d08d22e9c3a487bb2c2614cc294876b0ed214442df4b7f88ae16f45d34669ac2a115c2d085a30f2e14745c945118e921dbc2de85110b3516feb0284648a2307445bf44578b3e144422b83f3174e13d423492230cd114461f9851109ea147422b85a3170211a4911451188d24caa22bc4690b7e4cac28885bf08ae16842d184690afe488c5c9c47f1725144628886ed2c31290e2cd93fe86db0db4975499b82ee1c9c1c445118a2216fe22b85a30b3e2d72288c4570b4611a4293847f24462e6a22bc51108ae14742d0859f133514fe2df8a431a2d14465d484570a7e2e543b885112c1914fe0e381c30b3a11a43bf853f08b2584a29fc5150a7e117a5d4c45708b6584a2dfc4010b7d2e9eb018ba888af584c22b960f2c2611a4232850d2c06586c5d384371755580e21a9602ac3716743bf85391751586626596178d8e0fcab07c51d2c29115e22b8b95ac1e2e52b0ac5a10b3e2d92b09d6131a9a10a468e5613885a10dc680561182e200aab06c1bd08b2153a4cdc0b71335581e22f84610eee58160e18514abfb075ca6355ed8e36153a982c17726091c8e38f87230bdd4ad632e87e897534ad46884b97816e11925c0c47f17012e5669a83f51a2d2e1e045842496ff143c22c81c89487100c5f0466988fe2e1a1f9c3f31aea0fcc21b8d1687e757b42d0859d0b3e11a4b068669086e583cb028ba7085a34040418b891a1a290c1f9850d16fe18f431c877f0b7a265c20d899b8902266a5bfc50f174e1674933925f08b214ec0e481992bfa16fe2038bca87e734040418b891a1a168c2cf83f324ce497c22b85bf0afa19f45ca45bf8b46167c2df8b7f172a2e5c33c86a30f222e622dfc5a30b7e16f42c08ba90cf22ff426b8b8087e716942d1859f0bbe18e4b03841b07e62dec2c093a4ac0f16842d1859f1722581c5c94b898a0e13a429994a30bce1302521c4370cd2101c5e5957d1932168c0ac80751712334c1288a42ac0b583421b9604ac1f583421b83fb19f918de2d285a100f618dc20c560d88023472b05c31719052e5e2d285a30b3e2dec5cb865d0225582622c80ac994b092c65256078b7a19e2b02c4391a21580e21c8d1ca56b10dc6b74ba98082167404f808300fa01fc5d492b4ac03053c60855ff8b42168c34384a89713167c0a781590a3e146428e8bfd19a6135c3778b88abfb00ec92f8459010614ec0e480d5013d57ee0a78bfcabf3020c01555f7810200aaafac14f180157b6af68d22abe7092c9e055f18b42168c07384aaabdf03c401555ed886e35faaf5c68b05c557a600d821d05dd077e30281deabcf1e342db54f58e6617ec3275431a60e175498951eb807e0154a1850278d6a1aec817480d811a203279fc0611e7d0b7600982dc802b005401180a0a02f47ac1154e5d9cba0c7c1848e9e9b9f405c80e83ff1b9d369e6d3902729e94eb60ac81512aa93cfe30f83ee9b4f36b46d283f71b4d0dee1bd93ac9cbb39741858f3e9df74d6c1784ee99df63b5c2178ee8ab1b1a8cac655e5855a028a34ac6990d2a1dfa903d20725591a3e347868d0efd578e36285210d9557860e583a3030d577e30386caabbb1c741c65393a4be1c94320838a8db71e1c2b486a90e264e4c2d842b98cae082c15c46d98db61b642f755db86be23b2aecc36104c5575e248865d0f2e1a02ae5c78d2b95107620e8466abab1e3c3a855cb839e123c2dc467f8f2219faac9c1ef054d330e25f854e911b18044468689198548deae58a2e9f5348dc4c44f059f52564c125823f1e09574e1f58b432ba3186c3bf4f8b8bae179c7c54a3dab4a28f2ae7c351031557361fc907ca86b50d44b955cb94060b1c4ae4f8b8e323e2a527cf9525ce542a51ecaf5147a1aa452755c98c4e2862ae0c22f04863f1a85ec015003a01da45ac395165919de3c490bc8ca7194c3c486270cee22d445d887b2b81571e096815a9db73b6c77655c5806a2fac0fb55c3a32213448c655c190c6138aadfd073212a136c74751ff94fe47fc57542cd94fe0b345aa4f959f2a46626e5ca891b962dcaab7d56f20ee42a426f8e92ab7b136c83a55bb80ee014402b84649f53415c7d48f268fa7194c3e9481983d604a40968818ab73015c03b55b7a0ee56d62028de8947728f43138a3aab6741dc84e84d51d2556c631e841eab5f163c3ac55ad8ee61d9c33d50f98f12122487c55aba8b60ac2ad4c12d0695569e65f935d10c6200a089c7950d01043630284d501ce4bd2002c113000a0432866c0e701ca433276dcecf07ee3b6a595c9cd16560e6c5a655a3934a28cc1cd8a22ab371e343c38b74ab2f15ac2a989d2aae3) (q (ReplayFast.packedGroup 6 0x23661e983d50cba124422f42bb923e0f4c1ea937511ea0aec497883b89263bba15dc91f0caa1e142bc83d507ae1694058883b12764c1449582bb11c6236443194172316251c965851b126d468e29284b8a33b0f5425e91a2a2fb0f4c1ea958322fa467406b83f91c71503e2bf928ca80f24cc9478922a6c318a457a5303a6c24c0a9a5c33d04514cb63c585b0a64747348c191b5886246d2946c3d507ae2a92910d32311712536291894ca3af009400b817b013d46b62918932a34f0f4c1ea90311276104c2b0917d233a0f641ee89330a2e24da8d1c3d90b7645ea8c5c3d307ae1b543698927077e24da8bbc3d323560fe48c951739aae24ea8b7d1a3230e0fdc8e850318b02355a76ec8bb1c931ed40634d0b8736503a481c92b0e224c1449d48ff929a24cc47f85db920625441e983d70bb63b7472489531a16134c1fc91a692a70f4c4a94edd87a648840a783d71dba462c26b8ed28bb717ac2ed86ca9dbb0f4c1eb8f9907ee469c26a8edc9f33475c26a8ef89e3b44c42028e0694a70f4c1ea865d08cd254e8d683f9232925463c8894f8eae1dcc33d4905920a3c747cc4905852a0a8481849039aae159c2ad89529203197422f48ff929a24cc4a7890507a60f541eb920b11fe159c1ec917322fa0f7420989011206147c2a3877129852536499894d280e253e0128017013d25366ab8a5307a60f541ec894d129e4a3428e895107ba45bc2199176a51b0f4c8b983dd0a3a25424a6c3d907aa0f5c2ad918b22fa129c209851d1299355e0b6928c9a170f4c8c88e2319b70ffc8b9482d8baa178455b418582c207343c594371126223c44888cd105a49ac92c818505fa0c2c9e64c7f8d3213025d1c1d127852e065c0831b26052e065c08e6b060a395a5c0c303063a3d2a502d4dd08191a0634a84c68047015c011803b00ed118e28c859a864b125433e41a98c361ba46304023a98255f499680230d0206a4231832515962b24249847f2c35118ea608463140a008a231c6810b5e06a4abe806507b62b2c99a8ba3013226e20d4c68100464cb4abe806507b60b14a5981a92a0238b499a95c1039a02644eb41a9928202dc02b83d3092606a4231851d0a46547cabb8b8103e631fa502d24914091a06011957d0d0257ba011c0d700452e8e0e6878d0c4e2e8a011d32d016e55f4340805707a6342c1f886170fd2008c2f285df016e109463f81e319b6280c51883250566321a685d32d016e55f434094c100ae0f4c93b8d0b0bae17740eb94b3140628c49948325295e355ca2d816f203149de23f8a2ea4b70c4c0864d0b83ae4cb405b957d0d025304685805707a652cc5178a0314620c94a578d57230a49dc15695f724b6541ca9a8f8d22b60c64086532daafa1a04a60805700ca0f6c1f785d526964cb2b0dcfdb046e056489555ef96e60b14566534ba60e2812996ca2f140628c4512832508ea4d2c99655c18c5a2e8a98ac5550ade159c4ee4e5d8ae60f648c14c7f80e24c52340c0d70d0128160ac8649ab821924af74681940a1e5472e8680940b586c05b805707a652cc28f81d70a4e14940a183f12ae2177c2f2861700464ca43f4842508fa4e2c0f181f31aae336c63f83d904762812b0dc51f18255866501932d1449397632e957a975339745d455f999ca0d2aac3c0b10cae561a011c03b0042008cafc5585922e561263cc5d718f157e602b83d300561674afc5535a3b610dc8e354698d22131a7bbd53528d23ddc2f98f74aa131ad435d85ee8ce32c3c242897a8cdf19bc33895088cdf46143379196ac2f0b3c513561587422ce2afbc0f52bed584e3a795dea9230a4ca4855f783d2015c1e9803b2bed524615986352922001c13d561184be5082b07c4372c1d12be29584aeac1f10b48bf560595860b145aa560395860b0c4c44f479cce0c0c7a34f0bac063c2c11d8f74ac07091c1178fd491af235c56582c3132157e603e87e8abdf5704783823b1ea9570612395c09f8b08ec7e255eb81020ac255ac7691569308e1b38c2304f9579e05b865d092a1fa2aedc35315a94e9e24393a6864b189c1925591834a19eaaaec6e92ab93de682383071d312ea65d48f78aa8b14cca2147258e4a0e32418c39505b64e6c418938e814f181c0534a5994b2109229cc63d0a721092a6ac44b1e7d52e6043844f084128161598a04a8bf14cc263536186120c6c18f8e9ca6074c0c1838319218d4c0e76483011d51486e36f95daa35f1b4c8d752158a4a1b2a0c3c1610736061a207c40f246135e62eb85e70d95118e0ed80b708c63bbc06e86610a3a31824e5c9bb1e82272a68dc39b15c134561598d789a1f35cc0884d05855e4c022d5c5ab26c1063e90e8121027e063a0d4c1db0106118c3be866129a903360e981a2807b00f4af740c7818e06a40664cff8862486a0f7c1ef1b3d339e1858f3885771e1415d4cb78baa178436541ab872a06aa223c283010a111a62dc2c70caa1e34ae5848f18b5325e29a84c098eb510c1df42578c52095a612c0e92bd52f268a2914107f644f25d5c0f929724dba5d4c1ed1cba43541838ed8974f18142fc910c973717f42fb860123c52e4e2fb954497030fb41f884630bbe109255bd2dd0cf5294e248934294a30f2452882db14a507ce3e78cb7192e07cc5c08d1b078e1df43b783c91a2a19ec3358abd156e0b6c55741f3992e) (ReplayFast.packedGroup 6 0x199422184a086431e1c90f42c1a50e07d215dc615064100a638580258ee21d4a00fc6491e09005e160893f004a23f40e6801f08d2247c01480170ade16cc447885b057624ec9af892f12460cac29289330b2604841ec8c0a86570f4c21f80b707aa119c328920b12860b0449f802511fa07344a390f902fe244215dc2c1127e009447e81cd003e11a42b785b3112249ac15d894b07aa0f5c982928d0b06501c4954025803e11a4160893f087e0aec4a5891f07a60f54a97893b065624bc90589430caa155401289190c9619d2012c91f078a0f4c21f832b125e482c4a18655058224fc3c683d50576252ca97893b003e155423485b1111e167c2d680b708ce00944958715113a462c4a387730762221c15d894b087e0cac49785ad016e0f4c1ea8467004a24aca97893b058224fc00f855508d2482c4a1878d0b62223c440877707ae24cc2979373126d00960e98025002e4ee440c93c286570aec4a5843f087a0cac495443d923e0f5415d894b2a5e24ec00f8469058224fc2aa9594865700942f4936901320a1a00fc2c1127e10fc15d894b07a60f54777892f08e6007c47e952f1276104c9f8917b0b1e0f64499401f858224fc1e9843f07aa3bbc4978473123e02c432b859f0576252c1e285eb0052007c2f183d7039a15bc2d9888f10b611249af83dd127624dc982928d0b0611141df82f712660574115892707b21e947e7832b21950b0615d894b087e247c1e9843d261e4bfc04c80d712862464160864b23c910f615d894b281e24ec47e85630576252ca07893b087e076c3c983d307aa10f4ac18eef282a24bc41d8932887b0aec4a5940f127610fc3c9891f08d2124c497935f0826217442b843d07b245f42c48932887f11bc499847908da10fc8f983d920ed11be2378523127d11e615d894b08de24fc236928d1276156c8d6446f8576252c236928d127610fc4a1891f11de23d2236c43f128623d448f855108da480c49f446d8576252ca07893b087e47cc4a1891f11ea02ac2a8858d0b1223f449984870396058c06487b124d6060c0828922888b0f541eb95ec887f0aec4a5879111ea009400b809f01420ec421f89330b1e1d5c38e892b129a24fc23c82bb1296163c1ea952f1276247c2aa9595125e294c0de81b7276110fe15d894b076205ec21f819d1246247c05583d50576252ca97893b02f60ec421f858d127e073c23c8445125e294c0e1865d0ab616cc44a87b3018a0194a0892bd128e0d348c58814888b156c236443f899623fa15dc2bb11fa11ec25e843f08de11142c289330d52248a222c46f08f612f421f84450e56468c2c8446f88f612f421f8445127e1e1c15d88fd0e56247c6ab893b08de23d40e792030b6e250c447885b26be24bc32e9411097112f6222893f057623f42a8855722e511ee222932688f311a4247847b12862364497443f888a24fc3c382bb11fa12f448f843f126611e423788f5039e480c2db89431122230439d838f0bb511e621f8445127e1e1c25e872b07aa0f5c23788f5039e16dc44888c10e7611e42c8443f887e0aec47e891f07aa1ce42c2893b0c8e250c39e88f52bce24bcacc88848e7b111449f82bb11fa1ce42c2893b123e1e1c0e785b7111e216c9af892f087e191c4a1865d14a6070c44988cd0156067481a806528224af44a3834d23161bd239cc445127e1e1c15d88fd097a247c6ab893b08de23d405581cf240640d42db8943111e224442d88c10e760e3c9af892f14a606f40db895309f2068a237c43f057623f404c864d123110fe2229327088a24fc2b6846f12861e1c15d88fd097a247c21f8d5712762214447889110b623049af873d125e0e3c52981bd036e4ec447f443f888a24fc2b6846f1286247c430873911b224bc9af841310ba215c21f48d987a60f544804885888a0e5c49f47398e561114430852b0b2211bc4a182bb11fa00942f483d307aa068439c88f52bce026406b892f050e246420991e520560a448ab4739888a24fc2b68787097a1cac0e785b7112223048d1873890c324ec222893f0ada1e1c25e85b11122230439e83d707aa11e6982892b072a248a237c445127e21842a8846f08f2247c32a82bb11fa026448c8675858219d2430c445127e0aec47e891f1aae24ec2ab846f0132246416090a688f30f4c1ea846908f23bbc497446f923e195433288f523e6073c2478fbe888b0aec47e9031127611142c5893308de2364497883b88264672237c2bb11fa11142c58933206224ec1e983d507ae250c32385bb08de24bcb038eef126e23d425384872391111615d88fd088a21844a18647107521868d388d9125d20ee23482bb11fa40c449d8561123e0f548df8413125e2364249894311ea47cc3c293a722ee3b72222c2bb11fa40c449d856103aa0f4c1ea85c726861dac4a1845f0c8e46ac49791cd088a46fa25ec3d507ae1c4c48142bb87a60aec8eb883b097a482c4a1483b927e07343c38579123e0f541eb892f264e16dc447889110b649ac9af893b260a061c49544bd857624fc0e687870af205ec395891f07a60f541eb86550c8e120c5bc8f0911222304685892b260a165c8d583f723250aee48f83d307aa0f5c15d839b12564c1425e892f11b2250c9ba883b11e912f649d8579123e110c20988c7110a218425e935e85770aec4a1867d02f6009400b8497013d)))) (q (q (ReplayFast.packedGroup 6 0x7940f38264857f355c9d54113839e032200ec4690bda17740899331003a179428d83f1200d044e234801502260afc47d848512a90afe243848311f1044e32e81130bda177433f86c4802b005424082be865b072c2bc8186857f23dc2358014857315bc901426f9d323a0c1848e54819749acaf04015a7560afc00a88f301960dc41c7891d125a25241d783b11252245413795a7197e10443ff952f105e4c5c49c40cb923a07ac0f380cb127a073c3c3892d124a557416a8934819724f40e7892d019624a43ae89390c964fca065c91d0cae3b743c381cf0b3e02ac1e281eb03ce07a4065890f04160ae47d18fa706d60cb2065c787039e1cac0658f1b0b6d032e0f281e7112a1ecca9e80ca857f00541b8891d03ca079c15f88f324d224b448a893d0b4a195c1d583b11252252449087130f0e38bc49281ab2bb22512717c91d078a07ac0f3955d1c5e24d44a286d324aa42c200ac015275549a648e82c3121d49360f281e72bb242f272fd36b0825005600a8371076229e4490892d06e207ac00e81e50bca066c1f78ba91cbe0f641ee89310a2e24d225fc71f097e526202fc05f27c52de62b68b78811b02343208286925f05ac4975243884a18f43ab52379ed20c2c79e521f817600aa908c08f012a40d2700c5851c013e4e3a7869128f63e4a000c0010012043a907c65726e148365548ae915aa2dfc5764b47968e2b245908b7f16b927364dc89c9139a2dfc4e8520b80fe5392422c40f1e7e546230ac7770ed61c2a297c6172ba1013e30a804f05660f8c4228ba4894f14bc25351f5873e4ab200bc0172a1120b600b882c9757005c5d5403d802e00f229fc0170a7d167600b859c8e47005c3914ab7802e2ada0bac01702e947ce00b9270a3af005c9b746d9802e1b628e4c017265d409e00b9026a37f005caa751af802e4bca8d6c01726f540be00b902ea357005ca3e51a7802e51e28d1c017292d467600b93f8a327005c9fd518b802e4ff28bec017267d21ae00b886aa2ef005c9c05173802e4ca28b2c01725b91d6e00b875aa22f005c94250c3802e4932845c01724d1422600b920ea06b005c9065031802e4842015c017005517be00b85eea04b189ca024ce799ce3c927f7c159003d07060df81c08643073419044138ac2104a21ec03b087917a636a85e89007200c4874b81871e2e026dbc789235d1d8638d8760994b17e465241df8072077a15cc2c30571313e6278db685d717b41754c978d32325a5c9c60517253f9e2fc95f29f7f096ca184cc382e2330a603d4ab12390dee040837a87e70fcc6034ca387e6328a683c3f31a0d2f4e1f98bd29ab30fcc6ac4d5587e6355262ec3f318b933061f98cc099b30fcc66c4c8187e63202618c3f31861356e1f98d5a9a7f0fcc69f4d5387e6354a6aec3f31ab934a61f98d289ef7073c81a4f73a9022e5a175c6e305d53d26a568f7a97731a445dc4273852a09ca627c2492a75186630c8c4e9e3715b44a44eefaa223cba6abc371076200521b8c3711aad294e8a9906a86e33bbc529416582ca0dc24a0c91d11e60b1c4a04f0d816e1fa2777ceef2aae24541c889209e13124498747b78f1a1eda782c1e503ce007c0ac8db49007247416289408ecb1e4c9a6432d900620040d8832d0ec90afe48e82bf11e53bbe49481eb03d20e140b58d57051a47d276ec70d0e221c4c9884e2f83d6079c1ae846e99df0fcc6774e0182da07449d84d57aaae2452622c68b188a09d2685c7870b71242e96d890a99ff39a417e8f4898e740f41b38fee988757741d94c2f82c21bc2605cc0b03ca079cac781e503ce55fa605c1e503ce563c11f824b1e192fb67a18f5305fa398253cc5ed0bba578a2dfc34b06c514be2df852e94a707940f48fe914a60a3ca794a5383ca07a46398f6692a710ec70f494da2ce3d8c18490c291ff14341f8475d82ee23fa3a0c0170e8201b49944741802e4bc405a93288e7f1d043ae873e92971e2c7b947a1802e11ec094812b2651040e00b80752a9d040608081030f41251e2838bfe8c0300dc3008bec928702dc621493f8dfa1c0c3bf493b833a24de041931e84e30a4c138493397fe06a4476492f875e068a495c6050bee3cd2493cb01091e25da491c31f03ba00d45f5491f8a4a1642215c91f0856422c2149076923f422484a842f20e5246632e94108aef157c2bb856b173924461cd8af6920707340e5898e91ff07ac0f48727071923f60e6856f090a40d247ac8d7246d23be2a785490e36166a46ccb552c2e2622463c8c71c1a0ffc8a248c787f20fdc70b47b7839e123c3db488787fe4412442cba9268e523a430c65714f10dee156837a90bb38041fb8e0890af0fe42029116894f1b5c253483b8a4e128a412c2ab04d520663ca870a8fe320943eb473d880a409239dc6df06911ce636a83511e351c5638e83ad1fb919d68538cff211519468a99157228e10bc8b244a7894e554a325c8950f664fba2f5ce231c5e0fdc72545e98c5a0d4ca4e45e382fe19ea2edc58f09f906161c98559030916b61fb8e88897b3f9c793829720b112e632a90f888f701d497042d58cae0b52236c68b08d9104e20988c6838307043bf44798c0a54aa237c6df068911b6074844986ce0b943f892a2888b05ac1c2443f81ce571221ec1a124850f5e2d185a109610f563768c2e87a712140e793488657) (q (ReplayFast.packedGroup 6 0x72285bc723202b05d42a64ffd8c7a1dfa7a8c307216d0a766d3829d1c65353e2f386ea87c3005c1f047058dfe1c143bf4d2d9e9e3d541fb8f50962f2ea458b8405291d334676e80fc987f120c4bc429f81ea13f214dc37907650a4638087090efd0a3e147828d25320a3c14692971a66175c08393bb1ffa34b414d8d4f05224cec61f86ef22da0a4c80a429185220a7c66890329a9f5044a8e429b851a0a3c94b85d727764d2499d93330536100406b8d4ea6930a4414f9033203e10042028d4f01ae375a7fec28d051e4a5c2eb93bb04be0a6c148829f1ff94d1e6fe90f507f243da0dcc1b9038e03728a5c0dd038e531a89ec0850179404620090f49ba31dbc6e6c77d0cf50a6e6e69333053610148084bc7978e07ca5e4cbc92ae6456c1fb914a9b9f40c4a4a473d9b9e44f439e8dd0a27b0fdc1fc8dd485370a6c8b446d98db21c2a7afc13f02960722463c8c71ebe44f299fc7e91e7e3872808c29320214cee808829322d1373670c82931b994cce8058293228d4cc630a9410a65f175411453298c3a4d2a98bc7910cf6041c01391650d6a185297fc8ef0b254bce3c78752a4a705bc0e45237a98a09928a7c1bd036e068a8a6c7710ece1c2a6d4cda9229a36942038f74a29b10042018daca20706640c981c89f3b2f7c9298590924f249c5814f8fa49a39827bfc51917fd3d9e18992f49ebf45342028e0e9ebb074480c4f21a2060c7c7554f17a46e457a1fdc68f0bdd0a3e14783fb1e2e0a7ca774f17851e0a347b382931e2e023497f8f5e87f70a3c7ae8291053e3c8414693bb0bbe47140468f9d229e035c7868f8f297a0fec7bf514f851a4bca7aec28f051a3d9c1498f172776177c8e2808d1eca453c06b8f0d1ec252f41fd8f5ca29f0a3c1468f6705264bcc78b5013845635240b593c484bb0974989450f8a1e0fb20a9c1530282245a14dc405228d0a3e8a7829d051e0a6c80991690102451c1468405298a38628a7c29d05360a3498b94f9011a47149dd915d22d23c342ef840707f63864a5e914ea64f0d6ca205317851a4c4633e951ca6070cd4a2052ff88623d6a979c03b21b94bbe2458af09ed30c5c7b452dd988a08aa965c143257f245c05052ad82aa050c0e452ab99da0292946c7910cf54a1e8eb81c8a50b03bc0154f798e621cdc8364ce79ef2339a938c313062e3ce2934c3131e5d49961a88b20a4af540c53141f1a5de07c292ac7230a8d49460c08737138d493618983171f21475639b873523a942161618aa89ef30c7c7bc4fed9fda421291dcf331fe60a5c8534c1b8c0600d460d4eef93fa27cc4fb89fb10c227ba109c2131ddd48de18f8ec0a45f340c17945438a86070290ec7230a990e0e1c1828a958b0b0c5624c1fa46a4c2460f520386320c6c74c51e98efe1d441e383b6a2ef2f7c1de5171a2e20c4c17d8ea2a2e33ac418390b29f930c3417d9038828f05cc0b7802a8277010409d8147122e3f2404f818d19152eae0b68baaa22f401cabd94d6a17b499499d908f085241ea80bc495244519de32a82c70ced40260db93329ff70f2409681c8972f529c1c34a4983a633b251cd303246e396a4b0cb972b7511ce239848908ea257c5cb8a3688e729244b08473172e28e27e4c015122e01048be809e9f6f017402c81c89f470aac69944ad8d0e12b2053c03f014d3c6e18594569def34640c681c89de713eca1e4ed19de63c5477b84d91da13c5626684cf1db13bce7798efc9e0f02240e44efb8846108431e854a8edb4804506405f8eda017a297c76d0a5d24fe3b6893e9dbb1db477d4e778eda5612340c76d0d012e8e3b68ba2831f1db40c747d18eda1f42223c76d088d38be3b6923a9aaf1db4a4449178eda245a34ac76d0d291a3e3b6868e9a971db4ae94d498eda405a68fc76d255534663b694a09a131db49174bdf8eda2f7a681c76d26b533b63b693c281eb1db407a4cbf8eda45da645c76d24a1236e3b688da988b1db495f475b8eda1d6a611c76d222d2f563b6925694f31db490e477f8eda1dfa0e4c76d039127061a6917109e2549a4d7c2c3131525563b686951ced25263b6805f07dd1db63b68c8b1a06347c6a5842d1a111dee344832928ae47a4b05476d9a321dec3b68d4917a92516155929892831a1c6d0493d8bc21b2249cc4f50d9524d600782268c97192c2b88557138124b61b38c44884f33b4213488d86162232494c6270c5626ba492c52506c5248644a87b30225245616c92ea921700ec05088fb803201da47cc00f28ed23de3bb94108b4f0f1c2d387930e3a14ba479c159209920be34485fb0e6618d435888bf0fda202461147ff817202ec43544ad81ce1354256475d8ada1584585464b9386159458540159242005485e801503ca079c15fcdb5121d005600a864b0eba007648e81eb03ca079c00e82bf05663c1c7e483091f6d1d7600a81eb03ca1d740a88159162d1d760f281e72a7919fe0f581e706b64b6a325c34d180516de18f8e9a8a371e1432393a686d707ac0f3890a857f07ac0f281e91ff63c541849008803b07ac0f2905b1e4e0c2481b4015803a2504479801d002a0dac9344015802a19741b885ed0a35007600a801d0cba0dc42f682bf06d6146e2ee86c50e9619ea1b5d24d06d50afe782890e803b00742f681eb03ca177415f86cb275629e408e84a3207a3cbc1838e8e86d7) (ReplayFast.packedGroup 6 0x48043b641e983d219f2926c371002e1d4a8e2c51f1685420e0208d188cf31dbc3be86789c1351ac704840708064432704cdff0802382249ad2750402175449a4fed8baa17843614bbd804e2ef2507c63f0509083631f877e83d307a43ca8495041a009c14680d701b24a646e8867b0cb647141f7939f1fd2283c1ff8fec941f5234a7e89489403284c5048a01142e2184507450f80be143c0e4506fa28e386420291688edb1db4aed8af483d30834146929903d13cb62028dec9e1f41a46e7cddd080a41721bcd0691bba09047d541e981ae07a41f780271fd2034406c820d051a0de47fd812d29e2064400783b3276254c4971926e86f3009c7f4828d06c64fcc25e8f0f0ed907a66e8940301a2036406b820d004e0a340f48dcf1ff60de4796906086f30de492682849b9f0d8c9ee89c10ed92ef6841907a87df009c83741e9810207a406880d9092a373c143800f0bbe0fba106c20d0cf90af60f98bbd080a32a2106d3f9092a501c1068371004e0a349d7804301a203646e895ad1b9e3c4494b8d330baa0fbc1f589490a0e4f140c682bd201e13f48ff4dcf810250ec6e792aaa75f01d49d75407841a009c82e906900ea501aa07d05d01ae501e2028ddca7fb0fdc82e53fb9d0e0c7c83653f980ea09941928f3f275f009c9f35061a0d23774809c3ff20bd3cb601391e50542367c79683f91e553a2e8359061086241721d1c3a315ed30760138c6d052a30721cec39d073e276a2d6ce950b5a3a2a106c28d20264fe402194f103ca075c33e8dd101a24e047fd9035011e0ef49d7820ca7f3075c03a9013051a09ac132835b0cfa03449f9d5ad27e61dac3c893b1076a33b49b68b96a7e708240f192dd29fa4e9a841c027210512f601384bca7e300dc72a5013851a01d40eb8c19277650ec2ef85d706f2404c1ad92971a920992809d43b06e64eec2ef8c1903ae01d4a0182692642404a926c8db07691f2e3e589d49b4717fc6d14f8f9f1e493418a8ef0a7df4fbc17f83171d454fbe77882fd21c909860a782609c47137471153e38dc60d2a96bc78b25ae4fb2130c15104c14f0e1ec81f2831315bc0c453738106119a929c07f1ebd482e09f8106a2db27644dd8351139144665a38f89a66e27327bed3811e9301049054b4988d611fc5a449ffa776084a165c72107190a4e3b88292851f443c70583f92231009e146828f2ac20a3c013957d0595110681a925281ab033c06a803b2326023c8b6428f804e0a3c146844113fe374401d94ff255a01f405049ff80ea009a220c9ff004d0f8607a84c88527190c37141d38e4e3e2209ccf492a9655347be4107922e0292013c28d0272074c00a867d020e1e4433d80270cba196c32c83e10935041e09c828f051a110414987950cf6041c9504293888204e46e8867d03a60a3c14680270cf61d9cab093c304d20ef41da816b26e62e5c149936d1e7e114c0cb81c8a6e70a349b953c383a604e414680270cf61e5c33e8dd1051e0ef41da816b27c64f0c14953e3851a11049b9d373051d4f0e24d84530fa14dce9dd85d72541110609c867d03a64dcc3ca867b27c611049e1948ca7c70a348e25373827237440e9828f051a5584132826b27c60ef41da816b06b64dca9f1c1d3051a04e4013956104ca09ac33d8767051e110498194a8a7870a3447c51778322245c73b800f0141301e34a92b6853b2bc43528b6e83a704e46e8867d22ee0a3c047809503224e040e981e52069074e09c917703a6023c04a828f032219f46e89381180e250c14e4c0784ca079c81a429d851a301c6e7829ca2ef45dc146828f02724ec408392750cfa47149e2948d088145de146828f02724f149d88107254245dc1d953b18cf61e441de517782720a3c146826504d645dc19e835d077a009c5ef517784560b2430e9176a757017c1f851f3804202f278fc68f0d9217543754c379f6e088a19dd381122e05e209cc28f23e6010c14694f106760f248f9804303ca3c7c1468c37270204d409c908901020a4ca1f83f0986f0cec1e491f300863c7c1468e1d24321754afe433b851e47cc021828d29e20a34147833b23e6348478f8043186e48642eb93bb052617549d893aa986f1dbc1e38775186d4ec64519380a75747cc1478f1f0676010c14692190bae4eec14985d90baa06e4a6381d3041947ce165826504d60d6c9d5433b9e3e0cec02181e5051e0a34a3983b5077a48640b581d3011e17542eb93bb0526531c02f80d123e60fc219dcf1f05960a3c14682650412078c9d8833b043e0ed41de816b03a64e04a638e1ca7630b2c13293aba8820a729d3cc451a9108361d9820d05e657723a6c7470e994dce3e89355a6aa06dc9b9538181b203440e4537baa8613029b9d59d0bbe352279dcf591e760c2c72c4ecb801e3b2a9b8c05f07d94dbe2cd859709d24c127a8cf571ea23ada997c20124ea003c997536b839a072c4af535f89b63b429adced109be47629a6c4bb0b2116ae2d586e50bdd4d2e0d688fca4cb49945b74557aa4a3dec2ab8b688513179c14445698aba2d922a9c5530ad22daa9a4c04301410a4e39e82931c653b5e00b86149b2f3bfc76b84051b2d4cee02190dca66713ac5684edf81ea4ada3a6c74d0efd3b2e29783ee9b23364476a8d9507f23b7a6c8cecb080a0fdc6c84ecb9b1e0ffc76546e38dce1b8c2f7516da06a))) (q (ReplayFast.packedGroup 6 0xafc1cb8795280619ec38586590132025ca2d83b7283e0ac215fc3bb072e27dc3c88099057e0f1c1d687150e3a1d5c0a284f50b2605dc9c0867c857f0e5c4fb88172afa02643c89017057e19f433d836102fe1ff4157894313f727545788393166527de1dd89f687eb0fd47ec49f7872e026415f8325102e05441b0867d08d22d1c28c86c70b364e324a9c5750af22e2a430cf771c66369c39e8d91006a53343ea87dd0fda1eb4951806b12a638e240bc325057e0d8c33e84690a3e2d1a35bc2ef0dc20bc215fc34d057e1adcabe81d706c205141cb80990f2216bc33e95ad1ba219ec23480d1039205fc4308fdd0eae1a842a884f50b2605dc4a18817039a16cc44988cd137a1e2c37a86d515aa0e4c58a49bda4522bd240bc9cf1376276440b89c89287503c8344861872e1e4433d817f202e0abc3fec2651e7e4f9a35bc2bf0b5e0d341cb8a8106e20264abe81d706c205440a289430cfa11a406887fd04b20aac0fe94032b5a37443e8815d0d6e30241c385972796493ca2789bc8d6f026443089fb0d6e27da430d3c70a3221842b789ca93f7075c04c85af13ee14644fd859b0a0e295c5ab8b2d15d62d640d58b1a93ef27347c447fd857e2a0433e80d108d255f40eb8943028a05441b0839701320d34158826d1ba21f443fe8b2502ee0dfc4fb89b7041209924fbcb810d8e14644e6ca3713991ff615f8a810cfa0e5c0a8957d056211a41b08091069a2d6c33d878103ae250c1328f3f04120e5c04c826d28b6179c63c82f113ee14649e385b1111e1ff44638b2b241e2c624fbc9f710c124464888ae0937b295c27e8b5715d6273c8ba8b58936f4f2c57a932d111e1ff444089b708262ba24dbc9b7241e26f25a5cf412c29104e57b841315dd28de51b83a124192a06540839701320e3c1a6814528e60edc33e8b2588d24e040ae817727964cdc4ed89d92b3e26ea14fc1750056165c14f4861946e48342b6959f159a2c945b0886116952a061b082bf857e2a040ac82bf071e49fc1b187910cf6545c6da890f072e19f42348dd1012e024404c8791202e16bc81a93810a3e14940ae92ab22312a063c8867b2b5a0d8c32c865b249929f6044828a94af47649ad92e91da127f699b89a493f7332ca6180f522e50afe1b189fb03ca079c0ac82be93f71e540eb83970cfa11a424a815913fa051428f882d0cf6374411283eb1996034404c82ab270245cc0ae8d9d13f6272c51b83a11a3527f60ac867d092a1e540eb8397105a19ec6e88225028a1c1c8e28ccb01a2024404b94fb234527ee51b8321139927de4e58b811a3628da4f9d55b0b2d217e07a8680908b09147cb45678ada15bc4ed44b38ada159c5ac44979c82460c20291ca872f07a425981d7294201d44a1849703d227ec1cb89f7151229f452b80b10cae217c54086e92a32211479f8bdf034a4f9a1cbc9fb13fa11a424b81d7294201d4ae380ff128607a44f98a89151629f45318a570ada0e5c35280b10cae224c42f887315021464a898a7e93fb125c0eb94a100ea571c09683c906464bc405980b5008227f24f9d4a1092e01d436f92eb0a4a206434989f293f727ec0f49257092e528403a826904d6504499894e3197a11ea4fdc1d7092e528403a8c0304d2250c79f89fb262e4f724fdc1d7294201d424b8269180609ac10481e3008627ec09695c7043a245c4fed17d020d27ee4fd94a70cf927ee24b94a100ea09a428f8bff0f2a07a4ac893dc93ef300c3c88dd1280620b499888db002d036e78e910a81a7036c06981c893e7577c13545ab8b561dfa4f7ce2b14c5125e1a68dcd03d219f42348495092e27bc4fa835b14e6295c5448a6314fa2a1436a886115022054a7449ef86be0d844fe89f313de27dc430851f13f5529e0f4849708d22a145398a8914c62a2c36a839725aa53daa50cdcd03d227d2673c0ff19cd38ae7158a8aa65f0c7483e4ecb8d2203f26e6d57d03ae08b47658dcd13824cbca5a95c69b9b08b494c8dcca65f08b4997549d94c6525e6d38d910632231a6e6cecb1b9a0cd4abe822d03d253040a88da727ce364412382451bee0c1c5314e3b9b4e4f9c7198247048a38eaa44cf491ebd3b2e116957d253236d26e6c22d06c63734abe822d1d9624d44e04ecb9b9a08b41af9517282137363ca8dcd0f2a075cabe8943045a07a46da95ad2b223b2aa40c355151151f60458420a8f33edc1135477811e02540154e1f885a387aa35d3f9151d4d1e2b68a8aa2374d1c399911a9d97080476593e694930ef452483b4a8af14d42c851b38f161a9c8d992d2a87f1dcc3ab4c4381ea131a5e1cffb27524b6a5d8cc43077908c60f18bc3047a08c45d853f3aa822a22610c3c727e52f0e0f18bc304663082625cc4b03f150de908815aa8634ffc26281d2a82f08241128c4583c631129fad49527e950562ef925ea80f14bc9d553f5a9824fd41f553f98ace543a220c03b088200aa9f9c14725594f860ba8548a763565cabc53af873a26ea971c5550ade26a28d7c56d235d2e1e1c080f705ed2d8e1c5816f245e0e1a5a6c3c9211200ac0e480f7069529060ba8b86946f2d345938b6310c22b3a510d0192755281e5108a07148228dc2358b7ea55715bc2b389a6a4df29142b189aa938327049f046c38d1e1b0a8d7c579135518863728620a34746bc01580f5234548061e381c88edb) (q (ReplayFast.packedGroup 6 0x20e445749ada0da3a1c26f905c846b08d483c4929925227b431689ac9c7340bc2324e31a1ee43fc1fb90f48c5718ac3138a309c57269416289b89bfb466426e9190846b3eb411a8f2a99871b8c1b64c45988a0c641808ea4988b43141838ec4987b500c1b64c2d804e48ea3bdc3170ef5300e09694c8905f0c144174bcd804e564a5c3c027273d0b4601382d0873b0e747154677891a19da300c4df0c012cae3c490248ca7009cac8447588ea194a446c4df11192c960138fe8854b009c15242a3804e0a8a153c027054d2aee0228e78939b0aac71849b785564cea0efc02703bd259e34d8b868e3f1c7c66148fb84123112478c78927bd1b6e1ca86da91bb07ac8d641a5804e0692430c31906363ae241ec83d086e237241ed123085244b23fec9cd0ff91b467448f2b060e40ea24acb1b06a62d5a1efd603144d0f3683e8f2b063e3a221e2cf8f28190eee8848eb109be44ba1cbc03b013e0c9600888fa83d31a4c76541739456280c5118e39144900761dd801c824f300c5b840d386360c147a2401d803a034c9758397024e1e440f4801d079204b433e9381012e034ca0195ad0cf64c841a588db1fba1d5c4b3944709ea0ac4a618f9314f9049e0f4801d079204b433e938102ba035c24a8469072e025c04c80d3064a0c9ca0195ad26420d2c1a681511e7e05cc1558205070e17542f89205008e231cad18fd1139607342b789bd16322cac9a0862d15060f14ac380b1292638cc39e8d91079a0f7c47886d103c218d4070812682e719f424a801d025a034ca01834b1e7e082499081512b5a07a406b8469072e026419282b104da1a0c0b986c709ea13ac3288547107a38ec516483d936e369c18c8d9082e70e5c33e849503d20ac4341826d003a04b4069940306963cfc104932102a20f249c080d708d20264192886102ee20f45c08172907b0d34592883c90c3231c71d95a2907b4eb457841e9803a04b433e80d7072e034c0f48665055a0abc4308791280619ec990834b12ce1cac0a88f771c661cf49f38da71b2218d401a864f115e1f7c0fc883d157607d2430c397055a0abc00e83c9025a19f49c080d7092a026406981e9017e500c990834b076e079c79f836502de05dc8b9947d0b2e011c0a88e3b10c12aee1229484949f10ec84a49fd985a2aec61249e996e215cc5a9428f868e4aa48444173936e2bc2069c01d07920e5c0f580d30cfa025c04880d101ae0364844835f25c2149477b40d383d60c9400e83c9072e04b433e8469092a500c4fe8bcd05ce034c04c809727020abc8b9820502ee175430392730e2a05cc19a89e907d60544147453f987a2762147c5970a0e146429f828f140f2f7c328428f9ce6293c80741738b2e057409692e111da03fc030865102e6165c50393cb1bfa0a3a0b9c173145a3a844d2417382e63a845b883a115e13a869e58fe482e726ec1aa89d881a7034c0b9919c979b04b41e48097179a4e0273cd42d1acd2f3607b8ea1040927f633e801d025a0f241cb8e790cfa1254234801d025a07ac19283c9072e026404b809101ae4e040ae80f702f248d417a85e10bce176493392550aa22f3419a8db505160ac41c789fd14592f365e692e09cf34e041ba837f05613906268935f231d38e62359594939b273421a8439221d37f688d8b709b9b00641134d9da3564bc229fc597144e14fc52b4d37848e44aa601caf107422752527c23b149d2f7e5758b590742273a5eac69d28f648d25a3c9bd13952d0e3c58b768f430a745b8436da5524722192c07503ae00741ad812d02b60e5c04c83250a4a0db2192c09106b601d40eb812d02b619fc192821d22e621ac29480ef24610c961ad807504d10afe574935d155100761cb82bf003a01d419187a103ae0c9404b8091206a19f46e88397012e1e440688ef709f234dc33d4a07a21644541fc8e06939b44b4884843b22510c9600e82bf072e300c192867d1ba211a404c8091012e55f406880d904d209ac79f82af0f4240d477b8519118e27345a349dfa02243fa4a9c95313d615cc4ef401d940e1db400e8791057e19ec32c865b2a2e3b5c0f2801f121d281e00e8791057e19f433d8dd12a2e55f44a1890f01a203641cb809701221e4480b9035237e29e477b91730a322d0c6654a018862447a3fed133221610dc894418f81ee072200ec2bf072e1ff404c957d003a063c1928a0105563024939876d0b2e2f7c51693cb2266447c218910a940319f4192801d0ffa55f41cb80970122026415f89c12846034406c8371078e46fc81a8ef71ebe13e428c837f23da2802416c16f270114fe9e5926e831f00741b887fd2afa0e5c04b809101320f1c15f87950cfa500c41680d901a21c2c5ea853f1a3246fa00ec7fd2afa0e5c04b809101320afc33e82af064a27046ce876d031e17742f686c50039063e06c838f0eda03441e391bf206a063c5928519140d36763fe957d0cfa03441cb80d90f2a19ec32d9403057e2f5438582af13820f1c4878097012214fc0c791be9a371a4caef4bdf8b2e2f7c3e5d3cb0f952f7e703905504a644c24fbc3712315007600e89088ffb0afc1cb87fd013255f43b683b713ee27045404b6193b20d4c4e449f79cf227da540ca31143a288c51981ab141928de02482718c1e09c24fbc9432b4643fc6fe840521e9250e8019568902f44ac7e290508ffb) (ReplayFast.packedGroup 6 0x1c6c63f4a0b972649f2504ca091416284c50a84a78ab6129a9e8c2ef1dba0bc40c7845529b1477600d8630a28738548a1840522c529369e88a4ca25315d42b989b093cf15cc2ba855b13cd22d645a8b58a1ef44a457849eb8ed243da34ccc0928860e1c1c2869928f5278e2ad857513c515de3ae8b108ad315a45b8455d9fa230242bb89eb0aba278a87bc7710eee16aa7c8d443181248d24a6c0d312993dc607c91dc81a7034c7cd830121d93c5e87b82f2987f3dc478b4671987e19c27b8cf711f220c7473051cba39627d2938c195257d46c60cc81931ced093e12791798f2a149c9af4f95862e1c8a71acf9525ce3bd42698ed48e4738d48d8917907fe46622a7c7230a9d3f761ec83de98930fb442b424f84d251c41274679ab5a3f72127c24f0cf2250c0cd819d023a09a44a886c7147a44ec888843b226919e633c940f049d19e61278c490cf21e440ce819b129d31261349471049e19e408e811b022a48b413494b51b364d6c9384679849e0744ae3867918914066708840522a9312612781d118924b24804901910ae4eac2ea801d252e099cab0955ea427484c5bb53b395d62c6c1a88b56a27f10dc216913e96c32d844d24495892a289a91cc1bd038e501a4e6c5090efd19e6134876c8643073c9d9424fa81609a4a38824f0f2219e433e867b268a2802127cc49259247641348679003a51244e682af0cfa56b4a01838b11da48e41278a33134a568c5118161118e0c84a2e8a2ca473250cad190fda47243f2a24c269289251c6a019470a893366c62482690cf219f4ad68a3110ae5124a2ec51d0f2e12446a5544987b611a400e895d145a5124858888f10b65862a24c44b140119e633c940b803a4c7c03e807f1ba23d7a371c07d1ebd19e6134945d289219e400e8083013e010c33e9345251a00548d185970c121db4a0588ed08361b8aa24c26928ba4b24a2486798a3a1e5c2dd8678a8930074a248ab528e323b43b6545d803a5174704940b0896215aa2ed2c9241e16ec00e920f2893502ca16c65d2b5a19ec3c889f2a81f007400a939ea81b51d409053fba4ca2bc274ed3fb062e0bfc74e53fb9d920bf48634a3d947a2832840d0771bd20fe484053f38c9a1ac29efc1d92b8d3eae845875286a740d4031424f86a63eac12782371b714f7637188ec968f4c945144353968e0d4c5b09471164d4e7e04d80931e0f40d495e4085810a3c1a9c3c013299d221e48b938690bb074c04693048cf34ef491186791a96387216fc3eb07da177c16f4857910e215c42e538d8f2a4d7e00e935daad619ea977d2ef12e53b5e3a2893e8cb3007400a86590cb63b5a9add4bf13e94cee4cd8590a4e30074938532da0da41ac39890669f573eac11e8ddca5d33fa492f4137826e4ba26ebc07d26e537166e282b31bad4bde0ce931ea5d302eca2e46738ce62562106cc19041a0a121b6c77106d9221e88688871bfd257e240847d12bd44ce38e83b2a2474efc60495b0a20f176490c4e9b860a0c7474d4a01a246441c21d8a00a247443c899842f224512d625a9498a55728345118395146549c6a5b8ac6a4d31ae436085eea217026c049836ca20f442c2199106a477245c04f46958d2a130291cd0f5087644021c4c2cb055a0e22914c1d30b2d483e41e910f2b124422906d3f313e9423e217908ea40b23eca3c45138a263b7a8f0cf3f23c142ce0c782f29ea73d4c859520183360dc490851ef803a126a8e5d48114c546b68f791ad239641b21a4c6e306914786a8c83eb292a186c1a451d9803a028a359c77f0a5e1baa0bcc01902f23eda356c6e30689172e35985cb0d593d4e89783091ea53c867908f4ca3970c5479451c9831e0bd28d6d1ef209130fe2438c3ea34713d42cd43e18b2e0f8427e479bab461e6c3148b46a31f0c1c85d512d939e2d641cd8b2ca237446c1f8512996660e545b8420b964628bc1058acaa17f42fc1838ec09ee30c6c91c4f179e2e3d82731ce631ee1447e0ba947c97030cdc1ba81c894732e0451c4f65988a3d9288dc7290a5d446623e9574a22b05d42a742c5804e0b1279cc01d29650b4e18c82d29da3065c0c881c885271ddc149491d8baa4bda185ce8720da0c2c81c491b9e723952162c91d120e0b1448d4e4194ae3a820c7c0f3031d295e52b8ed109ba39027a2caab058a2c0a710ce21141918ae3158f44a16b3ad47aa83072169217e74484cd1d21150e2a1885ea1ef03dc079920105e13eb67d68f271d0a0c7c82d50c595ea18b4ae450259fd2109280bce8520b60c2c81b501186320c1c81c4e2195e60b14554470b8f1e1c2a6fed50b1c4237f2801cf271d0a0c1c81b4ffda9b21a3a7f4c6391ff93f9674a831d215918f631c863d05213f6629984c29f8b1c1c9494fada4e2395418a8e989e730c7479c4fa784a2090c7c64f97a4d23a3a7c9d00f098a09ba7c7cc1318c219847864f89a7f63ca269bc6bb1845339e69b8f52951f18fc31d870492d32a3c4b4426f99ce09ba315c62d0c562dca7a2c62b145d3886a858e2109b6478236cc78f0db13d062259449297938ae71589d69e3b14e43bf46019e3a41e48568e950c02410a69dc37f1a760bda78ec23f1f4e3eb473686011f693b2e167898e9d435814513447388d211ca73cc16b14f939ce74784dd21352a3e547848f152138ee24c846713db20344cd9424915f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8639083e0920f0ecc4838c209e8f215c6d383150e4531166228f471ec940b62f38c029fa34cbc7444f61a2d23bfc18e91e29e0b05dc3e542c5858a4f9a6d5c7331c65109e07c84268a8306fc0de818f1ed5109e0458541084d24260f382c5003e3eb44844a198eda36b2483cf05120d21166d588448817285c50c840b13452c46715856f2ae1271e4e3856f162124b631a892c8a230e3c9d68f61137614445784f61a9da2bc27a1c6eb038136b65169565145228c43158a829afb47448e991c71f1a3bb4930902c9ad339446ca831f1b5934ee0408d7c93e343145c389f08f370f1c64a879b19512e7e0e4818f1a7529361e38cf30f3635a2494cb9f0c5a29347e889289d47033c48b844093973a8c7a189cb1ec14bf697e81cd13ad274e2d7856f13a5533e0e180fd243d3f462b285711489389e83390a9214e41044178ff29c3f3f444b94241848242b26ecce1f1c4d37266e48ddd1bde20bc6ec52f9a99e45126d2cda525f12ca6594825304763702a67d19921a2407441791969dcb10ec2188ee4925724ac79585f920f153260138a88a98f131495b8131204552460518199257d307660e8c94a7f30c04741534b9b0e53946f749e995b64c9458344b3896627a2586c56d16190e8e1ce83a2a0233a1c8088f28a50b00540159285013948bea64922ea4e34fe42b98a9ca453009c53f49cd8146010493845358a6a273277dcefb0a912a5626c84cd214529d653a8a93152a299c0d58a7aa35f3a7427e427984f241f27d8cdb5144d3e9e1208fb084f33a2481d82791e551d7691483b68aef1d742bb4b7b8b3e168c2d28b7a99cf46bc7d38ce6a35f425c797824b20a143fe9a586f0a10b0b0c5664845908a392a7a6cf4d21fe091c8244b6b8ac22d92586c55516d51d763ae855516193b267648af0936346bc84289b09c2f385c11c8fcc92e326bc4b853af8ada15e44e150858ade292a08cc1190eb53f468428a0c9f3704543ad4e59a13a134c8544d81848e094c6c0455da78e15722b3c5671fa138e672c8311061a3e6a597c0871c71274e4ea855513a527464e88393165d4d5617394cea50b475c07e4a37847228da190c027064124b614a892ca49b08eca485123a74a531a1c4c72107113a0634191229a77022469d482f853220ba1c8c3911d01325e3308c96896b161425a5243837a4d528f6c63b2b393da60f59284853f06cc14f45578f0e155a220c3c7088104061e881009e3f1da478f433b81b20cea51bc66b146d3bde0208ef69ec723cc9f34f598106490a496c30112593c863c7924c9853559c5164b399852176495c49ef90c21b348f643a393de0e8c9d7439187220e7c59c4e9d8346059c0b684c887470e8c4f74a9b890a54ca535c2f305e203dc9594a61804e298a4b6c35b2b8d25ae2c384c6890725ac241848512d925ae4b584871535129e5308a6914ce29ac2538a5e98e731cc8314e6b858e26023adc20903c61d6a72ccf63062a459a430c8611d3a39647b48e5a9cb30c441878e6a90c33c844308f59063a3962764c1cf12e52f9e0e78be69d333a64a784e9d86260c3418a8ec88df73a7437d4d19808a3462a79d04920b60c1481b4e99a9e63a64187906ca9e70c4418b8e86a9e3412482d831d1d09207640e938e8a7f14fc57a54ef838e1df43f45239836e48e22aec55d16a553b62b789baa9d31fa4230866107e1539618f8d9ea8cb51948494e6d848239b2a6ec78d16e539ce7399094a9a7487c81787e8938b189c4e254cfa3ee00aa90ed09d1d26135c8544c29985205b490e527b9bca41fc1ff90969727411c8518ff908da4242318c0130c2217843184a0b8b861e621b7c36f08cd26865058b9324f5267e4cf8483090a2682232d21f08c953261e382ee8a9f05d42a754c7802a51d42ce5087a10e57346f75371a90e4dc2a57d36f122120b61e3882ca95b1e4cac154ab892653b2723c31f1b212b6636a8ad89be70fdc6f94b4b9c8e2d2c20084031ca1513635493c9a9a626526c9cecf1dda10146c95389ab6e4292594ce4b04723f7a478c51727111be644988cd11e22ca437c50bf81a24f22092c6d5024a1414a26894a86a70d4c0154ea3a17e0c641808ea2922736d419a891304dd529e7d79097048237926e3c23b04a6371a6d5c253048e36aa490c9210b61528691a84fca9331e2c37a54938b76295a8f9d22b1a3247cc0904da584a6091c6d24813a86a204c3395485a0ea41f426790769e3b16f478e548183aa068aa3ed5b309a256f2a3ccf2b20f209346ef54738126026c0155471866a518a20bc61f00c2105aa2ec30320223c9254bd5711c56566c54b4417882e5302a24cffd0d914c563648a5693c74c544f19578a64f4c9c132540f95d62cb41c989cea43b4ae461485e124391a665ef89110d32295a1aec22b06ba089aa05c20903c54fd6132835d1a9137a679990a5049a37a24dec9bd13b10e061e483eb27ea352ca4a83ed0bc2016c1c04e61878e24425a5ce29080e46624e5c3031cc124464888b4b1395244648889ca97430e84519499f933e121c5d0521f8172487a9fbc05908c94b8e96f93f702de3daa723d1d323121014723526fa5c649ba93ed5a906c5325e1f286208a6f325c91c94070a6e38ba18dcc3f06360c64aa8512d981244b263fd3970d9a1a6e34d93be870307241c091c8942b26fc2b18afe9427) (ReplayFast.packedGroup 6 0x11a46d6417382de04b40eb83c9122e0d6c23d867f10d60874134416f82de01d4a0c806d05360dc437c809110d61ac40eb8071206a14942918519019e11048b980d70f461eac0b981bf0f9e03f4a10891109d21d620b9c0d7019e01d4038806d03ae00740e491ab14823dcc803911306662c44a9b81728f572f240118c1314823254a4347a382220724520876d22251be60b780751e72035c0388519200e035c9808f8e8d6305640b742d79b9237b20b7c2d7012e024414d83710a4614940b791bf09ee1ac43b680db803a557c58880da8d630b5c048829b06e2025c0b791bf022e1d048c584f909ee14942918519206a075c00e846901fe188c41287591cc2244409381c91812566c0ae93cb11d609a45ff916d10ad188e134840d97fe231a1f0d0ab1c9e08e47f0416f924a0b5c28c809105360dc404b903503ae05bc14fc1b91e3105be00e82d702a21494291851901220a6c1b88097206a075c24c8f5b13d207f4155825902de13d427583cb12220a7c19dc76f27090a7e350891113f60f8400e8ee30f1a0344234834d0392150414f833b02ea274ca9f840d11262bd4ac58aec881b103433590eb06063be219dc01b19960fa419d844b24a910366cb83031bf2101487743e1a7ce4e242258aa513a50a7e1388af515da189c3699079203a3f54ad082b3137109c6138829f0cd63b5418190d087974b8c95286c4853f365c18190d284e33a24181903a82df0a6c0b7876f0eea1d4c730416f81a211a4116801d05ae05441a685250a461464048829b06e2025c81a81d7039220741388af51c5a0a7c0bf83e10eb2154437c83cb22e605bc77189fb15da54fc96a8db687970a6c3ac85510e56149457a8b9b01a211a4291851905ae02441b88097206a132c0eb80bf008e006c6658fcb07b6112c85988490d0a0f2c206803300d610c43d587a323850f2e1e584051612188c35888bf086236846e946f9937a1be48198fe10b620acc55649bd880a189c6e28aae853f2bd49f3844b15e6189c84690aa84e303440e48469012e02441b8801d04e245cc14f816f0eb23b8c4fd85512a7e224c46689d11b6e26f2138c0bf008e332c2258add161e0c746cb827108623b9a138c4050cd636141388d82961f2c247b0843123852c262028e53086238fa56eca0b063a28de74a84051b0d282e6f784052159207606881c906e2132c00e80bf173e282c57a881d22e605bc0c78ee30c4e4be240ecaf501a207242348371003a006c66583e907b611441f087591f563f2c2a8878105b221242048627161e4bf456e8b09103a224a505ca0b16c60c7476a8e7f1b1e28dc7384b639fae46647148a372041282e6cb831d23350f86505891116c605dc1f04fcb8eb24b7c2c1833a973f3f4483c8af50c4e2bca4f4c52305ae007406881510a4a1464048829b06e2025c81a81d702222e7a424c849109a21dc44a85b113d12e7e158826517fe4f9c5cf8e3b82fe38ea7adc52305ae007424c829b017e3d6c15582591e1e231c837844b1f9610c480c4fcba28a38347e58a3720153d6e99388c69e870a54150901e9c13463c7ad49c7a91a4f9a16bc2d7138e52d409f811f02a2075c134820903c6041a4e3c29b06e20b5c08f81172316075c06e82d702a214942918519138e29b60a8826a93672c9453142d78a460a6c1b882d700864a6490c85d513664b848df93c51146020c25b801d200242fa4d9c5230a32075c0a28043243217544d98a19a29638724d9c0432432175400e80d1278a041c052849907e21df49b942d78a4a148c28c82d713664b8425b89c7803a11a47a149b3924a0b5e13585250a46146414d834d003a09945ff8e1d27ce525c234802715ea29a45378a6d1366297c36b949e85370a6c0a782d689734ebc4e342d78a4a148c25c82af05ae146400e8e0913822862704c4b9055e0b5c1354d3ba3ca4204398908689730b5c28c829b0a4634eca5a852509721db47044d3b8536045c08f82d70646462c1d983c72911100e2018df7080237c2201c4070806434214dc29b05ae024404b8c2900ea506415782d7003a14642918525003e2862520cc611f1e177c2f28a409433446450c4c29803a4b848df85e506462d8640188a327cd241e00e90bf288209a225cc01d08d227046d68b61241a30a451781cd004e280c25c8a3085370ecc1e38d3b019e4ab469d80752492033c038806d05ae0a6c292876d097a241a69dc3bd07661c7416b92e11a76498425b4d3b83ca010c90c91bf0bb234ea930c46905ae149428c8523003a09ac7a1c9c114310b5e0a882d68a233dc485f42d782b224940eb851905ae0abc08881450a223c669bf8799a6e23872288c2d7055e04440a293810ebe0ab400e852301a20d841a681d7264e14441db875d0f3205dc7a18c7924be3c6485f4f438a3213f44aa8f1982fe3d8a288c2af04ca079c088814527020074291849906c21464288874b0e8a1b0435c88fb205e3d0a288c01d0a460abc9938111028a4e043af815d06c2555457a8e2d0a210b5e78c81c70386075c0678519037a4dc416b4f1983ae49840a6814100e23c6497dc111020d4986930808100fe2ec43e787d0a4c324941d983c703ae1f440bb80dd24c2010c05252618a46029400e800f264e0994164822b282a42fa917d0b329b248ba7b2c343068e187497d4beda2e22fb2610c41b0bdd)) (q (ReplayFast.packedGroup 6 0x3ff436486eb03fe1dfc38d871d02f105ce52b955515fa2b5c5558b7f15f1011e06d807525e209ac0a280ad02a204449c0826503ce0d6c04b81d7008e45cc0ba818f01f2164c0b98415850608aa0bbc6270ded05ce52b8aeb28825552023c0db003a01d4978826b028a02b40a8811127020d6c132822d051a075c05f8047003601840b985410d8e1cac0bb817927ce05fc85f94250a763ddc6c88e331b4e1cf4a668635006a1f743ec87ad115601ac327866b1c9610ec7124177803a0eb41588e3b27cd05ce06d807504ca018400d801d25e21264056852904d605140a881112702079c0eb841502e605e49f3817f217e3dc420d89eb298505ce13280610036007404881770b264f9c0bf90bf101a109415885e706ea131c0b940db81b601d492487f09093486c00f8eee8fe3036c0a7814300e2075c97d46e58fe22262114cb8d1475045e03a807103ae079c08b918b298250649668f64822f01d4a0d81e700da46ac37282292412178430e81170a291b9603a80ad2982041a1f7ceb1221213548934117815a075c8d58c42820f31d491840db83ae036c08b80dd037212dc08382c983ae4dfc0dc851f015a05441b0835f0e0e3ce461b92991b6a144208bc2c925320b2408b89c113ea045c06d851f03ae009c15e93e707de228c9d58f4902b50fbe2ef93bb177a0fbc2028b868593045c19180db0a4e075c1358269008608240f186e512da0b22372c04324150b2697081030106538c4834117815a036c28f834d02a20d841af87072532045c16492090cfd045e01385111b6a48247b140db822e4a6406d81d70dca03740dc84b7020f402402081068dcb036c08b89c10dca02b479c801d101627e41ec90788dcb009c05680db03ae4f14372851d09260fb49f346e5a636010409f82bd020d036e06d81171e72535a288ca271f26283206dc1172532036a164cdb513e9036e08b80db13ea19fca608db481b702b408b86e50506036ca55867e81b702b4372811706c605140a88111270203440eb851101b61a4c16446e5a78a05440568117028a1b9428e849307da19fa372c02706c604449c0851117aa0cd48078fb08a2314a4aae94c10cfd0b269d48b2482e7295c2884117822e09a4135804303ae08240f18107025a06ec94b85d51a91045e08b92970baa075c50c8117252e1764699804306b6075c0688f1727b605140eb8107037e1dbc1e3877517621d4c0b9411784ca0b2428e8bff1c3a0994164851d028a08240f181512702170c2dd93c506b609945ff80ad0dca08aca4e8283022d1b961328bff069a009c7b14511aaaa2baa164c35b04ca02b4294820903c6051499393c504560b242f086e51c3a02b42948515003a4e04a3d8510904b3ff4568481dab1a2a8c53846f985de0bc400991068d631d243a181c08b9b1734913469781ea0a222b3ca091421151e0f3806100551516665811e89933c7c3bf4473973617cc2fd9198881708240f195c7259235221d9c75122661d621bec54508490d1ea8c921b0a510a6e1a78a7285133b7ca6c8c068507175449e4243a04e3b5a0f8c71b2a85045e1de83b306fa1d4206dc08906fe0a248e440cd831e48ba056c0db013202b403680db023a050c08b837123260354a3b80cd0f9e090a08bc01d015a01d40a180cf022e036c08e84cb1da2078c08887cf296650846488bf1192632a43bd8cae822f0564056c0db0132045c94c80db012a045c04c92190baa07c405b80d1015a38720f8c11703ca036c04c8095023a023c8df92190bb234cc1ad92110a322e8c178816f1c0207c496c9477019a090e27480fc83e3006c26484fd0bb6440c0b9c2bd178e009c806416f813206847688a490ede1dd43a8411781b6023c04a811d1852036c08e811103ae14640a28f1901b6025408b8371028a0474088938123ae00740b7809902e60184220417382de249406d8145023a04449c0816701a22e8c8818117013236d479c8f0f26b60a6cafc875882df4c9c70e80db022e4c9c0a2811d0132023c0688ba305062c94a4e411781b6051408e811103ae14640c893810f31036e0eb816f079204b448b80db00da01c403a80cf01ae045c0f2802b031e05647b2411f94ee2d3208bc0db02b205bc28c8933029e148c06b80cf00ea01c4036812d03ae0f2448b83270996007405f8139200e444c013824306d600ac06f818f068e1ddc2398edb22e207c206dc6b103ae05bc27c84f70a46045c07f811f012e05cc00e80db03ca0abc8c587410eb23fec234815d152e4e247878f050acd036e35881d702de04b437c84f909ee047c04b92170a46045c07f81730792245c193801d13820dac435918b0e823fec234849902ba102c06d8f470896018496d88ed0ee21a5c2a393a924de38e237cc1510d63047c0b7852502e604b41e481d72b8e14642918f1907924e040ae801d093211a41a680970d621be4a0f87a32ae238ac7108b11039a4cdc2d9862b11262244425926b03060c7439183db08962c3c20447a3a7ce3c3c22587a3218a1eae855908d20f11e8e3158fe48df3007437c8bff27ce525c71046f9803a36d46d646b1869a0e3c93f8dad1b6a2ffc9f39571168a38aa14dc7690ee233349b2411f82de04b41e481d70536047c083429b82e605bc0eb85232b8e0d7c1a6851905362ffc33fc01d088352cc9f3429ba53236d479c801d29ae) (q (ReplayFast.packedGroup 6 0x8a424a8cdc84e3339c7df823f902e54dc84b823f1f5d082e803911304a208dc1fa8fd483ff28a4511937914550736ad286a3143507063b691e11c3905e6315912a82ef0f6451340b581ae011c056801d016a4f0c75082bc816b007405a8527093202dc023808901b6075c0488097015a420c00e92e1237e17945b040b581ae02d409683c9011202b40eb95c701a23bda05ac0d7016905ce0a1801d008e02b48d5859313c60f643159190816b02b4023808902e6147406d84930122025c05a801d25c246fca4a880327cd05ce056808903ae4c6c00e8499016e011c09993c3210504ce11484951d42415a05fc46701160df40e040b5a4561db462440b395d60d3c58d408983ae05640a280b30a3e0a7c059870706be1c24293851f028a05440ac804701b602b40eb801d08d2126405b8173016a05740448ea11c5655c458881331c4204141ec88eb17fe39c43c6820a816b075c05f81c8811312649f381bf0e0e1c243808bff08a202242a18291201e259c05a8a27139e389c066818106f105ce00e82af02224e043af8173162e38820b9c51127ce2ffc6da411f8e3a4bca066ce951cda361a05fc7750ea639845e340b58a7a164a044c089038218fc1c140b3828a056402380db015a075c00e80b3016a03740dc937f012e02dca0f80bf06e20ac40bb8740817f011c0598159016a075c06e80b726fe06e400e8151015a08443638283295a2524199813324f502d602380b301b6025ca0f8091003a05cca1180bf0926054408885bb0b8605149c080ad016902fe05680470166036c04b941f003a05cc0a88159017e04cc02380b301b6025c056852906c61ba4141801d093202440a280d103ae0f9c113811e817f011c1b18327015a14a400e80db1eee05440ac834d051a02fc066862b1e6a37ac74a907905520c641698fb31ec61f5419a85071012410c612909e82e70544059804701b6025ca0f801d02b202b436382830e961d140b994ab02664f9a0b9c36302a204440ac834d0a521264374877f08a204cc7b140b5837e1b1ca2487570bae1c7453e40b3828a02cc0ac81d702e6147405a81b90f3102d606d80b5055e05cc05681450166007402393810b7607cc3ac879b07b23a820b9c0db016a0abc056814501660074023815103ae05e4a439381066618ac0b941798ede1dd43a9879b0b362c4452641778d0605dc294833302f2164c4f1932282f312ec47740b5828a02cc0eb815102224e040ac80b502ef14743cc40b5816605149c081d7290e02b400e804702a20ccc05a8173a12e3bb48e9918509be3a82099cea11c5654e471040b5808e007431540b3803a011c0a8815901b602b40eb80b326fe0abc15581330a3a124c2e185bb0eb21a640b980b51c8105ce835905d02e310ec833413381b60564059937f003a126423482af008e05443d1815d008e02b400e8ea1162238acab881cd0b6622449358183020a3882081cff5215a410c83c90ab1d2a137c41740cd8c5641a2059c1bd03ae06fc059818f03d6056402380db015a4dfc048809722e603342498529026e0cd465d8610819b06fc0de814502b2075c00e84990a3a170c0668381066a0ce42a240b3808e05440ac80ad01664dfc2498529003a0d8caae94c127ce555471040b3803a011c0de80b30a3a02b40a8815903ae4dfc2e185bb016a295c114948f15ea28445818afd15f23d1423a40b5837e06f434b40b382b2075c00e9504808f075c00e8075008e06f40e181c7016e02cc28f852726e2126470e40b3808e02dc05a80b3038e070c0de8075015a075c081815b026614749b880d100ea3872099c52904d601147b49217246209a41158f3f0c3a530a081c0470386071c0eb81bd020614749b880750265040e03a80db020602b41ad8151008e02dc0e181bd0a5205c40f282af05561d043708ad102e603f42838e1c82e71adc5358c090b36278c34c914282e301d499381339c3a040e068804781b601d404b8091015a075c0238361064609a40b88102808f01d406d8097012202b40eb804703ca40d4099815b04d205c6a0590828267036c03a92f1026616ec249851d008e0abc04b809103ca40d40b8917307da20b40b9833b02f105ce06d807525e204cc2498171008e07948b981510b76170c1578097012240d405681d7003a4e0407a8825223e295c3ac8a0682e3036c03a8047055609640a892f1026616ec249851d055e025c04881e5206a02b466594ab05be0a0c3ac86990ca104ce06d8075012e024402381e5206a4bc405681d7003a14a424c817322e604cc0ad8269281629e2099c0db00ea011c0f28097012240d40568529003a4bc424c817322e6075c0a881330b264e2c0b884bb0f9e03f2099c0ad0a52036c00e807525e2126402380970122079481a817322e620b415781fd02ee04cc364875902f324444634177815a14a406d801d00ea4bc424c804704b2325c0a8834d012e02440f2903502e645cc41682af03fa11a40eb844b216e278c8a189fb1dc624443c685b1281e0cec3ac8893031e1a84466817715ea0f64138417380ea02b4915813704b24b82023c07501b602b49788469012e075c135826502a205141ad81e702224e04023851d0926170c2dd8bff02e645cc0ba818f01f2105400e8a572aaa2bd45818a15235105ce5ff8075015a075c00e801b04420a2406681730d8e) (ReplayFast.packedGroup 6 0x90c334858d0f261d5c38b84c71eb20a3c98785c50b1a068c0b5841b09265474a918a5328fa47fa121d30f0836126412181a508a24f9a121c52307ea1d143c9877f0a3a4c3c2e2841b0322142c249801504861264147832312da1102285c50d280d0fd620d930f09260a3c3c9858d0eb251fc9688751071e0ec41d7847b03221c6c38b82dd25d223c46ab868114ae0b3428584531da2228c2ea92a107e9142e166801508ce533c02183f489933ba47728ed308663b3214acf6d1e86241414a82a1085e40aa25bcdc1080a3f4a24cc5c50076035c96544958076035c68f447b851e1e4c2c68775022234843a844758d2a334220dd30f082b007c24e4403803a4e9c73b8145049d0fd61378a6712ee2aac57f8b0302ca2b8a147c28f0f2616340cd87651eb10f9ea428a951cb10a3e98783e701260634020852702a20ec41b885c50f26163462f833b0eb21d5c9b284f905061a3c38e908b1ace181c147814f07ea3edc91e43f584ce1db450040eb81d64e021f7d14d0ea10f9e0cd858d0676007c1f0c13f13990f4638393b6870717642ea91dd0c210df692793ff27450dae1e88940869f007c41d41e78412078c0f38d36866747bc24c43238d8e1d14264431ba5520d1434985ee859318d413e42c5a30e45ec2199182855310ec8da429f8ed650fa144c01d12b909c600e956c803300640088077803e01da11fc19b20d908c62dd91ef100d086ea2093f70455082e009801b00ed080e02880bc83ff141c31041838396060a0f5cb471439076e7db93288207040c83441d7953e0f820e3ce1704a608ec6dc41c5941641f20e0ce1b229210148b541b99e5a41ea0b9c77f067a4b720b7ca910c4e2a4a06ec4031bea438420290ca816f076c05b849301b9045e3b190e281b7158422e89dc81ab185c10140cf9b4e391c39140b58b7655ba056c4fd0a0e307a053c50b1dbd025e39a8f79215d025685387332151023e51b8e8880eb183c10d401f812a053c04a8075014e4a04047801f022a02b404b8231013230649168f39183a27d2053c075003e025404783c917b650ac3b680991e72324a03ac075011e078c1048269012f054404ac08f003e025404c8c19012e3ce464a80b501ae32840f981110f9e029c2008102816b023c00f8099012e3ce415e4097803e023c04a8099038a02b403a847b06c204443ba83c70ede0f2469981f30ea60af4013900d053e29d204ac08f003e025404c8097011e07140e3816f003d025e1038110811f007c04780cf01aa0dc40c892ac811f007c05681d7012e023c05a811b022d02d600f92bd016a1794451408f803e02b40eb808f0236045409e80da811f025c04780ad03ae05cc3838283229505ce0b98097011e06e400f80992532075c00e82c9229653042ef94611b5236d49dd831b13e106e604b808f003e02640eb914b285e4c9a0b9c1d7003e025c0a28099011e02b400e8191290e4dc44a482c90a3a141c2ea85df05060ccc94b93bb042635f4993880a822f045408b40979c3a023e068801f015a075c0ff809701a2007c047809503ae05cc8df92c90bca28820b9c0970372034400f808f012a02b40a287070fa22e8c76891030d8e059c672817326ca151c2df409781a2007c05681d703fe070400f8099011e025400e8097058a46fa0e0c1b9003e026469980d1028a3b449f38027293906e60f580d1003e05143e881b91da2440c00f80d1028a2e8c04c8151015a05cc79c81c082e7007c0b38095011e151c0a880ad013200741b0826502e64a5c2ea94aa83d7007c04b80d10132023c04a80ad03ae4a640f581ffa4023bda0f5c01d121246fa0dcc145003e03443e881671da20dc4a3b8ccb22062e8c0a8801f013206e433f80ad2bd228e453081c1aade47fc78741b984b24a620bcd3b9267505de3b587730ea505ce24c8529026e475c5d585dd0bda4c544984117a402036e77b922d13ed02d600f81d7286d025e00f8323234e045404b812b28ed025e7be8099003d024638e80898f261d4a038d27128d501b67c18f6e808f3694a3c401f81b602b400e8047011202d400f81bf0ede071c3be8775038a07cc0dc806d00e2053c04887cf0222079415782ab0e8203f404b851f0a4e045c19994e912c22e240118ca70eae157464a411783c6335c650823702ed025e0f983d90511007e04b85270a3e02d40448047003a045c03680710286033c9568a4102e644641998f7312c2367496781e5003d05ce08b80b5011209c408b8097015a050c293851f016a011c0b9817720e505ce067806d015a075c00e88031d4255c475191ab2aca07fa08bc0970a3e070204bc047016a022406d81d7012e045c11f817900da050c06792ad05521474520820b1eca07ac0b9420ba832082a154c0db008e022405a801d022e4cd411fc0970122075c60590350552033c8ce823f031e3d94a0c42a9812e0244605903503ae46fc9bf823f0e8230dc0778f64822f036c00e8047016a02240bc8143019e0aa493b81168553075c1938f6506d605ce0c78740822f05e406781d7016a045c28e8089029e02b400e804702661db41544117803a02b4023808902f2050c05a8529022e0d1c0678133121e05ca0bcc1790a3a070605a81d726fe12dc3cc4179803a011c05a808903ae037405b8333003a07040bc42a987de2ee41dd429f99f2137c5fc42898792)))) (q (q (ReplayFast.packedGroup 6 0x10c464e41bf837e1ba46e881e30412007c13088f4837f1d8c27b801f0ec61efc0ce87270eea1dbc0df893b0ea616523dfc19d0082485a3cdc01f01451d8e0f98763194e10ec65647638ec6066c39387750efa1dbc3bc91e88ec71c9c3df879b1ba233cc3e78cc51ae225343b787750eaa1d8ca1a80990f8d1d8e60c8c851ada1ccc3b147c799e61dbc3ba87551cc11efe6e8876f0e4e1dd43aa801f27a615b49e4479b8f9e07cc6e887270eea1dbc6b986e90eaa007c3cd93d3279250d42b687b79ae233141828cf28f4733e43988cf68f371dbc3ba8755078e32bc6488ca718da325426c873506ce20bc59e8985167e1edc55f46e98f9e0abc37447998ec6323c1828af68ec7078c1e382b306ce2afa3a0c367154d1c9e0a784032502078c104815104d11c961e38ab88807053c392801f0eea1dbc20188f505791c960a881e304125072374cc19037e066c5d8463d81063d0231cd30926a24c322b0d451051513ee57b83b11375126e1e381b3037a05ac68c4461870a4e0c174845b8bde0e6610f93dc872301146bb84fb0c0e4c2c04693b6871b29944b18a5f14de1f4c53442ed87222bdc395900d07322b8210dc01f002a024c04d903482f315542b08a4a811b149c00f8015011a04540b583c71ebe046c90f849b027e053c0e88e7700b63872046c527003e0234251891906650236292851f0a4e074400f817905da0e3410d808d277221742c8408d8a4a149c10d81d102f20bb4230845b0b221c9c00f851f071a4c1404681a1277d116e0b583af0b0e4da49c9845a88c3086c292851f0a4e05ac1e381d108c216443c7871d280d1186176851f02d607441e393ab0bc22ffc90d801f0a4e14940bc838d0e4e583478b421b803e0744293851f0a4a05e4176838d02d60f1c0d182dd27fe0ebc230837304362ffc9d5921b19e1086e00f88f903a20b74292851f0a4e0054374925f0b3a177c31e86392b8e086c3cc46e991f20054a74845f1202487c0d2899d0086084cadf8a7e88c34ffc23086e9101a116a374d4a90e4a1dcc92f845e88c34ffc1e38015275617542ef85e10cc21ba492f94d314ae00ec91494d6871b05ac26293b9071a0b74261872703a60234986438d898a0f1ca2b85910a660e3422d93ab00be177cace94e888b7117c8f6846085db05ac1e381d105da4ab41e3816b0a1e3872176c01f02f2147c1e381d1038623e495f83ed007638720bcc5250a3e149c0b581d1003e00541d58093034605e404d84c5206a2e8c1768e81260a164438e820325e61c1c80442ed803e00540e883ab0126026c81a8ba30a3e14940b581a30a4e05e426283c7243e0b9c176845b0e8216443938c092c1a0a4449f89b70ec627bc4ce943526711d060b5878f0b0e1c749c9874088b71dac3b9845b0e5e409c3a94799803e093ca8e83fc8ec71e54292852711ee3e723a0d23908bd1cf60a392b28dd33b5c65b46af8d0e1aba370c01f029604fc91d463fa576573ca1a46038492496a276c4ed25710d163018031062a09240fb4007a1e2001c872840121a909ee0d48344845f007cadc4007a08e1b847de863f1e96001c3ea81df21a9001e37490df0e7a18fc7a590f30bfe1b847de822f004e1fb43f08865174a4364635844b21aa3ffc01c863504f6001c005927310f214ac16f85cf09fe12c428390e88e7b1b847de82b31ffe1ba486f89ed055a0232374d0f308624352370d0f321e2435421883f721be436421b94d521c91ade02a8699807601da34bc6df0e1518fe31f8681a08e1a5c8638681217207940138a63061e3aa49ab90f121e6175c3358a872b5a4c5ca36900c8d2f43c486386812172411c1558fff21aa10142008dfb21ca035c8f5814f1f7a3aa41598be28d072ffc91894408d0343c40ac8dfb080a435233fc01f127518fe87982af003e435421d8f8521d918863df80048117022c95645ed934a0e8450645dd838a1c8c11694c10b7f371c7f1458d8f222a822aecf892406246a2a2d5b52149150e3bf893f26fa430a2a0c99d2a5114f638d893e8a233a6c3e38eb8894f1b7c8854499813246c2249c7ed1069110604c899c804b1da401240b38166289a201c3c902a2505c127428f833a1d62121c7930486007400a828f08821aec14ac6b5156d0a3e98782431e1200742e287930b1a0a543ac875107621dd4147814522ed0fee79f824e851f163498785c5051e090c00e82950eb20ec43c987510e2e0b74784877525a21c6c974947f11f2064473b88f10d02295c096833ba766280214ac33b261e1714121801d0a223c243c9851d052a0fecab0838127cd0fee121801d12150a56121801d0a220cec485829486771444987828f0b8a0cec4b6829486774c3c19d8498852b090c784930f0b8a0074288879311f20cec14a87450322100a14ac2430b1a3c24147801d0a220b74291851d28b216a4939833b092650ec26480150f261d5c14f86510e320fec14a8f6d0632129a288c2430f2616341d8894e8a174d6415844938f26163438e952088f70b7417a44418b1a090c3c995ad0ea1106ea8e826e87f70a0c30383fa84874c3c20d8493002a0a3c2e287930b1a1cac0bd83f50676090c14688e50762317c04d81a30eae3d640de91d708ce0fa484585f10c0e13243288f6d063200d40fc87db106e0ea219dc58d08f60cea121c523261e106c24982dd051e) (q (ReplayFast.packedGroup 6 0x3b63a791a281d703b407594748e7b06740208d450dc11cd60cc80a722051c9e050949100fa029a392c31f0bf61a1c26b888310de21943ef88bf27e60772379c2af1f091ba614682991f0a4552340c01f11e9144e1b8873c855310dc15441db8ef2076a0dac1b50a2510763c98680817302e420e46e380b244f236cc01f17cd15a69fa826a8aaf122c2ab4101820a040211acf0b0469154e2a985688d9b0e3ca2e46a98112221a289c1c30a251a0638d95148c3706b437845e58f224d7a2e9d5ad003a00543c887510d722ada2d3c89f0de514f669d8b04883f1094597841e898f17b45194475a09241a41258f2887cb36542008d8e87770eec7c685f71edd0eee2fc8605230906de33087e9036e06f422f861f1e1a53bc13183ba8227122ca198112869319843f481b7037a3c34a77815906920eee01d8d1e8693198422f861f04c504963308f0d2622198478684c70cfa198422f83e51e1a049429393e9286a4aec30d861f07b62f5c291818b0c7e3ea499286a710fe21dc41088c90ba62cac39c93c90b4e2cd2092c66108be0f9478683490c3e186c5eb83db27d24f4c95d818b0c7e38b4992812510ee189c44793ed13210d2633087e90172070c0de845f07ca0fa430f8f0d29de17942f085df0baa0d84131834904d207eca1a802b0a4a053c7d483bb0d021aa4aef893f0e0614f438e84748d5350d41a1810505fa150c003808d05e11a062f285df0baa1a8435486d927910eee330845f07b63c341f293e90bbe175430f87e9038617941a4818b264a21fc4108fa9286a06f4a7785e1271e0b64a6784c10a7a1b64a2683ba8a7b14f4aef43bba2220eec2009138898f19f447a40f598ce14cc2f394b9098e526c07a43438686554477843439db23c0c1a1843b0bc63bf2325c44b0461178e2dd84f7803e128a1f0c44b29790d0e780834307c236621a1ced91e02007460b84f71dc200ec1a18efd08023bc411881550286114c881923a89ef3b641fb8f008937020c00a803b224640d4881440380aa096c03b43f5807652da1f0c4051db10e1e17d8006868710ec78142d78f2e178a02ec20903c64e9402c805d220506fe0de91f929d106ce2c0933c827725d423b848b15f5025e04483e0812b4cb404b8094826b04d41a141218876423a08cc151029e04840ca818d02324a6400a808904d23edc371917c8243028c08cc15102420104a0684f9023104860a580891f3604ec13441198e4a0abc0df904920d641b408c903905fe04840ce875905ad048602082af0e4a06fc08c906d209240e417f81b3070e0484078906515d6134c9444387855e1ba4044906d20920bfc00a8f5f0a4619c43ff84a120c506ce044804103650b5e57b8f7920cd04660a581fd05560abc00a804105ae0464077814b011201049cb82f507ea0baa16bc0ef00820b5a0dfc14b05560abc02081bf01de0e1c16bd30b012631fc16b86cc870f06fc15780890082100c077814b00820e1c9cb82f51222024c1754387829607f415582af002a010408cc387031a024c63f8119269e330a1c3c14b03fa0aac15780150112010423081b3836606ec91d41bf8e4a0aac1578755037e111460492df070e132c29184f715ee192c71341bf855e06fc24d811d1221126e0448041080756bc37041bf855e1c943aa8aeb055e1c943aa82ab08063fdc85790450ec606fc1b387bf15ce1cd48534403855e1c943aa82ab051a100c7fc868106ce126c3ac893b0f7e2e4a24dc91115ce067439b90a888070abc39287550dd20aac00a808900821ccc0df891112fa2b9c589819d031a0f9c24380f11ebe31cc90f849c837f0abc3ac819d037d0e1e24d8384829705440a5436da08642ac7fa882f2159052e04493590baa0db49768f5f0296010407782af05562aec9ac85d905e60b5c0968089036648ea1b6c14b008203bc15782ab15764d642ec82f305ae0484604859525021ba490d88ed08061c9c01286730a4613dc093955f038a4e2418889e50e6a24a462d8ab085af010404993bf1f360db20a5c595055e4a0437482ab05ae4534292813f02960e1c97984031e1e005404489171dee24440de93e700be45f216bc595055e4a041558089027e052c48b87250e4e1d5416b877125ee1d623b8c911141a3e6c96d876d12850b5e9408385088a4b7c24d8673141a132c03482d68ec74284269907a8eab53cc17c8311000d1c9e6ee904920d241b412a86ef14611c9620186e982a20224020813b0dd2093a390c089008204ec13486e99f361b82366c2eb05e91656044813a88c30e2c23087210d99150e4eb94df12b1100e20188f5022a053c0a8875b04d1100e044931f07eb01f492943b98ed21dc43bb8542837f51d4a1e40898e4e37440f981bf08060ee437483f50e4a007c49d84f70eea0f1c044859527923ea448894350d5233e2392c01f0ede100c1dc86e90e4e1dd43aa83f51ae61f3c0f98dd1078e1c949e4879912221e8a392cc95195e32446538c6d195a136441743f5829e1c9c0ce840307721ba43e787630f320fd46b981e3195e1a0464782b306ce1c923ccc40307721ba43e78dd10e4e329c00f87b728690fd63b18dd1037e1c9c1fa8403077235cc3e781e30e6a1e646488c6f004e4f24159809914b91e6639a879905791d8e20183b90dd22f1a201c1ed080506fe0df81f30ec6007c49d8595995a) (ReplayFast.packedGroup 6 0x7c2518dd11eb90b2635887ba858322b445888a90bea1a1c1b586250d550a663a1874911f50a5e28394588297007c0a542338a0e08ca149c0830896027c1998669084109d6225926684e716ec2cb423589d203d205bc04324e6020c05b809e846713a47ec80211711042e07385cc81db2b3c51982c3132903ae4ea89a512b227642f489c881c7364ca338d93080e0f92070c8c70e460c746c840d9a09246b47948fc9062635dc74340d18b76068407640c389a64eca060c8b111cd02662ff892c8023021c90f8422801b007c03c802d001a17fc0858431036210b48c2801300823b5404c80c103f21f644558011233218cc061914529ea1994a1440c3821610c40d881a12bca407403d8079005a00342ff842d230a004c0208ed5013203040fc87d911561f6c45887d5107e00448cc85bb0532132c1e74011803e06c4006810b0862004414682a11f0a4512008c10b086200340d8842d230a01e4009802d00823b5404c803b002217fc31981f90faa1f743ec87ed101220fc3e088ab0186434407280d109ea04240bd80d9203a01ec19540d98bfe07e43ee87c121a21f6445581ed2bca038406c914481c345148688369008e41e407286a11a2e344c0848a0d073609ac1ad83610c9e2b541a68af50cce19b436a85a681b307cc13a918d16b613bca34945905a614d2068d0d106ca0b94951868b203a4634277946913360684af240c380f200b400685ff021610c40d8842d230a004c0208ed5013207e43ed8827007638943498f6b064e030c886824906ad030e085843100f200b400681b1085a461400980411daa026401d8e2503da18447ea823304ca283204cc1f30bfe0c7c18c8307062646648a290d1221a1a4c6728f6b27520dcc19b901d27020a5c0704079821610c4216918503e606c400685ff01324664060807901863b5401a8319060e0c4c8a290d1221a0294349901d01c2036406891c917023c5a070c693034207b4a3a8ce50c220d9411a82c0818706740758ef280f3042c218800d085a46140608099233206c403c85ff0182030c80e807b01ae038407185951da9038e0f685ff0182030c06b80a30562407401a81f90faa1fb416483651865038683c901d00f607cc2ff81ed0c6606740d08ed5228a0ac401a827329220b740fc90d10faa1a4c3f682c9119e0d947ea833f05ed030e06b801503e6020494d92f702f6064c0cc8ed5191600d401581f901be2faa060c02720f101e6060800d0bfe042c2188e25006207e43ec88ab0faa20fc04c9199085a46140d885bb09ea007c04f80790531030600685ff021610c4712803103f202640d88433033a3b5483c8e250fba1f0410c817b048a1f743d68d171a26571421f800901c2038c2708b9510e2030c06087a4843305ec0024099821610c421691850362003410c8ed5063e0a4c7128099074a05ec0d091450c42491a1d2c79b003e0e921e7c00d063e042c218842d230a06c42ff83ce874b042c21882191daa003414681dd0fb622c40d8842d230a0a4c04c831f0bfe0e941e7c5bb09d2463439294010a5633821d2c1dd0faa027c03c87d9115620fc2ff832b8b760a66319859b0b261cac295864f0656106204cc5ff0c66132c2dd80990b36164c395852b0f360a340ee87d50fb220fc455864f0cca007c24f809f088601e420c40999c4a18cc0cc81a1228a0a8492387d9115653d43328099003e4b9c26581f321ba1c9c80e869d0892434204cc09928510a4e76a918503e6035c00a814302aa08c4a48923b051a05ec881892301be487a10cc10b086206c40ce81f30dc1029604081a1055a029210ac09f2bd6028a0d8c10b086210cc8c840f381ae1652006c10b086210cc8c8810b08623dd40068ed5005f007c08c400d821610c42e0914501fe007c4db901d05320034886830f005e181c079872b03624344236918d0d2213bc36541b18c0e1a4c49c40f38c0e26dc80e804303ca06c41b2836721a208145da8ce5052603cca3a81e1a19e4af20d8d2a309260e92035c58f0b0e510a017c10b086210b48c285c1228a4664399801f001a443418785bb15ee19e4251400d801a0564712400d869a26dc80e807b03c245140218d171a260f3c0178473288e507c7ea822d009241e446782b30fea1fbc3d6800d0fc601ac07080e301ca086410a80c1018606c4309881e88e700bc8a289b7203a0a648cc84730e661124868914523320c744db804303e6055c0a2923b02f630d48c684e91f21112618e80e50d1211222e0c01f0de50b4e2e087490b35042e8bf960f236e10ec8de873d1dce1c540bd81a122aa042c7c382a105a60c643ee87c107b20012085c17b003e00548bf8043136e40a439a91c309ea26dc81486e90c6a16ec8bf873d1dce00dc2fe82310946199432e875523761354073810b0f7a22ac327872b2b5a1cba3aac60709ea1a4422b867a8e6b06848aa817b0e7a3b9c01b85fd1a8a137c18e8733105e30d486d91bb046203ec34e84e9243e1cd238ad17f087646f4b0791b7003e1cf477380a328ea1d5414685bb003e35143b191c309be077418f88d50fba46ec11884a30f8213a432e92410b3603943c887151aae436a3b1c5bb003e468c07687490e86455416983190fba1f0427a85bb1a8a0f6411884a324821974073893f0efe46ec28485288eab3e1c021809f00fe16ec118942d0945))) (q (ReplayFast.packedGroup 6 0x41a4794847501b20f3a1cdc3e107ca0bb428f921b06be1b7c40c839b06d6101a1f2c08d07460f94200839ba4360f84975835f0dbe0c9c00f86ed10320dac28f8525029e47ac2628bff10c211d41cd4407a0d237745ff901287cb4bac1749215011a0e8c30386bf07ca100404483e125d60d7c28f893f029e1314ad6836b078d100604683a307c2486c28f840c87cb1afc30383e1011a0e8c90d92eb06be069428f84c517fe41840a783c7818641247948313078d0f861f092eb0d26007c23d801f011a028a1f0c35f0d2e0ef404683b4879f0d6401a86e4878f4194061905d08ea043479443a78112074448b439ba09241b4834905f20ca0d642fa882b118a0ffc3578ddd029e030a1c8c7231b56231a1c1c305000e0c7474f8d89080a3a92182c303060a0d0a1bcc527123d0dbe0138f35054242aa0a9c08902a622ca08bd0f90c4e122408b4187912249ac0c3436d84b20ac2148c08905210cfe04481d1250d0be62c781d101264d9c962809b067e00aa106c71d04190b7e22582de858355646ca42a98f5641e48558079045a10ec852805d0106296429d825129aa4f9a128c03b02950906199811108cd01e603c8fef019b01e41169249055e03320a5c089003e055468f40cd80f200fc116801f019a052cadc90068473022400f81550286347c0b5923a819b02241168079003e00fc11c80cd02960054192820b093a128c81a921f1166090c08c9103016a02542918b58847750941b740cd819a08b411c933100f200fc00f95b9280623b43b6814b209908e6116942100f108de0a5822d00f2007c30095b91ec5075e00f8e1e838f022495f414b80f205640448079045a19240a581c7046e44dc886803f003e01dc02884312242126c21d9130838f19241168079003e04640a58fc71cea49241578fcd061e387a0a5c22d00f208ec128802302b23f0c1fb8fc0819b056403cc14b019a36d41168079038e075c15484df0086507c2df41d7838e052c03c80cd1b6a08b4021941f0b7e00bc26f8d94838f052c03c80cd1b6a08b412982390086507c2df802f09be39d20a5c0cd0296094c11c8fd482970334712823b1b7501e60668db5045a09040eb81c700f20aa40a58d94855303346da822d0476052c6c141d79b6a08b493f4079848203340138db5045a01e411d8043128a4d640eb941f1b66175c3358431087616fc31a94f51b7a2ca439982c10106528c6df4079848203346da822d1b86010c0eb941f00f210ec2df894526b22ca4399831d1baa175c159925f1562160c5554241811203346da822d04a608e4021927f1f9a3f84102941f128a175c2ec85bf1f4a20bc7dc84371fb601e421d926724be0aa459440cd811236d411682f9254e0334120927f128a010c9ac90ab06f2507c2eb85d906da01e421d843724ce497c85294a70553113c60491c929360bd2120c2f9080a4a9a11ec6912665033626582f9047a250c6da82a9019a137c26a824107060e42154c2f9055208f612a823d1f650e467d3909e87071a4456843418086507a17ccdb5008608b46da8deb1bbe08142eb8ded086e10c46f28de304ea0fdc6f042a982a2250a0a5c14b296909066f782411f6909f61b383010bfe1cdc31a83a7106a20dc3f687db04fa000c0fc427189d2517a10ec25907060812022d07302a23e8c022821d04e1011602282719a424502022d109071e011486582f90cca051e00f9434808b4a0434991fb072201148d086df26ca4a7a022c6931ace4a0465e80450c0e07940a38460843b4a0465e80450c0e0e3c1b8815105521a4c6b391fb0722460c138901b181213cc8c0867d01120dc45658b6705663f3c2968341043e08748bd85ef26aa3fa2138c8dd043a09c2154d0cb22120be433e8af283bf0aa48dc842f2399030e75d8ec7018610dc76040c39d8a030c1cd8d8d1d8e0fdc75e861f07c20f1a061ce6f1d8e3a1c76283f71d7a030c72d81df08621f5475f87ed0fc249342008e7d18d63b021e4c7ed0fc24932061cec71d8a10c475f83f71d7a1004061844b1d8107fe00f89b681873a1c1cd8d8d1d8a0fdc75e802304be3aac00f8401297a4784abd8c131d8217542f0851f0a3a07fc28c84a11d8619ec061845706850f1e2188ebe873710147624365849e23d219fc06f02b50af64e48ad507422c9a140c15929ad09c6140827f1985083eaf588b283e710148e841e3a12e414484d929d1d1d044613884a28113078c1e383c903e6083c08882bd19261f3c19f8c9101120f3c1948bf118da0bf41ab8caf1a4232541b38ad2857b056415e8111841e07cc3be876f01121f3c088836502b219ec1cd82af003e50d42028bc717820c0c5d6439b8efa1dbc33d836a86cb1df43b7801f06ca007c04481110f9e0f3c3be876f07920abc33d818b286a0f941cd8bef061e31c21f2c1e3199e0ca465943a58daa5262107cca9041e078c1e38089079e1f3c6078c87198e0acc1d2420f841e33d21e7c0891a1d0e6e0f182b3078e0e6c5fb8cb1074b0c0c3a0439b83c60f245f18ab306522fca1b9c06f00e600aa1b5c01f2a390da600f863e86cb19eca8e420f9952009c0f183c70f9e331c044820f0222321c15782b314a229521abc4df0ef50cfe0448110865706f40b68954859316ec27a823108a20b2429487030cf60d3a164c4f50b76192c283823108a2143416492ff08a6) (q (ReplayFast.packedGroup 6 0x6fe291852704861b1c00f82430a46149c28e84ed00b606ec0ac81d1028600ec24981bf098a130c260820b0bce0bac212920f200a4ecc29884812b1a4fbc57b41bf803e148c29384ed00b606ec0ac81d1028600ec0e381bf055e14c48898bc906222bd457586ef1c6906fe29181bb003e090c29384ed00b605640e881430076071c146817b003e14c48898139062a2bd45fd86ef09021d0476d80e7238d06ee02d8e1c836349b4ab184c2824b102c12740a78dde1914652405b8486016c2dd851d03a206c42fe85810b7a029c0dd8459024a42f20ddc52303a214740d885fd00b616f4121858100be1a3c2938fed17fe14dc276801f174613bc2e68ffb0436093ca8e900f04d204ca0d8c19300b5029e38a83eb08e605ac394405b8a3a074402d80a7037a114c38a40a78a3a016c16f85c309da149c291824303a2007c05381c90a1e17f402f81a30c2604a424884510baa3fb43368a570a921a3c1d583772542106c57540a780b6170c28e824302d605b405383eb0e5211ca053c4ed0376074402d85c30a3a090c0b5816d0d1e015c0ad852317fe149c0538c570a4614740e884e109da295c0d8835b036f01e451340a780b6170c28e824302d605b434783e908a213b40dd81d100ae056c2918bff0a4e007c00a80a70bde188422493e30363148c28e81d109c213b452b834d04861c12053c05b08a2124427681bb03a2170c28e824302d605b4347805702b6148c27082df0a4e007c2ec92910d120d6c3638a57045206c202dc05b09da14740e8801f014e050c02b8c611826177c0df81c90346116401d81b7055e071a02dc34d03a2171c3b587690a3a2ffc27685270a46090c215801b00be016c0b5816d09c217a43f491f90bce315c2b345e98a4610ac02d851d03a2017c0b684e102d6006c1a685c70ed22ffc276852704860fac2f08fed0acf300c52b8704885714741f683f10bbe06fc2938523048614741f88fed07da05140e89343003e072422c842a814f07442e3876709da1474291815b20124b2409588a3292a177c2f094e9014e152c92f44ed831a06740e8811b022a17a400f8015243e05440a7813f0e9a074428e87550bce007c00a8523022a046c2f484ed0486149c3638151029e04fc2e387690ece152c0cd8119038e3e6c88589ef27061d8c6cd85668ec7007c08c8f9b04cd1d5600f80150a46045408d85e90486149c008875526861b1c215c19f08551d5600f8015022a046c2f4921f02a2053c09f81d10e9b1274127857309e513b62768b390bce00423a0ceed23a23e342ff873d806a4b0239ac7970cf506c63638dfd1f5206c4855472f803e0054039806f067d1c9e00f801508a6015c19f47058e0a2baa38ac05f07d91c165ac8b4f16a22cb44188b1a8e071e1498c46e98d4a44e22dbd21d0dd23c5474843099e760c241a18307000d0c2618485b68de726d40e589648dd3487426884dd21450cae22c85cc8113022419540f5811203d211ac08904690ee604483b88937022424d46e181121b8224cc0890931022e044808a810b022404246e5811245da191c08906451256044849482e702240b940a78112029a36fc08929211b2e044923a8a6f022429b46c381123c7235fc08923e51ace04493d08ad302242b446b181123b5a34ac0890d291aae04492e88d3b022488141b5811206d234bc08924091a3e044911a8d130224359466d8112301a333c089239119660449024831f02240c7464981122a3a31fc0891da118960448fe88b5702242d5462181121b0a309c089280d143e044850e8c0302243a645fd81124eaa2f4c0891ebd173604492ac8b8302249d345bf81121c122d3c089186d15ce0448fb680bf022402f452f811214ba29dc089127d14d60448edc89e7022473b44ef81121f42223c089088d13860448e2e8927022448b447581121a3a239c0891a9511b60448d4888c3022468f445b8112342222bc089177111260448d02887f022465f442d8112322a211c08911b510860448c22881b02243bf41c9811207220cfd3c91f524aec1ec8573033d101e02b869888032bcc3238af687cb0414353834287c30bec1898ea4879f0bec1898e9e878f0c541a142f18726030a111c1c329cd088604480850515079e0f3870b06c2149c00f8aa109460a020f3c70701121aec3c781e704421dfc76b871d141e01e46b0927507350886293801f002a409c35d81e70a3e08842ef82231a66098a111c01f132e128493a89ff1091088600f8527002a409c4cb84a103ce147c00b863b1a66088410988488443098c0f3c0890f1e087c00f81e70ee623e496e41e78112087c3c786bb0d6a0bc428f86bd03ce1dfc76b8a130e3a283c1108223078e01cc1f043c78112007c90c826b02aa053c0a1891725090886007822100aa08144e0839b964a27d2178c08905e23dac38e801b25b9087e1e3836b003e486c00a839b06be1b7c28f8bff0a4e1c2c35d92eb0d260f3c10f845b03ce197c250899726710f86699826a879f0f1c1b5801f24360e6c1af86df0e164bac00a85270f1e0f3c00b81e70cbe128488b43cf803e005447d871d1aee3394009802104163c1c9c343c787360d7c3c786590cf50e6e1cd92eb07ca339400982071aee0f84176923506be0f3c3ca8653078d0f3e1cd92eb07ca3394009820707c20bb46bb80c306be0c9c376836b2092) (ReplayFast.packedGroup 6 0x34740528d110866340401e80f3083633f2079c3ff1a2d00f600f8015014a02dc04585a10b3e03cc68e8d1117961cc411d84331a02020c1fa8f4122460a3467e817b007a15ec5fe888911161e743ef83ed03ba31448f58c26807b16842cf817b031a06542bd842d111220fc43282332bfe00f4686423b81e62f2c0528d1101161374afd40f3814a022c07984d9089208ea079c0a501e62f740528d6f016e10c46a180831e8234c41fb8d6a81e703cc21d8be5087635d4045843b016e0fdc69c815919c60c5c22a8d6500be127225dc43b182903ce05b843b182a03cc5f2449d885e35321b8cd4300be34c2122cbdd08762f92119c08301021272052c08b0466347405281a119d21ccc1b880b709c22ff42dd85a50b42168c2cf8c99004e0914049809b09da2df45ce8b990b0a40c45c5869d09ae487c25d8d0c89db16842cf858716c909162d0859f1532161c54e40a5846602dc2708bfd0b76022c68e85fb0b42029401d80431796309c276859b0e5609143ea87d910ca22ac4418d0d01ea34043198c99004e193c3358d16848b08cc0458c1b048a3262276c23309c22ff40458043184e34742d084e90e4a3432052c23309c22ff468e808b0b4213b42748d0d110621bc43488650fbe214445f923319d2029463b86371a024c0414682af0a63077461344ed846602dc2dd808b1a3a17ec2cd872b003e028c04f828d010602046808c77114a18dc41f88a90fe6193a119c23309c3010429e4233816e1384276864b04662ebc1fc8c00846708cc287c3f707f22f82119c0b70c96022c2d08d390466220c3928865185622fc021923319d6068468244ed89c213b42188bd1080a351a276c4e117ca10146ba44e1816e16ec045859f01ae514c08894110bca1e8224dcc1508623012119c0b70b76022c6008d2f1a72137c11984311a4d09c606b9123093601642278332846716842cf84e90a662e0a05bc08b09c202dc1198d531a0e137c3df83f28467134c68340b79a0e13840458d5b016e30c42768d53046614c42188d3f18ce179ca3a8270846710c469f853324e608cc7b944ed8b4210c43928d3f0cfe0fca05bc4e11ab6022c021850f016e354c27683f30a7b067437040b78a6216842cf84311a7e14cc05b8b648a6305ec0ce81a107e633bc399888d198213a4aa285308a1f0794270808b1ab600bc1f984ed1aa6143c0bd8199032606842168cef0e66223466080fb0b3a14c62188d3e8a1f10c469f801f224513b602195ff10ca10c445f8d3f2466020c67782af247d13866ad8d550876341a25fc15119a5109e0138c9887db16942d194ca80bf141c22583ed16f6109c2e2805e893b31dc31b8d008933345c239c3ff17951156aff868710ca22fc6414449829e2f7220dc50705bd0db61b68bb304aa30e21b6c24b04922f8211dc4d909be303211cca2d05862b22045c08b1afd08a622785cc8117022c6ae8d7b1a4610145f481550286124c2188f411aa1022e69e8d7b07ee348a043c087011506fe0cc8193085a12620ddc713166106c66768666833f19c40f14133801a474202dc01f05b901660dd801f03a2148c28e85c3037e06c4276852704860164363949280b308a412184ed00b606ec00f81d10a4614742e181bf036201642488133033e4f7c09685bb0a4e08e43978fa9229e0abc57586c71f5908e6114824309da016c0dd801f03a2148c28e85c3037e06c402c84910266067c9ef809b02961a6411c805522164b6c3bb944a833f149c291801f02b20d6c363949311b24f9a099c22903760164248801f03a2148c28e85c3037e06c42dd84ed0a4e005404d8093024a40d40cf81590476453c39788f52a4651f4099423b813618fc0c883ab0d66533a0cfc05b00b2149c0dd85c3003e08a424885bb09da148c12181d104760eac15786b3033d08ee27680930136007c00a8f0700b60164293851d0376170c0df8125206a16ec0e881a3229e05ac8eb84670476018c330836d0449049692f85df024908a600f88f900b206ec20d84550452050c3978698845306ec02c8491003e016c114441b803e016c02c8dd7037653142488229aa3a4f9a092d25f1a9e1aaa02cc52300b2007c0dd819102d616ec0df84ed03a249cc28e85c30362149c12186c72926194405ec8b515d5016602c81bb0b7606fc27681d124e6007c24e85230a3a170c0d88527048617342778ffb024a3fb4a49833a80b306ec2dd81bf09da074400f85230a3a170c0d8805b0a4e090c0e1914f092602f4372820300b20abc363949304ca0f7c9f341b189c21a5422a81b0837f06ec2e185bb00b613b428e85270a46090c0e8801f02da19a420d81bf028a0564277849306ee131433682dd055e067c114442b934213247b6873d060e248c003419f8d8e1244215819f016910ae7d4826f0a790dde2a4844f1df506fe0dd84ed0cd2090c1bb85bb0b861474291801f037d106e3b9934517090dde29182430a4e1b1c0dd85bb03a205b4276866902f6007c00a828d0136024c1578f0713421734216802b01be0ddc2648f6d1402102e189873c86ef113c9a282298e6a12720dfc2dd076a50c49ff9309297619b20ddc4ed0a3a149c291824303a2007c00a81bb028605640df858102da19a4925842d0ed21d9c01d84930d3200ac2a581c7097e131415794c70d8e1ff480293b307b2120472e8ba915ed))))) (q (q (q (ReplayFast.packedGroup 6 0x99c62893a119720ca450f405f9a2e03340248c27049a17e40258cd300be2ff407980ef19720bec074944524f103ce01e8bfd09f2012c6698049184e03cc186922d19d103ce01e8bfd09f2010468b80cd0092309c126804b00ca167c93c87d5107e219411980e90a8e32e4133930b00b2285a02fc31301ce134497a404b819a012401e81dd0e0e341c68b8c27014a05446888bfd00363434079886f0fbe012a00dc0a5007a1a442758507052e017c260801b01f24b947f683f083bb03340ee84051ab10776052821903b908ee22984ee8433101406640d780b2027a066c0cd01ae056410c40d78002035c5e28cd901ea335206bc0cd01ae08665e98001179e029412240d7847603340248001007a035c6948c31029e0fcc7f387d510ca0d146a984eb18c6141c14b8c1301f20cac1a440d7800203d4afa823b0092000406680f5185607dc7f383130fba1f0406b84db1a6209c411e40d781ae00ec10c809e8477033402480011a6a35645f08c39014a015c06b803b0c0a56e46b5814f002a07dc1168c1102b200ac26d8cdf01a3037c7b340cd809200045e58cfd184e03440a7815910aa2ff466987df1fce345a024c001007a348402480cd1a2e341c67e8ce919a608ec052830f1a2206041248bcb01a2326442a8027107233ec68e4249807a34846748d070476000467e80a51a220604669830f005e019464c802704920aac63b8d1d0c6a17cc33587370c9e22bc1d44249a58e26d211ecd27086234e2066c0cd080a000469a8d59014a07760ee8d6a819b00040668d351ab203d45f040cd8002033411e8bcf17a62edca6a8bd108622f9211ec0cd1f7e000462a8c5d18d218f42188c58832b07dc05040cd807a06547d180cc832b00046518c9b01ea2efa066c001019a320463d8c8d177618f42188c7c819b00040668d3917ca356c07ac1f7009d033610480cd07920652024c03d00865844a0f9447045a3e8c0248be1177e03d45db8bbb17ca0656402866b05a10126124803d1f46010ca2386071a4216842d181950996092c68b823d15a20f443428d0d01ce12c443787a7102201246238c41189a0c0ca134049807a3e8c021941f045a01243078c99187631da125c195049200f426a8405047a358a0cac195049300bc11d8405182108ee0178bfc832b00f40218fa3288e065468b803d1f46010ca238c51193231dc11e8d151a1a1f9c43695f0832b00042028d351ab231946558c891aea0acc2188ac31a8e112c16f8517066503d601e8043288e3e8c5db8bbf17760f245f2404f81ae005401d804e81a3341c06b8015007608cc027d0351166016439383328097109c6954003803e1652000c04f0096034406b800101ea345c68085f300060fb4628815919a647ac0ca8c268007211c42187df10a2000a0cac24b01ae07dc00a803b00aa053c0158bfd01be0c4cae2817b28e903d600083f70019000600080d18a1e1262000c001009f08ec68e40018096020ca62828d000200f406b912302f616942d180d11a2e17cc0058c9901ea31441f6804f108e31dc3d382ad057627b419380fb1ed503d606b8015007601540a7815923d600ac5fe8cd3184e037c20540d1809600f400084eb08220fdc21d80f48003012c0008d0d07f22f646b284311a8209c421d8d5e800700f42d285a10c6610cc31b84191a2231dc00180d109c226dc6748bfd184e0c641b8819483ef01f403f85cc81eb351c07a8d6a8097341c1fb8d58801708b4004c6b700f10006004803d00022ff427c800a8003012c0048d072be221bc43387c31082000468b80d708e500061f68c510b4a168c68b83ff0c1a2f2c1f1815923d600046698313184d065617281f880970024265800b17fa00f468384d11a220344674819519721a4c0fb85bb01ce16942d1801f0492309c1728371006a07e439e87d502f61e7441f886504660f5c45985cf1796012c1f143718bfe3472172c03d1a0e034467482a11a39092601e86930b46167c30386c90a3e2c1a0fbc03d06320c3c6138ad119a50656004803d1a0e132c0058bfd09a234440688ce901ce0c0c34580e910de20443ef82e506ce31dc68e801f136e309c01a85ff054207e2005c009094a0f6c270800b01d221bc43387df108216942d1801f029e054408c8bcb19a6309c025824905f600c41f185c903ed002e020803d0b42168c2cf8cb923f635dc98583bf27fe01645c840098012133426a83f900162ebc2708bdc8017053c1f98c0d04e2126a004c5a50b42168c1b895f1095612a400580090ba2173c1f183f707f2210c428841917c2053c1f98c0504e206521b8c37107ee5804287437187f20fdc5f083f71ab20fdc433884107da21bc3ef80d718ca47ac0ac80551872337c34c8605045a4f021a2c4d52be108ee1fb8d7481e71344af840e98d1603a41eb40b7a04e14ea052c2c90079022e04f813d0292124a01ec0b70116029400f803d01e608ec68e8d1109ba133c5fe8d0d0232309c1b887d5068a12fa1b8c79d06e210cc680437181e20104a5b893708361d6c67e83ed18a108ee079803d014a02dc04584d909a635bc6af83f908620dc2079c0a501e600f42028d6b01e6077621d8d74832b12ec60640f3803e029404585a10b3e347468887310866340404180f30faa22242bd817b126e027c0518bfd00860a3429840f381162194aff8d0d016e) (q (ReplayFast.packedGroup 6 0x1d242a8834d00221a8400f824300ba05340bf928d081a4f4c95d86cf293238b44698897153616c20a6c6491e4101761d895eb003e005404d80630326066402e8265085a00ac158805f0e86163c2ea85df0bc20a2c9dc82e71f764edc0df90270b7d017603181990326017c3a187490022007c14c805d044e09740b9856902fd018e02f8063279e03be1d8809b0562024c14f928d003e005412181d11f3640d48a781a3067e05b402a880d09464cfa031c3b10022024c14f928d069a017c350801f002a090c47a93d3286a0d841ad92bb031638b436a80ef2c2207ec81a8113067e018c1ed86f511a621f499293e90a323ea44ce8814822700bc8a740ef84ca05040a6914f022502de7b684c906321942035c06b20e610e483b406b886e293a008c3b10022024c035805f003e0054121809b206a02dc158860701de06740de8193053e4a34102872f0946535a0cec1d100be068c2c3858f01e34df492f40b781e218ec32080b682633a2474684311d2d02de00f928d048602da089c72f04c903c61d881d1002239e40d1948301df007c12185e5016f128c85e401180d607441d8805f003e0054121811d022a046c9be80111de6024c0c6829f206a4a340e4921f093e42f2008c1d1002247e40e48093206901ae02f86b50f1e007c00a86bb156e0d3c02f86b50f1e007c00a86bb156e0ec49318243133a4264839843b212a1d0c85e80b724e5017e07780f100be01ac1d88679003e090c3ac80250e160054390939f1d32514c0cf40ef81e2017c03583b10cf22e3c00f8015048650d43ac95af004a3ea438592bb0d4e1c84049939f10c240d4a2990cf08820da4897405f80be067402f81a1003e03bca8e806b04863a6401286710e16128c0f140ef8cf2068402fc06b0eb24b441d7813100be48d4990405f80d6044c02f801f28fe4a34a8e8fad04861cac0bd8671094603ba098c0f10eb20ebc03581130262518c13141318226017c035801f01e251fc94682432a3a3eb4116817b0ce2128c124411380be01ac078801f04861cac0bd81310eb251fc10683af251a1be4a8e81e1200a4fec94b819703221754236826900ca1734054952529ba044a0f0d04b20b63a1444690368263017c03580f10eb24b441d792970bb24c8417a813103c108f6a3f928c846701cc0e3420d8f1e0fba035c151003e08f403583b1075e06841229235041a13f452b82cc841b01ac1d78245246a08340d083b1047a08cc0a880f1003e090c395817b0bb6092c03e9471246d092e91a85b701de249c4b483cd287610d4616424984de3cbc81e8e8f1ce6368c912424584660544122826f00d6068411e801f048619c4251909520e610ec84c424580d60ec411e836a841b01ac0a2863e80d70914040875903260664ad7823302a208342ae8aeb01e20d6c1198151201e05640358265277215cc2b0420d847a007ca1a87590466054451c806b2b5e08f4119820d02a2007c95d8fa90d4e398c1a1831922c10916119815101e2007c1589369164a0b741ad82ef02ed08ce119823d8f2219e4a8d867a8467007c12184a301e2097ca6b80f104be054400f8b4b01c654741d89461063a50d2106c36101e105968e58a63043e0a6c4fa40f180be03c2079c233097903c6079820d02ca1e443c7927f01e218ac5c340f181e603c41d7943a84674c843b64165841a03cc1d7801f032e06840c88165046615cca984233803e083407981a1046603c41d781650cf64a643a892d1004e08f41bd9299170e079c862423d84de0cd47d64165871e01e4a3f87510cf61c6c4ae8a23145e28ac0b28a02846708cca8d80f28467083401380f3075e03c429a823300f24a641378a0c846703cc0cb81910b4d0836078820d003e0866550858d0ca50836079820d043249fc137421981e60ebc91a8233043203c42928a7e8433083410c80f3075e03c4265823d246a09bc10092752ade004c2ec896a847b03cc119c1a10b6d086607891cb041a03cc1d78a7f13ea163c10c836304660cd403c423381e208342c780f3075e472c10c836325a204b4137893506950866a509016841b03c453141ddab8e04b401d86de81e756bc078801f25320b7407981dd0ea616342ae8a6283bb1c5c38e82f502ef28e453140f3a53200940bb8b2501e61e3c10692f281e719e4013855d15ea28345798aeb0c520dbc4d640f1876219e400f80f311ea03c407cc14f29ad03c61d88679003e23d4049925d013603c410285d7084a42f4079c01f07621d6433c92ae81e3007c1d887590cf20ac4a4188f50aba2bcc50690bd069e4d8415440ef9e5e3a3ca32909a819b04b419f40a5a8fa217cad9405f83360a3a025c7950d76007400a8294809301f403f84ee807b07dca62401b8a1a0b7a000c001003633f4000801b043234d200dc0cd003635642028d068037006c02f804b019a0194024803d0b4a029407780f11ad6337c6b1836d0c06133460884f9085e351c22594d504ce28d2078c21900bd03be02f80cd009203ba00dc05f019a012400d80ef880a30e200dc0cd00ca012c00d8947189d006e02f804b019a006c2028cde803700f400d80e989d60a5a00dc05f019a03c407d80e908f21f6c20288271992251c00d83d518c903a618982fb17e9017e02580cd00ca012401e85a3014a345c6138cd31a22093402f8d0d09d6141c14b8947098a) (ReplayFast.packedGroup 6 0x81e103830f1a42418a103c2070d26425410995df0a42348484a82dd094e0df42bb42dda0c6494484c4213802203bc35e90630426060484984d1137d0b460f186070fc90b362748212858b132cab792c307cd0b0636c890313a90aee00f852713390aa6363958d06850a7e188830f0685044e00a811285371e3c3b041e9802a445439693a482f305e40f48a4685330bbc34d82f2852f007c0ed4295862a0e1a147d15d0e624562143d32704d50a161e183c1162909f6292851f256d09d67568eb704ea362c2028eb484eb09d4758827d086209c4757427d9d663ab421d8eb684eb3ab421b8eb684df007c00a85d50bbe0e62133c01f2ac10976542825180b2028a125cd810581092626f9078848b473439991ce84731e1c5a142338e861d242064227a51a088e8a885d2843f213c83d42198472263a109c4c52a32493a101c3dd2a5a10220f4c56d1489071e9d28053038d078658690f681e7018402b80f283bf189413a41dd80a2119a045c041011500c6018941283b7120423e898e839314542298222838f014431f41bf86260f1a0dbc1df058906d68eb84f2833b00740cac03b032906360fb88b2829b42145184137941a26941c98a22822740bc10140f3826e0cca077c01f0133004404c83ad0145026634980112721022647d822680bf04e4ae28eda80bb11441f54017803a00548b2401183a2005c2c7811d125e0044a1d80170b1e017c36085d3003e090c25180170b1e017c36085d301121af40ce805d0022007c1218099133a084a04cc80b0906425a044c05f002e1b042c7805d0022007c2e98aa0802f0174008801f0432004402f801f002e02249b482dd19c902260a681d10022017c00f808101124df4142871d02d60ebc0d1874905ba3dac7fd81dd23da0ce4206408980221e3c10f808d16b614d200bc01100be007c00a93b90112005c14285df0bae18ec210937c802f05340ce80110226022404c84230f2205340e8819d00ba017c00f801502f61d140c8806d0cb61a5c00b927d11da03cc3b69059206e3c9c74290030bfe039439e4099811205340e8819d00ba004402f81130e961d140c8818d01de0264801418d869a05940f380f281df298c25e8099838e0782044d3b9029a0674008808901de50ec4d940898132068402f868d011205340e88011003e02940da81bf02b502660c881a100be02240a681d100ba00440e381db06c65574052805b28b102269dc814d03a2067402e801100be02640c68089038e0d8c0e4874b0e8a06440f0833d036d078634b927c839303bc5928a66838f1bfc02581e6831b017c3488011003e005495882852a5e177c2eb863b26fa130436e8420811305340ce805d002202240599003097a299a044c099029a074402e93212462571c3b487770112094204cc011277247fc0a681d1033a01742d48099031a02cc99095c725b61b9c989418da092414c80181a114ce2bfc82a84bd0a5a4ac4827409980be1c1c00893b9029a07440ce805d00be0d8c9be812d050a02640de818d03b606da0c6c28325da49f204cc17b0d3a18fc0778098829b04fc0c6819b03a2067402e801100be007c00a849322fa15cc0e39369011a4df40a641c7a87601e41cd41bf8076071a04ccb25013206fc7989065214240fc13e8ff0837f2c940f081bf1caa3ca478981c91e49078674b906b208a3fdc0e4c4d106ce29ea0dfc5ff033e3a0c061827d1cf5067e073873c81333ccc84e90a71fe6419c04c9040833b01740ce4141a58e4b148a7872e800300043e240bf80022272036c74b0e8a1032031c19b1649017605f805d06b6018c0c8805f002234cc0e8801f0c3201b413240bf83a2018c0c8805f002234cc02e874b08ea1d1420680bf003e0504132857302e505060e88232817f0d841ad8141025e1bac30e8264806b00d49f88f2a806b00e401a8e8880c7017c0088d33003e0054031818d017e067c22d826a833f063408a81d100fa10fc13540bf82a2018e031936500be004469981d10486068c8a792c502da059c39792c7017e51a41b09327298502fe031914f258a1cbc0e881a302ce017c0b58ce526ca0044699801f048602fc211899d0946272c53094e0817f0744031914f258a1cbc28c896d258e068c0b3805f02d633940b4816d053e0044699801f04860a145929327017e10943c884672a3a03bc1c640bfa6ca0a7c3ab80bf2b020ccc4e593bd071905360e88085050d044e5928a6301df404436693f91ca9018e02f801f0022064c3a1874903a201741ad8d3300c601b60398141038d018e2e0826480bb017401d93d880bb004402f8d33003e004405081f704d5004600f8015048605ec14683b1002201740318113171e098c13580550bca3ddcaf582b101de128c4ce87210056163ca41911d01be483c036830d0e7a296c7d4411380220ec400f814d053e4a3447a406380ba017c00f801500c64a04a10939e80c701745c783b100be007c00a80630e92024c08990350e5e067a031c05d00be007c00a8063252a067e08c939e80c701745c7805f0c0e07441d8801f002a09a403791d7029e050c1d382f9034600ac1dc874303d210343649027037d017602f80630b1e0174568819f0022018c02f87490d6a05fc23a419f80ba06761a0805e80bb018c02e814d803e004402f874904864d7447a405d87620ac402f80630e86))) (q (ReplayFast.packedGroup 6 0x47d209fc05901ee4da45b88009145a018c08d900915e207444b681bd069a05945b78b210daa53dc464881b023a2a1446588c116ba4e3c16c8b9703a61c345b591f4823b4da402c8b2100c607441d581a3070a302416c8591271e04fa08dc01f00b2263c24081d1001228b4031896d02ca2dbc57880f726d205ac5d18b710252086c542839f02360a641c240f780b205945b781d1001228b4031896d16422bc459981ab0239002602c816516de00241aa8af0801308b4004826700b22a1400f898f00d203dc0ac8af1253207ba07bc22d001603da0d7c0150369002600f8059131e1204116805902ca2dbc00f898f0c5a01a4004805902ca004400f80150126026c81a806303a2056c1a68b6f131e1e8437b88d30f6a08640634165803e01644c7917916da12340b28a2d1d9607720b2c1af00c60d840a0816500220de20b2c16d011a018c0e8805902ca0e3c87b8587034505960d78e0100b22d4c00f898f09020f640b29140835f149402c8b530342007c4c78011096612041ec918302cb45e427b413f8a322d7208ec01116e1046e08d864d004e1e0c39583bd00b20744031829d15e2047439f88df11c6238446687b50ff2031c5e68065145a25b49fd94db1641047639583bd00b22bc414e83b500c6009c3c1855116d612cc28c93ff16ba1294369811d0ff6234c15386f509d606fa08ec87d0f6a140c0d781a70191046e00f825c823302a47bd41159e6e094c1238dae81a72bd45468b76817b0a3c8af40a7a86a0002042c31d1d0501f6182830a80c701f4017808500c5025e47a8000810b066c158407d83360214a128097005e018c03e811d00b2024ca2d86390022179c6bc8d670ca202f40f082c501a6075a042c15100c60eac00f808502320ac2042c11d011a0044363806302d601f408a805903a2007c00a827f22fa10fc2b98079147a0d9482d83470ed9018e03e8115023a046c0e8801f002a52d4133813f02a2004416e816b011a2e8c363921f014e018c04286e3087e366ca5f8a31144e073411f40a78d8e099c053816520b50b7616e801107690b7e9ce88ec85bb01f409f81d1088e00440a88267296a0bb4824806302c901c636380a700e2459a14fc8c71b4e0c3442b4261839e264a03ec115003e01f408c875b04c1080602c84f6812f045408e943c80fb007c04b403d803a028c0668043003a19f4a5b8011243208042ec95ad21ba028403e82dd295218fc01e829e85bb3c4416e40cd803a010c050807d002a476447c91d721ba004401394b722f256b406684ef140206849df82ed158d0336066925685bb0bb4745429f88f63eec9b6833704d102be1c980ae82a7007c0a9429b853e14420e3c6bd0535017600f81c68073185c02e4031807200c2137c35b04dd09e601a827885a3244c4e041cd89960732166cac512e10ade17f83171cad0a5618f913884f70d0c00382fd0611096e29185270d8d06b60d68ef91daa133477a41adab86136c7cc410b89ae042a065c321117206b4065889081b7279c06d89e0842f30240e981a106f9084e3238702831b007c0c64207862e0c5473441e596462bcc1a88b7283c712844cb800083bb128c000417d938e535a089cf2b1b3e101479a410f852a3d4a086c0bb08b20d241f841098d224dea07fc65b0cba373498e40f784ce376a074c01f04ce03a41b08dca81d3298407f80f701d103fe00f80f9004e25940e78a87091e099c1ad88a114e503de00f826706b6009c07b80f9069a004437984830b72224c4668a73150e189c4a540f9804e2a1207bc789150d03a60138a8a815f05849cc40a7903a5342026c0c30cc60c4c17e8f3c806f015c0ee4001a9c20564828814f1d1e41cc01b9097007e013481e800121360d5c2018fae800341440a78e8f009a00dc303803f040a4a54000404d829e3a3c01b804d213603dca10404da0e6053c7479097009a00de07c803680eb0104370403799ce41447478f97006d013682884df253a03dc00f81430a4a47ac39d80b2800300047d74037a9ae00dc7979073200e318c0869092806f425c8288f2f20e611e43ed88b10c0a00dc305804d21361bbc05384df0b96191c84c404d9e5e41cc99c80570c3e098c03b8013021a03a48494001a12e40f4000909b06ae41ca000c34d041209a4131800101fe40f419482fd09ea41cc1fb907f04f62b5a000c60701fe096c7d7825f20a208b4265907309aa424c34896131a4a418c8398037212e17dc81e8c9f0652039417e860f06b2208c41488270fc220243e088a700ea085c17081090c5e0134057865502c20d9c0be800110020ada07fc0ff2b7e097c828909704b63ebc81e810f0c0e425419482fd03ca044c0f1846f15ae2b7c290856d15b5078e7d79051207a0ca407282fd18f21b1435686850d222b7c1719093101e27f483987c10aca314a089cfaf20a240f419482fd022641cc01b81e309d6424c34589fd0ac61ee20f1c28327664df41dc831a822711bc35e8ad6821f03fc84d8e730ef503de84b825f20a203fc12d803f01ee043c0f1909b1ce60c5c2928aea821f425482886070d26081ca2786c90022089c0779063061e06044e28af481ef097c07f82d1021e1a4c303825b24360bcc01080f7003e24e42e68743022614ea087c6ed04b6425c12f9051213617d418b82cd2126039c26b86af11861f048398037021d) (q (ReplayFast.packedGroup 6 0x13e029804f2289014e8b4915b086e4512027d169001a10ec8b1864b04e2231a015c107003a005433e80bd02224a3406895ad009e01cc037800f0b2e05d405c802b045232d2027c0f50cf9003e33e800f033a024c02780a900b9003e0e8800f02d610b434c400f8d6e02f4068865d01ae007410581d100c6004434c800f00a6015c21682df037a0bbc2eb8c79046e4c1c0d38a0c820f01cc33e801d02860554365805d828602f4068872f00ba113c50040a9803a02f4068865d1bae22cc9ae8781251a500c33e84690b2a00ec06b801500ca154421e8271206a0dcc39780a9020e13d408c8861219e052c7188275063a06ca0a5d00507a6499208ccaf1023225ca083d4c3269a14a2068c3330cf9017606b80bd003a0054032803b0b2a065402e814b0cfa0ccc08880f52b5a4a342338037202a050405482af01a214a40839213200a155c9fd414b807656e403b824500a2090202ec01d0076019415b95b900ee1adc122805d08d20ccc088814b02da06f413d8079146205e49a08a2d12ba3dec0558a02856f19f4199844f02861cba068c01d02220ccc6eb803b1eee132c00a80370d3200ac11684c901a23db206bd38d017b007406b4097812e02f2122c03b2b72017a060d245048a1f6c2e880c084b300fcadc41a984b206a2159d06927fa417a083c519020d0ab62f591a5080a336a150c5bb26110a7600f869d014509f63b485090cd909161508733053906d6105827c836744ec88884312249047e1d6811e83370e8c0b582ec822b191c5bb40a7822a4f9204bd1d50489008e01194c106c9011633e8045012e45047b78001003e029c76783192869029e02281b3012e57ac00f81b4812f01147b79187012e017c15980a703364c0c8658307056d066e0d982ad20363dbc8c285f3045a00040138fcf04ca0f243ea94cd031a066c76740a7803e029a159c0451ede000404b801f221209aca1a8313058901160d98045055e4502022c0970002007ca1a866f008a442412c8fcf05963b3c18e91891f46406c1598aca859701140a89108808b0c441879189008a3b3a04bc01f012d0b160a78ece80eb018c03a42b782a23b3a0d9d1870002461433e81b2855311c49bb42a7957239ac59a42a599fe3d5a0fcc31305f63a9a018c03103f10a8e8138420853b17fc625428f934a0b0c4ac428b8022164a13fd1fd1c8909ee9b284228043007c9d2401380260084137c01f013d09b671b8e3d1bb109761d6936284a7409c036425180c64af2124c03b00ba01da11fc0632615087e8f882ca843b37f43918d9109be137466d87231c46364210dc8451bd1085e39582a880531e3c0144213a4ce04820dec1bd26a507c600f825083df07bc6f98df683df0fe420290d6800b136c00241db8ce2029a090c1210ce9035e01d81f701ad0486090821e8273129452140cb8ae2032a050c5251461017e00f8e1d03ee00ec05090070017002c70e801f0cfa01bc47a400b803e387401d81f7013e00440bd859500160054015815900b2037c88981db1db6017c157867d22de2f24187840080bf04e41dd8edb0626017a0e6c5e705d20a2a0dac063263d06ce3358027150d036e22e80da83530874007863081fb0e8407e410f9ea6043ca4541a7861209ec18a82b682cb4f1c4a941498396084a09fd11d227e455c214914682130424008811a827b018c0e881a2823728cc2b6811b1459047600f895e82370164084c109007244a44d38579147d042601c8523136100e601c811b145900e601c85750a46289a01cc11b1356149c518811d134e156c4d4811b135615441ec801f13461a9c1cb851d0f264cac38d813d154a07c438f81090cda00e4391413d8f264cac3b2841d01de01d469093450da21cd4715411d8236148c4d5411b8ade269207ec7870c364ed207bc34d018b018c9cf4081a15a092474a404d803e052409e86a8801301645788009003e06540404009802202040ac80f700b20024516808100de007c00a94730076475c0318093206a031407e8b7102ca2dbc08d8b2124ca06ac13a8b3306060eac1c486fb253e013208dd02325b648c40d48fbf0a5213ac44240f780b20024516808100de007c00a94730076475c0318093206a031407e81650f42001c27586c6818b01645b88081001228b400f80150076024c81a872f131e1204037947323ae05945b7806305b203ec062835b04de0b9c59990f701ee046cb04840f0a5206cc25a837700024ef49e9411ba7c2153c0d0929303fa218207bc71316ca2dac9039258818b020402c8009145a007c00a803b012640d439780a9131e1204032816516de2c8493286d529ee234c46487b5103603140d38330810301640048a2d02ca2dbc00f806303a200544b68b210daa03dc040811b150a026c15682ab1e0e00441a68b7115e206aca7b8b33119205ac40d81a3252628e416c826504120cba08dc01100b2046c57880590a322d745b880f702ca2dbc0e88009145a018c4b68b210daa0d44a7b8b71073e2dbc1a8826d1192232c40d87f727d60a8c10481ed04c9046e02c80f704da07440048a2d00c625b40b28af116de2dc45a98b210e72232c3fb8af1073e193415240f780b205945b781d1001228b4031896d16421b5408d81bd20120d3457880f726d22dc4a7b88c91196206c460811d150a04fc28c8b53042e2dc45b285530e22) (ReplayFast.packedGroup 6 0x26c04982130c7e02ec22782c501be0564008817b04ca08aca31891d085502a633e808980da1a041b08089006a00441d5806d06b6029e15382dd028e08a40d5818a811301b401a805901d101b60368035032219f41a680591ec608ec068406d806a012602c80b8806b1e6c15780491256054c0188265011600d4116828d00424f9ca6b817d02263cfca208bff128e07d4193833d066a13fc3ea880910ca022403682c911d202a49c485170f95022604781c504f23c6c256903e8093054c3cd8049075a0074018808b055e0084132808900be36a40719303028e0c1c06e408984ca13dc3c9814728e22c5c3a288fb02e60d740bf4077890211fc0ce4049807e00ec018808b0f360abc024807700260224132804728aa2ffc0758146811309940238bff019e051a040c4151692011203bc03f007600c43cd82af046e0edc03b875d04ca074c3e58417055901de1db803f007600c43cd82af046e004c010826506ea087c3084049807e00ec018879b055e08dc009802106b614741db846304ca01243af821f05e501260e987cb050e0ab2023d17905ad00fe024826e806300c401f815301161e6c15780810422022403b8047169636a418f80e2808f178c00e804680ef02240188081007e01dc023867d1c41011e2a8864b0bc616ec9b791791462011c10c4089807e0844040815301161e6c1578d911b4e1c8c18f8a0c8103022c3cd82af02a600c41258079007e08442ee94c11b4e0c7c0eb4077803a3882018c15327ce00c401f85510502192c2dd85e3003a45e49b78a31008e28b2018c79b055e00c40a9811280631e6c157808b02a600fc108803125060934040403182a600c4126828100ee003405340778c964f9a018cda30f360a346f68d871bbe4d2c6f78031086e10c43ea80011bc621942dd85e3046a00746f3859701ce12ba023c6d90b6a28cc4d28187144500fe01f80770116054c3cd82af076e00740ab81450926022405380470876086a044c0890f264464506803909ee3baa044d2d10ea21c6c32c8681024100fe03b808b02a61e6c157823700260eb4044803f036e1474a1884c314ae036c10d8a26836f059410d8a27147a37f47268405232900fe0ab81450926149c28f87010e1245e4a18834f266a19640db401f803e00fa00ac01504a5008e00f802285470054151428f803e0a3a153c01f054d0bfe00a837284c3007c13040f7802a03da17cc01506a5078e00f81e28583007c16041e9803e07a2045c01f01150bd600a94728277007c09d4219803e0862062c0150189083e00f820e81db007c0764293803e0a4a178c015083d0bb600a83b885d3007c2a142e7803e3f72172c01f0a810b8e00f8ec885c3005488a42cd803e0b3216fc01f0d950b7600f93c885b3005423242d1803e22ca165c01f133d0b1600a921e856f007c33842b3803e1afa152c01f10250a6e00f92ee84fb0054934427b803e19ca138c01f07bd096600a85aa8493007c9b54245803e26ba120c01f11ad08f600a8ab6846f007caf2418b803e062a118c01f1f5108a600f92ba844f00548174215802a4222109c0152069082e00f8972840b007c4bc41f9803e25720f7c01f1305077600f898083b700542f741bd803e255a0dac01f12dd06ce00f8986835f007c4c4419f803e26420cec01f12f5065600f897e82f3007c4ac415d803e256a0aac01f1315050600f898e826b007c4c9411d803e127a08dc01f1329028e00f898c8113007c0518925011601dc1d68153055e148c044821b05a212e2044c4fd023a283408d8b17092e0ab420d80ac80ef007c0a980a3274a1c1c03b83ad0d8e247427585190a464ffc3e583f1055901de00f8707011651d49d28ce500ee1b1c00e87450e9623d4044807924fa1ddc13e80a5144d03ae6d38d91060e046203bc01f076e007447a8076815300549ff8265076e1c6c3a58aa50d821ae447d8c20802b007c00a409f9ea207e4152409da7aa1532037c01f007607dc04f800f00b202a201fc5431f520a9c08282f0804b007c0ca80eb003e0274a14805f055e009400f81f701d60274a14806f028605540ac814f007e22cc02c872f035e076c2208459008a20f409f830f0d3d03ae01280b382b200aa04ec01f032a007c0fb802502b2053c01f82af0282027a03bc5230151014600f81f7013900967df8079007e08142ec942102aa007c230815d04160c940ac814f1f7e009402882f311ea003c05e93310512283451680eb14620a6c3c586f080a330f447a4025807e08142ec942100ee01440aa801f04b2050c0ac8fbf02f202cc09a88ed178606c401284c7056505e600f825911e502ce01f82050bb250840a7801f0eda14940da900f016505d620380730282052e00f821481cb2ffc1314099809e384c70c80991c2a38341fb84311c1e192c70840999c1a10ec70c401d8cfa179400e95d70461007600e8950800b3db42648031033e1cf43ee90cd01ca1f0400290e6803b00748bc8791044e4a347c5865d02fe084a00ec23d003a00449d2817502f202648bc814a82f3092400e8011274a093c0bac791047a1d14044414ba80649f208cc1ef21a243241ff8df0822300347274107825a003c12840f58a4602e600f80a9933a077202ec01f055e028a02bc2af003e028c00f82af007a54740d080570106048202bc2af003e4d22029c1a10319)))) (q (q (ReplayFast.packedGroup 6 0x14401b8fc502b22d2c05094d680a3080401bc0050342051401b805901a2001434e84530cf900de002801d02b2018c7e2839101c22bda002c05900b600d409e801d02ce05b4038805105ea001402a94c1118e0784156400580b600d409e8063229e01c405f81d100b20d7c00e8051013603440b380cd0cba0bd414692c50162119c01b83e901e614a40698221000a1764285400581a64b148a7817b03623a748d781db068217c405b800481a7179c63c91ae8163016c01a813d00c6453c03880bf00b20074028809b01a2059c0668169089602c2066c65d02ce2ad416c92b5298240b48fc40bfa2f201c41b140b182b20be2038c035027a05b40b38063003a4b148a7805b069a01641ad83610e5e014417a867d26be1e04038846900c604f40b382ef02da01640048b0d0b62450c156889301a60e0c07988cd0d420e949e68b1c80e311a41428af50aee450c156938921ee51040798af70b6202c456c888f163206ec15a80be80b7018c0e8816b006a068a028c051071e066c09e4051806a05640278dcf009b009c13381a500a20d841b582d7251a039c066805b009a1e6c09e803d03360994038851914c62ffca4b404d80a2018c026405b80a205443cd8051028a0334073805104ce0dac0d2928d06b63f141338027007a0a7402d826524860a640bb40e7806a0142066c15900a101ce27b805e80a3099c1b58051001e0334135405184ce039c135807300a1039e066836a81b70f6402240b1896e3f7a050c14705ba1a94114409da76607946c88119035a0bf4a1c406788a60432020c10f078a010411f403984c60094134402381be008c1b180390146075c033807929820cd403c862d0d6e013c04e811880cf037c011868106c604b40eb94030072019c1a594c10d6e0464463809d82a20c0c6c84067813a028c0eb826700721a0400e8a330d4a56b403380250556070495593bf0bd9019e04e80a303ae099c06f803900461a0400e8a330d4a019c14480ab06c619f4234834d056257ac30481cd047a1e5c10c81cf2a4a45d442c8065134a28a40e0872301364aac07988dc813b099c06f803900461a0400e8a3303ae19947918c790d8e0ac4a2d837f013a1cd410c80e901410276340867d2b5a1dac9a2809d1456036c02c80b11349036e9af86808163019c340867d08d2575c72f8a248147037c0a681348047036c03380a3058600e41638a2f003a28cc01180b10721036e03380a305860b1c51780df146202ac03280bd2a4a0862058c06701460b0c01c82c7145e02c400e8a3301be008c1278e33118e089439b8fed09ea0ab2058c06701460b0c1638a2f003a019c05182c3058e28bca01803901be28cc06d80250162008c1c840db8072019c05182c3058e28bc5198a0d01be28c405580db0432575c05e91e1053d036ea01952500ca036c4768ba12982231a058c91d1e4651ba051c0df026a07e412080a30e5600e40eb835501623d34278800f04f502c603c94c11f7e215a051c1f90482007408d4067836a280c03c806701be05343c586810cfa11a4a6085af140600e49af80690c5a1e449f680ed112615b4425954715861adc1c884f51c95019e3408a0301be08640a680670e6a4b3c07f80690c5a0442033c079140500e60eb803901621a0413380a301be0b0c09a801101da0eac0ee81ab00ce0652058c26701460eac008868101be06d40a680ed157206ac0338ab281471a0400e803901460b0c4dc803901460b0c06f8acd00720d5405182c30d0203b4352878322ea0864aeb851d15820b3403484770c5a0f7450293cc814706d413380e701460eb408d40a381be1a0401c813501d60e3c1db81dd02c2028c138889b0432575c28e81b3048a0b9c32b80b108d618b410140a383ba1464291824504324a340c282230b06028a073c0df026a03ac07387830d4a00e41aa8681048a4f34469887d10c645d410c95d70366195c23584e281cf00e407583550a3a039a075c28f037900e63408039134a037c008826707562a04033c035020d00e6340838f007203ac124821901be28c403386a50bca28ca033c519145203e406f8a310da61e2c0fc8a03121a4b5c9f682d511262244512887b24d61974946856f21fe1bc4519939502be019c1ff81630e1e040428040f981be28c43c581f927da2244935818881d7148c01cc68102f6037c518826704e21a9c08280eb2bae03e41d68a2302c200e413882e709ce0a2443a87cd030503e613880df1466085c0ec8041056503ae138810501be28c4353817b071e099c10c878b113615ac969816302c2224c5118a2b10e60eb409c84e481d3037c518834d01cf45d410c40dfa2f21a0206ec11d00bd036e03289a503f2073c2d7848b00c6074495e95c7025e342c449887b03d60ffc06d8a2f014245e498d40db83f2033e62d8a028143269451780a1069a041c292876c814307e43c3851914524fb444988cd141a467c05040bba4be49cc2ef85d726fa35e417682a281531e6c01a820e803f007c0a3408989ee4cd4022806d82661014136405786023a7a01ac03500b202240368035002206440d08197271a02a4ad680d100ae12541b18ffb0432113c22982ad0a9a2c3202bc03500da02249c680a908d2009c008838f069a015c53194c901f22a2c9a3959e80af0d6c036803501124e34054805701a2009c0d080630756) (q (ReplayFast.packedGroup 6 0xe019802f14da000c01940a58b5a0c4c7b14033816600ca030c037015100ce00e867d00660184052803527ce3c3c32585bb006e52ba052c03300c200dc0198061006a003600e800d0372023c9c48f0f03021cdc4ed407184d6031401e406184d600f4062805b84d600f4157804305560074ad6826f019201fc1c589111d1500ce8bc817f05ae0074019805b00c2375c03882ad006e00d41378043292e12e2038c035118e38cc33284cb003a3f1439180e1006e09bc01680430182369a030c05b006e56b400e867d22f20b5c0bf867b0066016c026844b00c2010c7bf826480c300d4137807f23ee244483789f322a5016e33e803322f205fc16b801d2b5a09a4135803d03fe010c0fe805b0896510430f868300e6076c7918b4105d602b40f480930b2d016e1358043007a215c6eb80f704dd00ce8bc82d701a1006e0ec80a4801b19f400d8033069a01541b0835b001a007401a9345009e1cd4093827b0a7e52c415e401b80360564019401b80b638cc33e844b003603443cb81de80b738cc8e08033232e10bc01a867d23be0b242708f61001100ce0158269017a44dc727801d232e38cc019807100c2187c1f88947114619f4aeb850d00b6476ca6a91c1085e477c34e82c909c2165c8f18eff0a560c5c08540bd805609a400680cb10ae02f413581fb01ee0322065d4d50cf90326041826e817b00f43cd800f04d5021e00c805905a1020605780c920960204907910d1e9e091c887866b010219f4517804500be547c07280870a1a4cd436187fc81033d3c886910f0cd6032c0668081017a0cca066cba7004e4434123814f04ea53343eb879f0896113c882860d0c5e1bb40c68143001e1cbc31540cb9402178c007818c8193009405740c7863e09d2057ce0b015e37fc21884371c063814a6a8856815f093c6ff843b086e381c2f18e04814b04b403a815a80e7197c32140638a46018a004c05d15e6082c243800900ba149c052406380ba0292004caf500ba2bcc1058aa9028e02ac33b88bb0f6a00244dd81cb01910176031805d008e008a031c05d00b226ec063867c80bb018c4dd8af1003a2bdc14d820b0196298c33e805d00e6082c2b780af1241002600485af00c5031e0638af30416072c2348aa901564dd40648af70f6a22ec33b802915e9031e10581cb08d2007457b80c709222ba415487af0f62216c440926b08260cb457082bf08220a82063c01d15ee082c57893b5015f02ac554405d89ee1994578846915e6007457b922115c245e400e8af104722bdc0bd802104162aa401180ab11fa4d7c032805d04d60994143803506b608ac48e839080bb01740fd91f704dd018e03181d105c62bc4105829b00e601542dc80af11260194034887b02b6571c5068123025e04ac0948ad515da1b5c28283f905ea011427b803d04d502be02a8af100e60a6c171820b014a003c2dc88950f66031c062804c814b051c05c407384161e2c3c38af500522bda025c2b1008609ba014c527090200a42928b5307b2011400e84f6805301cc00b848b019a00a41d6856f0a4a2cb400b838f163d00a6014804b0916033400882c1002a1e3c1d985510b6622543d98525014a289a014c48b00e600441608029002a02bc2b585b3112249ac94780d7023e0132057c0730bca0134057852516a902be00b83ad071e1e3406c80af038e30bc59640d98f1a005c1c793d68097179402540cd80e600441608029002e0e3c066404b891601cc00882c10052005c1c7804b0a4a2d54066c56b020a16ccaa488908097005402595cb112249ac0398029002e0e3c00a85510f52033406b811f0a4a543453f40d7802e0e3c292950d165903362a895cb112249ac0398017071e0332057c52516a101ce008807302f2122c2f28525139e13dc06d40a580d2031a039c01113a900a6008802913761e3c00a828d00220ecc2a88017071e01cc00e8af280e72bc43d4820a805300a45318011002a1e3c03989c3015e02942a887510e362c2c2af8525160102be23482b7244604ea052c01100e6270c00b83ad15ca058450b820500d2037c1c787c880e7005c1d6838f002a1cac27d80732baa1544105829b163e2b82039c71b15de15640b1820b05362662014c0150052012e1b0820c8053012c01480170e8e180414886dd00722ffc039404b802a0d8430a40298f1e4d7a00bc02906c2005a014c0150051005e29380df002a4bccad680b8802b029400b870704d6037c37e804b01ba1e3c0578757002a149c0f140af814a005c383826b1382037c00887450e3a04dc06c8a0c814b348406e878f0eae1c7469080dd005e012c05786bd0022147c509801f0149005e06b80170a761c6438e86fd0d62079c01295aa802f1aec35a801681bb1ad435d80e7002f005c1138527238a0372073c7430a7502be057853b0d7a1ad435d801716aa2b0c073852716a60ae40d740e78d7a00444e740af8d7a02bc57540cd82c25022057c6bd0022149c0578833112e1c6cad68b5516a606bc9d8928a815f1c6c38e870d0d7a0044a078b2d16a202bc92c8915163502be057939b13b902fe0e88059263501c603880d08163132c10b408b80c6022a04dc17f004501c605e83fa80b7070c0e44055802201460288159006e016402a84f7008a125c21d81f304fd015602c933480a301441b080df0502014401b834e80a3) (ReplayFast.packedGroup 6 0x449b187930eae1c6400b401384861e6a008c03504860044001801f00ea1e4c28e81d90a4e148c00d92c92012004c3a280ef08ae184c01b844d00e2280201bc7930a3a006c29385230645004e03a801b0f2614742938523083a004c19d801b0f261474293812480271d445098a568007148c03a80130086090c1ec8041008a038c2408003020a00da020c3d908fe0112009c52700861e4c121932b0afe004c8f3879b000e01ac23f804100da30fc3a98af50e32189c92f813280831e6c00380350e9e0104575406d80d611fc02280bb00d9010e121801183b2050c24982d0801b00cc006813500222ddc5b7826116f2225445b851b159900460068b6f026a00cc00889d905722b32006c00d166e00cc09a805913b205245bb857f0012148c5ab8575020a01d40218e92801b010c006857f04ba009c544400d80660454006406f9cce0c5c7cf404b8c521ba2013c28d03e2009c018402185fa0c3c1898f2901de3c92000c0150a52008404d80008043008422f850d04650086007805f0e921d3c0258583002a0a0c03780210465000614b80008043498c01088fe809720343a7801500e64df42c7804b002a01cc9be858f0f3501ce03980770d820a2a03bc073001e1d0c3a4828b0d7209f429782f08097020c02540738afe162400a80f08007000c03b407180060272037c00301a901ae0018b5480c7000c517406180063e0202ec00302dd016e001834e80a3000ca80404980060b92023c0030c55010e0018228807f000ca29403d8006067a01bc00302b900ce0018b72805f000c5b6402b80062d7a00fc003082900660018b74802f56ac003c019002e148c00184f7000e004415780430556008428980c9027e0044001814705d20e4c1534007800e149400b4007803e001c00b82af00560d6c01285190c4500ae017801f055e001c12f8099009e00ac0fe82ab0006028405383cb080a4522017c003005e007c01582ab00860abc019864703ca2b1c87e8083019214e49df80a68067000c1b49100805f000c16e802a803f00ac0178003028e007c16e402f8066005c15582af005e30240b59393006e162ca404037804a000c044403380060a94015402d800613da015c043005a032409080310b7600aa016c017055e000c01780b90b1614840ea86690242497c28b80d28057000c006801700860abc00090bd019210dc03584392512162c2c2819305960adc9c98647072a00b200fc395054d001e0118007001a005c1558043055e00bc00f8e89026210ec21b80331d25007e1a08007001a005c15582af0056007c83e8043086210dc8488033806e000200fc043000e007c01982af0556005c015803d0126020c015803f0b2e16ec85e403f80063fac838807b001a18d4295857d181242f408e84430832214c4589233246a41d2019c003000e005c01580330086005c003802b001a10dc000803d012609ca01ec00304de162c05c4037810614e406493bf0b0a0664a5c925f031e1a742f3821505ed00ce2be80b880570094006802b08761512015d0771bbe41e4084807904aa06a4825401f80060034157905d086e00042f181710019001e1a082af005e007c185807d010a001a00fc003005e0abc15583410206005c29290c4803b000c07a40178556010c157802f003a006400b8093283e004468d84452bbe1a4400f82eb00060b741538231028e062c1ca82db018642ec26a90c0803f0d843634017803200741558043055e00bc137802b0066005c001801e8067346c13b89108057010c064801d0c0e0aac157813f0ca216ec01540198006006405c402d80062cec59f81ef090a1e1c49080ab157900ae001859b0b260b4c3a1811d00260084170807328b21a44113825880330abc021802f004a535c9f385bb0526048200bc0170c0e006200ec02f003a00cc0ec802b2ade403c05a85bd0a3a14dc01283fc80570abc016801d0556010c01b802b01920482015c043005500de01982af005a007402180910192503c7454033803a00c600180b8805b000c00e8048805703242cc912d1d15007600e802b005e000c174823104520f940a3401d800600ac15582af005e005c00e85991812007a015c043012600ac06f821306c20094128402b802200bc0128051017d00761578759005e0074ab7809516b1007600e8003055e1d6416e834f012d007600182ba80334a94364400f8006178a006c00d037242aa006c15900dd00160df82071f41000e0018005007600641378005006e003a002c02b001a000c33e917906c6055c0a28151000a199401882df005a010c00e87970b76124428e83811c66369c463821d0e460384060401d801a055c0a2802b05be010c001803122f20544002801d007a00cc263853f04f618b40348d6900c500f60b2859b0a520ab48a1850714ae2f7a015c0370019001600e91790d8e003400183411f8a148c2758005005600c4019c0231e1d00ae2638911024e086c9ff93ca801b000c12794c127ce008c001c003001a003c0384003800600ac157803c80570034015826a80070034001826b0076052a001c025008600f4155800d000645e400e95ad04de016c03f82d7071605942cd8911228500360068043006e00fa006c0370006018400e8021001a166c39a804702f9003633e800300c2022c01a9179003a003416b80d102ca0ab422580b700b9))) (q (ReplayFast.packedGroup 5 0x13f4035866b0021005600d802c8017002c0ac8009003e3eb400c8021002600743634013801a0d8428f801300722ffc01a802510ad004e01e80090072009403a85250a3e2ffc0098037002a346a01ec51f01ca0102005c00b022500ee0058e62806b002c69640338016369a017c00b1b5100ae00594ea8053002c7b640238016399200fc00b1ca90066793800b80ea008c0f6800b04d6002400c8035003e07b40a88c44803300d40458009003e0064202801f0016026418c83011b11007e03a801f0047008c004802900163c3c18c808e803f01d40f6800b0012007c01482652606525a00fc02900ea002c004801f015e09d418c90f5080a013a014c075006a002400581ed04d6008c04783132abd002e03a81590012002c00f81ed04ea0c644ef8e3121f6003c0ba400b82b201d4005800903da027c019802b0cd600a40f6800907b201140174029801201941e78080801701d401e80ef0076013401486c70a46008c01c802d1efe002a014c03d0d264ea40f680290083016c02f403b807607b4020822f01ca14740184041814a002201ec00900ca07b40df800504ea020421d831f00a644d2019c00903da400c17d83131d0500660f68018805f0a5c0168bec803f0c3400f402b83da0f8485a40298a3e17340338c128033006418c8e088033015c061401180823d5414a8274801b003406f802a801b00440148019001200341aa803300a200bc24680690086082412b8e490fd500ce00c80110066123c03040338032073c0048029001a0d540238a8300560b3c16690b10a32224ca52806a80570044018400d8032004401480a316de00cc0068b6900d2155445e4019826a011c004802906aa004400c8055009100660148355007a00440a08489058205e408b8a832366055428c8270802300a40018019002201642918069023606bc0bc8527026a002400d8355020a012c0a880b08023149c0438075008e000c02c852300561b1c008402b808e006400181af139e2d642468e430b7615e472540198a4e000c00c852300d6018c01e802900d200cc02387830d46551c42688d1280a14740154063890200f2022c52300d5010e03c802980521bb40fc8063008e010c5198003019e28b2021c04303f2018c24680290dda011c08486471b61010e0fc8063091a00a437680470c8e00b48e84029946207e40148a33008601144d280a3001203f40fc404583f200a45198063091e02340048a230a4a1b6c51340439462149c5164041837e01ba01bcd9110ae0bf408c401f8626030a002c0051eae031c89d401b8006096a00bc1a70011004e7ca8d908023365471284df1ca1000e00185bb0026) (q (ReplayFast.packedGroup 2 0x2c082800c800300041de400d80020172005c0011369001e000839c800b000402680308003003403a8007000200140ac802e800300e400580050056004c02f80e51e7e251c28c851d00d600ec01180010d8d001600282650066003ca6a8028800b05641358009001607dc01f82ff002a001400b80fb0076) (ReplayFast.packedGroup 1 0x9000a01640018001000e013c004800500b2000c003800100ea009c29385230186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39187 : (runProg 6 (evenMask 217) (s39187,get4 s39187 0) p39187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z7423,(R u1 Z3 1)⟩,⟨(R Z911 u90 90),(R (R Z5208 u87 87) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1830 36),Z6135,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2549 49),Z6820,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R Z7535 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1058,(R (R Z5367 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6323,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7080 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z465,Z4168,(R Z7641 u118 118),Z465⟩,⟨Z1293,(R Z5568 u90 90),Z1293,Z1293⟩,⟨(R Z2210 u44 44),(R Z6539 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),(R Z7171 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z690,(R (R Z4838 u32 32) u96 96),(R Z7748 u98 98),Z690⟩,⟨Z1492,Z5840,Z1492,Z1492⟩,⟨Z2378,Z6731,Z2378,Z2378⟩,⟨Z3264,Z7264,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7452 u98 98),(R u65 Z28 65)⟩,⟨Z953,Z5243,Z953,Z953⟩,⟨(R Z1919 u102 102),Z6186,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2645 u116 116),(R Z6841 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3773,(R (R Z7555 u88 88) u118 118),(R (R u70 Z296 70) u102 102)⟩,⟨Z1094,Z5416,Z1094,Z1094⟩,⟨(R Z2081 u100 100),(R Z6374 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2965,Z7098,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7664 u116 116),(R Z510 u90 90)⟩,⟨Z1310,(R (R Z5604 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u108 Z2280 108),(R Z6566 u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3163 127),(R Z7200 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4902,(R Z7779 u116 116),(R u70 Z717 70)⟩,⟨Z1519,Z5870,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6751,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R Z7292 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3644,(R Z7497 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,Z5299,Z980,Z980⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6235,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u113 Z2745 113),Z6865,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z359,Z3847,Z7582,Z359⟩,⟨Z1186,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1186,Z1186⟩,⟨Z2130,Z6423,Z2130,Z2130⟩,⟨Z3008,Z7121,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4542 u32 32) u96 96),(R Z7690 u98 98),(R u76 Z599 76)⟩,⟨Z1382,(R (R Z5725 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2339,Z6607,Z2339,Z2339⟩,⟨Z3203,Z7218,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R Z5110 u90 90),(R (R Z7815 u116 116) u118 118),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5978,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2494,Z6775,Z2494,Z2494⟩,⟨Z3418,(R Z7333 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7514 u88 88),(R u65 Z130 65)⟩,⟨(R Z1017 u88 88),(R Z5328 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2025,Z6278,Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z7046,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R Z7615 u116 116),(R u1 Z408 1)⟩,⟨Z1256,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1256,Z1256⟩,⟨(R Z2157 u44 44),(R Z6486 u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3056 127),Z7144,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4781,Z7722,(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),(R (R Z5741 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2356 38),(R Z6662 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),Z7241,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5177,(R Z7850 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1772 36),(R Z6019 u116 116),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2531 113),(R Z6797 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z7395 u116 116) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7433,(R u1 Z9 1)⟩,⟨Z917,(R Z5222 u90 90),Z917,Z917⟩,⟨(R (R u36 Z1839 36) u44 44),Z6146,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6826 u116 116),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R Z7539 u88 88),(R u65 Z237 65)⟩,⟨Z1074,(R (R Z5371 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u36 Z2047 36),(R Z6339 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2921 49),(R (R Z7085 u88 88) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4198 u90 90),(R Z7645 u98 98),(R Z480 u12 12)⟩,⟨Z1297,(R Z5574 u90 90),Z1297,Z1297⟩,⟨(R u108 Z2218 108),(R Z6544 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3116 108),Z7177,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4852 u32 32) u96 96),(R Z7753 u98 98),(R Z696 u6 6)⟩,⟨Z1496,Z5848,Z1496,Z1496⟩,⟨Z2386,Z6735,Z2386,Z2386⟩,⟨(R u63 Z3269 63),(R Z7270 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7465 u116 116),(R u65 Z32 65)⟩,⟨Z967,(R (R Z5262 u32 32) u96 96),Z967,Z967⟩,⟨(R u38 Z1925 38),Z6198,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2665,(R Z6847 u98 98),Z2665,Z2665⟩⟩,⟨⟨Z300,Z3810,(R Z7563 u88 88),Z300⟩,⟨Z1107,(R (R (R (R Z5420 u32 32) u87 87) u90 90) u96 96),Z1107,Z1107⟩,⟨Z2104,(R (R Z6390 u88 88) u116 116),Z2104,Z2104⟩,⟨Z2984,Z7106,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4470 u32 32) u96 96),Z7669,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1343,Z5640,Z1343,Z1343⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6575,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3175,(R Z7204 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z5068,(R Z7791 u116 116),(R u15 Z728 15)⟩,⟨(R Z1526 u32 32),Z5923,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6757,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R Z7308 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R Z7501 u88 88),(R u1 Z91 1)⟩,⟨Z984,Z5307,Z984,Z984⟩,⟨Z2002,Z6246,Z2002,Z2002⟩,⟨Z2768,Z6870,Z2768,Z2768⟩⟩,⟨⟨(R Z377 u6 6),Z3858,(R Z7588 u98 98),(R Z377 u6 6)⟩,⟨Z1194,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1194,Z1194⟩,⟨Z2135,(R Z6439 u116 116),Z2135,Z2135⟩,⟨(R Z3015 u90 90),Z7127,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4550 u32 32) u96 96),(R Z7696 u98 98),(R u76 Z603 76)⟩,⟨Z1392,(R (R Z5729 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2343,(R Z6620 u116 116),Z2343,Z2343⟩,⟨Z3215,(R Z7225 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5116 u32 32) u96 96),(R Z7821 u118 118),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5990 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6779 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,Z7342,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3701,(R (R Z7519 u88 88) u116 116),(R u36 Z160 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5334 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2030,(R Z6287 u118 118),Z2030,Z2030⟩,⟨Z2871,(R Z7051 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7622,(R u1 Z426 1)⟩,⟨Z1274,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1274,Z1274⟩,⟨(R u108 Z2163 108),(R Z6495 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3063 127),(R Z7150 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4792,(R (R Z7730 u116 116) u118 118),(R u79 Z646 79)⟩,⟨Z1454,(R (R Z5745 u32 32) u96 96),Z1454,Z1454⟩,⟨Z2360,(R Z6690 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7247,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5188,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,Z6027,Z1810,Z1810⟩,⟨(R u113 Z2535 113),(R Z6802 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R Z7400 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R Z7441 u116 116),(R u65 Z20 65)⟩,⟨Z934,(R Z5228 u90 90),Z934,Z934⟩,⟨Z1871,(R Z6159 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2607 49),Z6831,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3759,(R Z7545 u88 88),(R u70 Z276 70)⟩,⟨Z1078,Z5400,Z1078,Z1078⟩,⟨Z2064,(R Z6350 u88 88),Z2064,Z2064⟩,⟨(R u113 Z2946 113),(R Z7089 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,(R (R Z4212 u32 32) u96 96),(R Z7651 u98 98),Z484⟩,⟨Z1301,(R Z5583 u90 90),Z1301,Z1301⟩,⟨Z2229,(R Z6555 u98 98),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7186 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4856 u32 32) u96 96),(R (R Z7763 u98 98) u116 116),(R u70 Z705 70)⟩,⟨Z1505,Z5853,Z1505,Z1505⟩,⟨(R Z2395 u102 102),Z6739,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3292 127),Z7277,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R Z7484 u118 118),(R u1 Z38 1)⟩,⟨Z972,(R (R Z5266 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1930 38),Z6207,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2700,(R Z6853 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7567,(R u15 Z320 15)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5430 u87 87) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2109,Z6402,Z2109,Z2109⟩,⟨Z2990,Z7111,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4526 u32 32) u96 96),(R Z7682 u116 116),(R u79 Z550 79)⟩,⟨Z1364,(R (R Z5658 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2319,Z6587,Z2319,Z2319⟩,⟨Z3194,(R Z7209 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),Z5072,(R Z7795 u116 116),(R u15 Z741 15)⟩,⟨Z1546,Z5962,Z1546,Z1546⟩,⟨(R Z2475 u44 44),Z6763,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3393,(R Z7314 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R Z7505 u88 88),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5313 u87 87) u90 90),Z988,Z988⟩,⟨Z2009,(R Z6255 u98 98),Z2009,Z2009⟩,⟨Z2806,(R Z6882 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z383 70),Z3862,(R (R Z7594 u98 98) u116 116),(R u70 Z383 70)⟩,⟨(R Z1204 u32 32),(R Z5507 u87 87),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2143,(R Z6454 u98 98),Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R Z7131 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4676,Z7705,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1398,(R (R Z5733 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2348,Z6627,Z2348,Z2348⟩,⟨(R Z3224 u118 118),Z7229,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5142 u32 32) u96 96),(R (R Z7830 u116 116) u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5999,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6784,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,(R Z7356 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3707,(R (R Z7523 u88 88) u98 98),(R u76 Z178 76)⟩,⟨Z1031,(R Z5339 u90 90),Z1031,Z1031⟩,⟨(R u38 Z2034 38),Z6302,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2878,(R Z7058 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7631 u116 116),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,Z6510,Z2169,Z2169⟩,⟨(R Z3092 u44 44),Z7157,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4807 u87 87),(R Z7734 u98 98),(R u79 Z657 79)⟩,⟨Z1471,(R (R Z5749 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2364,Z6698,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z7251 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z885,(R Z5194 u90 90),Z885,Z885⟩,⟨(R Z1815 u100 100),(R Z6114 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,(R Z6808 u98 98),Z2541,Z2541⟩,⟨Z3521,(R Z7405 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7445 u98 98),(R u65 Z24 65)⟩,⟨Z940,(R Z5232 u90 90),Z940,Z940⟩,⟨Z1897,Z6170,Z1897,Z1897⟩,⟨(R u113 Z2633 113),(R Z6837 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z287 70),Z3763,(R (R Z7550 u88 88) u118 118),(R u70 Z287 70)⟩,⟨Z1085,Z5408,Z1085,Z1085⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6363 u88 88) u98 98),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z7094 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R (R Z4272 u32 32) u96 96),(R Z7658 u118 118),Z492⟩,⟨Z1305,(R (R Z5600 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6560 u98 98) u116 116),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3152 127),Z7193,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4886,(R (R Z7767 u98 98) u116 116),(R u70 Z712 70)⟩,⟨Z1509,Z5859,Z1509,Z1509⟩,⟨(R Z2399 u102 102),Z6747,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3316 u96 96),(R Z7288 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R Z7490 u88 88),(R u1 Z45 1)⟩,⟨Z976,Z5289,Z976,Z976⟩,⟨(R u38 Z1938 38),(R Z6223 u116 116),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2738 113),Z6859,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7577,(R u79 Z341 79)⟩,⟨Z1154,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1154,Z1154⟩,⟨Z2121,(R Z6411 u98 98),Z2121,Z2121⟩,⟨Z2997,Z7117,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4534 u32 32) u96 96),(R Z7686 u116 116),(R u79 Z557 79)⟩,⟨Z1371,(R (R Z5662 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2329,(R Z6595 u118 118),Z2329,Z2329⟩,⟨Z3198,(R Z7214 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5091 u32 32) u87 87) u96 96),(R Z7801 u118 118),(R u79 Z745 79)⟩,⟨(R Z1550 u96 96),Z5970,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2479 u44 44),Z6768,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3412,(R Z7329 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R (R Z7510 u88 88) u118 118),(R u65 Z126 65)⟩,⟨Z998,(R Z5320 u87 87),Z998,Z998⟩,⟨Z2016,Z6263,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z7041,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z394 70),Z3873,Z7604,(R u70 Z394 70)⟩,⟨Z1235,(R Z5515 u90 90),Z1235,Z1235⟩,⟨Z2153,Z6467,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z7136 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4757 u32 32) u96 96),Z7714,(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1418 u12 12),(R (R Z5737 u32 32) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2352,(R Z6643 u116 116),Z2352,Z2352⟩,⟨(R Z3228 u118 118),Z7237,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5146 u32 32) u96 96),Z7839,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 (R u36 Z1723 36) 38),Z6007,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2527 113),(R Z6793 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R Z7367 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3718,(R (R (R Z7528 u88 88) u98 98) u116 116),Z194⟩,⟨Z1045,(R (R Z5352 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2038,Z6314,Z2038,Z2038⟩,⟨(R (R Z2906 u116 116) u118 118),Z7067,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,Z7635,(R u65 Z450 65)⟩,⟨Z1289,(R Z5559 u90 90),Z1289,Z1289⟩,⟨(R u108 Z2178 108),Z6530,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),(R Z7167 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,(R Z4822 u90 90),(R Z7740 u98 98),Z669⟩,⟨Z1481,Z5823,Z1481,Z1481⟩,⟨(R u38 Z2368 38),(R Z6706 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3259 127),(R Z7256 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z889,Z5201,Z889,Z889⟩,⟨(R u36 Z1822 36),Z6126,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2545 49),(R Z6816 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3531,(R Z7410 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z7424 u98 98),(R u1 Z4 1)⟩,⟨Z913,(R (R (R Z5211 u32 32) u87 87) u96 96),Z913,Z913⟩,⟨(R u36 Z1831 36),Z6138,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2550 49),Z6821,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R (R Z7536 u88 88) u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1070 u87 87),(R (R Z5368 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z2044 38),Z6326,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7082 u88 88),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z476,Z4172,Z7642,Z476⟩,⟨Z1294,(R Z5569 u90 90),Z1294,Z1294⟩,⟨(R Z2212 u44 44),(R Z6540 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),(R Z7172 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z693 u6 6),Z4846,(R Z7750 u98 98),(R Z693 u6 6)⟩,⟨Z1493,Z5843,Z1493,Z1493⟩,⟨Z2380,Z6732,Z2380,Z2380⟩,⟨(R u63 Z3265 63),Z7265,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7454,(R u65 Z29 65)⟩,⟨(R Z964 u87 87),(R (R Z5247 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1920 u102 102),Z6190,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u36 Z2655 36),(R Z6844 u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z3774,(R Z7556 u88 88),(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1097 u6 6),Z5417,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6375 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2977,Z7100,Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7665 u118 118),Z512⟩,⟨Z1311,(R (R Z5605 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6567 u98 98),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3164 127),Z7201,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,(R Z5059 u90 90),(R Z7780 u118 118),Z720⟩,⟨Z1520,Z5871,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6752,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7293 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3645,(R (R Z7498 u88 88) u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z5300,Z981,Z981⟩,⟨Z1977,(R Z6238 u88 88),Z1977,Z1977⟩,⟨(R Z2750 u118 118),(R Z6866 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z370,Z3848,Z7584,Z370⟩,⟨Z1188,(R (R (R Z5457 u32 32) u87 87) u96 96),Z1188,Z1188⟩,⟨Z2131,Z6426,Z2131,Z2131⟩,⟨Z3012,Z7122,Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4544 u32 32) u96 96),(R Z7693 u98 98),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1388,(R (R Z5726 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2340,Z6615,Z2340,Z2340⟩,⟨Z3209,Z7220,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z751 79),(R Z5111 u90 90),(R Z7816 u116 116),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5982,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2497 108),(R Z6776 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3420,Z7334,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7515 u88 88),Z139⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2027,(R Z6282 u116 116),Z2027,Z2027⟩,⟨(R Z2855 u87 87),Z7047,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R Z7616 u118 118),(R u1 Z411 1)⟩,⟨Z1259,(R Z5525 u90 90),Z1259,Z1259⟩,⟨(R Z2158 u44 44),(R Z6487 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3057 127),Z7145,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4785 u90 90),(R Z7727 u116 116),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5742 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2357 38),(R Z6663 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3241 63),Z7244,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5183,(R (R Z7852 u116 116) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,(R Z6022 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R Z6798 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z7396 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R Z7434 u98 98),(R u1 Z12 1)⟩,⟨Z922,(R Z5223 u90 90),Z922,Z922⟩,⟨(R (R u36 Z1840 36) u44 44),Z6154,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2594,(R Z6827 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3749,(R Z7542 u88 88),(R u65 Z238 65)⟩,⟨(R Z1075 u87 87),(R (R Z5372 u32 32) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u36 Z2048 36),(R Z6342 u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2932 49),(R Z7086 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4202,(R Z7648 u98 98),(R Z481 u12 12)⟩,⟨Z1298,(R Z5577 u90 90),Z1298,Z1298⟩,⟨(R u108 Z2219 108),(R Z6546 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u116 116),(R Z7178 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4853 u32 32) u96 96),(R Z7755 u98 98),(R Z697 u6 6)⟩,⟨Z1497,Z5849,Z1497,Z1497⟩,⟨Z2387,Z6736,Z2387,Z2387⟩,⟨(R u63 Z3270 63),Z7274,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3587,(R Z7466 u118 118),(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R (R Z5263 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1926 38),Z6199,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u36 Z2666 36),Z6848,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u15 Z308 15)⟩,⟨(R u70 Z1108 70),(R (R Z5424 u87 87) u90 90),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2105,(R (R Z6391 u88 88) u116 116),Z2105,Z2105⟩,⟨Z2986,Z7107,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4472 u32 32) u96 96),(R Z7670 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1355,(R (R Z5655 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2295,Z6576,Z2295,Z2295⟩,⟨Z3177,(R (R Z7205 u88 88) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z5069,(R Z7792 u118 118),(R u15 Z731 15)⟩,⟨Z1534,(R Z5947 u118 118),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6760,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z7309 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R (R Z7502 u88 88) u98 98),(R u1 Z92 1)⟩,⟨Z985,Z5309,Z985,Z985⟩,⟨Z2004,Z6250,Z2004,Z2004⟩,⟨(R u38 Z2769 38),(R Z6878 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z378,Z3859,(R Z7590 u98 98),Z378⟩,⟨Z1195,(R (R (R Z5461 u32 32) u87 87) u96 96),Z1195,Z1195⟩,⟨Z2136,(R Z6442 u118 118),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z7128 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4552 u32 32) u96 96),Z7698,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1393,(R (R Z5730 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2344,(R Z6622 u118 118),Z2344,Z2344⟩,⟨Z3216,Z7226,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5127 u32 32) u96 96),(R Z7827 u116 116),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5991 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6781,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7343 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3703,(R (R Z7520 u88 88) u118 118),(R Z162 u12 12)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5335 u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6290,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2872,Z7052,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7627 u116 116),(R u65 Z434 65)⟩,⟨Z1277,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2165 108),Z6499,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,Z7154,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4795,(R Z7731 u116 116),(R u79 Z647 79)⟩,⟨Z1464,(R (R Z5746 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2361,(R Z6691 u116 116),Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z7248 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5189,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z6102,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3514,(R (R Z7401 u88 88) u98 98),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7442 u118 118),(R u65 Z21 65)⟩,⟨Z935,(R Z5229 u90 90),Z935,Z935⟩,⟨(R u38 Z1873 38),(R Z6162 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2609 49),Z6832,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u70 Z281 70),Z3760,(R Z7546 u88 88),(R u70 Z281 70)⟩,⟨Z1080,Z5401,Z1080,Z1080⟩,⟨Z2065,(R Z6354 u88 88),Z2065,Z2065⟩,⟨(R u113 Z2947 113),(R Z7091 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4269 u32 32) u96 96),Z7653,(R Z485 u12 12)⟩,⟨Z1302,(R Z5585 u90 90),Z1302,Z1302⟩,⟨Z2231,(R (R Z6557 u98 98) u116 116),Z2231,Z2231⟩,⟨(R u63 Z3128 63),(R Z7188 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4857 u32 32) u96 96),(R (R Z7764 u98 98) u118 118),(R u70 Z706 70)⟩,⟨Z1506,Z5854,Z1506,Z1506⟩,⟨(R Z2396 u102 102),Z6741,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),Z7279,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R (R Z7486 u116 116) u118 118),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5267 u32 32) u96 96),Z973,Z973⟩,⟨(R u38 Z1932 38),Z6210,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2706 49),(R Z6854 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,Z7571,(R u79 Z328 79)⟩,⟨Z1130,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1130,Z1130⟩,⟨Z2110,Z6406,Z2110,Z2110⟩,⟨Z2991,Z7114,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4528 u32 32) u96 96),(R Z7683 u118 118),(R u79 Z551 79)⟩,⟨Z1366,(R (R Z5659 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2326,(R Z6590 u116 116),Z2326,Z2326⟩,⟨Z3195,(R Z7211 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),(R Z5074 u90 90),(R Z7796 u118 118),(R u79 Z742 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5963,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6764,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R (R Z7317 u88 88) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7506 u88 88),(R u65 Z116 65)⟩,⟨Z989,(R Z5314 u87 87),Z989,Z989⟩,⟨Z2010,Z6258,Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z6883 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z386,Z3863,(R (R Z7595 u98 98) u118 118),Z386⟩,⟨Z1205,(R Z5509 u90 90),Z1205,Z1205⟩,⟨Z2144,(R Z6455 u98 98),Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z7133 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4696,Z7708,(R u76 Z608 76)⟩,⟨Z1403,(R (R Z5734 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2349,Z6631,Z2349,Z2349⟩,⟨(R Z3225 u118 118),Z7231,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5143 u32 32) u96 96),(R Z7831 u116 116),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6003,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6785,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7358 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3710,(R (R Z7524 u88 88) u98 98),(R u76 Z181 76)⟩,⟨Z1032,(R (R Z5341 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u36 Z2035 36),Z6306,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2880,Z7062,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4006 u32 32) u96 96),(R Z7632 u118 118),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5539 u32 32) u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6518,Z2172,Z2172⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z7737 u98 98),(R u79 Z658 79)⟩,⟨Z1478,(R (R Z5750 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u38 Z2365 38),(R (R Z6702 u116 116) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3254 127),(R Z7253 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z886,Z5195,Z886,Z886⟩,⟨Z1817,Z6118,Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6809,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3522,(R Z7407 u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7446 u98 98),(R u65 Z25 65)⟩,⟨Z941,(R Z5234 u90 90),Z941,Z941⟩,⟨Z1911,Z6174,Z1911,Z1911⟩,⟨(R u113 Z2634 113),Z6838,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3764,(R Z7551 u88 88),(R u70 Z290 70)⟩,⟨Z1087,Z5412,Z1087,Z1087⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6367 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z7095,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4302,Z7659,(R u76 Z496 76)⟩,⟨Z1306,(R (R Z5601 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u108 Z2274 108),(R (R Z6562 u98 98) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),Z7195,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4894,(R (R Z7768 u98 98) u118 118),(R u70 Z714 70)⟩,⟨Z1510,Z5860,Z1510,Z1510⟩,⟨(R Z2400 u102 102),Z6748,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3317,Z7289,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,(R (R Z7491 u88 88) u98 98),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z5295,Z977,Z977⟩,⟨(R u38 Z1941 38),(R Z6226 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2739 113),(R Z6860 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R Z7578 u98 98),(R u79 Z344 79)⟩,⟨Z1155,(R Z5447 u87 87),Z1155,Z1155⟩,⟨Z2122,Z6414,Z2122,Z2122⟩,⟨Z3002,(R Z7118 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4536 u32 32) u96 96),(R Z7687 u118 118),(R u76 Z593 76)⟩,⟨Z1375,Z5702,Z1375,Z1375⟩,⟨Z2330,Z6598,Z2330,Z2330⟩,⟨Z3200,Z7215,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R Z7805 u116 116),(R u79 Z747 79)⟩,⟨(R Z1551 u90 90),Z5971,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u108 Z2491 108),(R Z6769 u98 98),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3413,(R Z7330 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7511 u88 88),(R u65 Z127 65)⟩,⟨Z999,(R Z5323 u87 87),Z999,Z999⟩,⟨Z2019,Z6266,Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z7042,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z397,Z3874,(R Z7609 u116 116),Z397⟩,⟨Z1236,(R Z5517 u90 90),Z1236,Z1236⟩,⟨Z2154,Z6470,Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z7138,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4765,(R Z7715 u116 116),(R u76 Z612 76)⟩,⟨(R u76 Z1428 76),(R (R Z5738 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2353 38),(R Z6647 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3229 u118 118),(R Z7238 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5147 u32 32) u96 96),(R (R Z7840 u116 116) u118 118),(R u79 Z793 79)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z6794 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R Z7380 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3719,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u1 Z213 1)⟩,⟨Z1046,Z5356,Z1046,Z1046⟩,⟨Z2039,Z6315,Z2039,Z2039⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7068 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,Z7636,(R u65 Z452 65)⟩,⟨Z1290,(R Z5562 u90 90),Z1290,Z1290⟩,⟨Z2181,(R Z6534 u98 98),Z2181,Z2181⟩,⟨(R Z3097 u44 44),(R Z7168 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,(R Z4823 u90 90),(R Z7741 u98 98),Z671⟩,⟨Z1482,Z5824,Z1482,Z1482⟩,⟨Z2371,(R Z6707 u116 116),Z2371,Z2371⟩,⟨(R u127 Z3260 127),Z7258,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z902,Z5202,Z902,Z902⟩,⟨(R u36 Z1824 36),(R Z6130 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2546 49),Z6817,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3533,Z7411,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7431 u116 116),(R u1 Z5 1)⟩,⟨(R Z914 u90 90),(R Z5215 u87 87),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1834 36),Z6139,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2551 49),Z6822,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R (R Z7537 u88 88) u118 118),(R u65 Z232 65)⟩,⟨(R Z1071 u87 87),(R (R Z5369 u32 32) u96 96),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z2045 38),Z6334,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2912,(R Z7083 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z478,Z4176,(R Z7643 u98 98),Z478⟩,⟨Z1295,(R Z5571 u90 90),Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R Z6542 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3110,(R Z7174 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z694,Z4848,(R (R Z7751 u98 98) u116 116),Z694⟩,⟨Z1494,Z5846,Z1494,Z1494⟩,⟨Z2381,Z6733,Z2381,Z2381⟩,⟨(R u63 Z3266 63),Z7268,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z7458 u116 116),(R u65 Z30 65)⟩,⟨(R Z965 u87 87),(R (R Z5260 u32 32) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1922 u102 102),(R Z6194 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2656,(R (R Z6845 u98 98) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3794,(R (R Z7561 u88 88) u116 116),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1100 u6 6),(R (R Z5418 u87 87) u90 90),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2083,(R Z6378 u88 88),Z2083,Z2083⟩,⟨Z2978,(R Z7104 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4426 u32 32) u96 96),Z7666,(R u15 Z531 15)⟩,⟨Z1314,(R (R Z5606 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6570,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3165 127),(R Z7202 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5062 u32 32) u96 96),Z7781,(R u15 Z726 15)⟩,⟨(R Z1522 u32 32),Z5883,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6754 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7304 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R (R Z7499 u88 88) u118 118),(R u65 Z69 65)⟩,⟨Z982,Z5303,Z982,Z982⟩,⟨Z1978,Z6242,Z1978,Z1978⟩,⟨(R u38 Z2761 38),(R Z6867 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z375 u6 6),Z3849,(R Z7585 u116 116),(R Z375 u6 6)⟩,⟨Z1189,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1189,Z1189⟩,⟨Z2133,Z6434,Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z7125 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4546 u32 32) u96 96),(R (R Z7694 u98 98) u116 116),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1389,(R (R Z5727 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2341,(R Z6618 u116 116),Z2341,Z2341⟩,⟨Z3210,Z7223,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z752 79),(R Z5112 u90 90),(R Z7817 u118 118),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5983,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u108 Z2498 108),(R Z6777 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3424,Z7336,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7516 u88 88),Z141⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5332 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2028,(R Z6283 u116 116),Z2028,Z2028⟩,⟨Z2859,Z7049,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7617,(R u1 Z414 1)⟩,⟨Z1260,(R Z5528 u90 90),Z1260,Z1260⟩,⟨(R Z2159 u44 44),Z6490,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),Z7148,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4788 u32 32) u96 96),(R Z7728 u118 118),(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5743 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2358,(R Z6667 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z7245 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5184,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R Z6023 u118 118),Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6799 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,(R Z7397 u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,Z7436,(R u1 Z18 1)⟩,⟨Z925,(R (R (R Z5224 u32 32) u90 90) u96 96),Z925,Z925⟩,⟨(R (R u36 Z1843 36) u44 44),Z6155,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u49 Z2597 49),(R Z6829 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R Z7543 u88 88) u116 116),(R u65 Z239 65)⟩,⟨Z1076,Z5393,Z1076,Z1076⟩,⟨(R u36 Z2049 36),(R Z6343 u118 118),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R Z7087 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4209 u32 32) u96 96),(R (R Z7649 u98 98) u116 116),(R Z482 u12 12)⟩,⟨Z1299,(R Z5580 u90 90),Z1299,Z1299⟩,⟨(R u108 Z2223 108),(R Z6547 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,Z7181,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4854 u32 32) u96 96),(R (R Z7756 u98 98) u116 116),(R u70 Z702 70)⟩,⟨Z1499,Z5850,Z1499,Z1499⟩,⟨Z2390,Z6737,Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R Z7275 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7471 u116 116),Z35⟩,⟨Z970,(R (R Z5264 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1927 38),Z6202,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u36 Z2667 36),Z6849,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3814,(R (R Z7565 u88 88) u116 116),(R u15 Z309 15)⟩,⟨(R u70 Z1110 70),(R (R Z5427 u87 87) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2107,(R (R Z6394 u88 88) u118 118),Z2107,Z2107⟩,⟨Z2988,(R Z7108 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4522 u32 32) u96 96),(R Z7671 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1357,(R (R Z5656 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2300,Z6578,Z2300,Z2300⟩,⟨Z3182,(R Z7206 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),Z5070,Z7793,(R u15 Z732 15)⟩,⟨Z1535,Z5958,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6761 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7310 u88 88) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R Z7503 u88 88),(R u1 Z102 1)⟩,⟨Z986,Z5311,Z986,Z986⟩,⟨Z2006,Z6251,Z2006,Z2006⟩,⟨(R u38 Z2773 38),Z6880,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z379 u6 6),Z3860,(R Z7591 u98 98),(R Z379 u6 6)⟩,⟨Z1198,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1198,Z1198⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R Z7129 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z605 76),Z4628,(R Z7702 u116 116),(R u76 Z605 76)⟩,⟨Z1394,(R (R Z5731 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2345,(R Z6623 u118 118),Z2345,Z2345⟩,⟨Z3219,Z7227,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5140 u32 32) u96 96),(R Z7828 u118 118),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z6782,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7350 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3704,(R Z7521 u88 88),(R u76 Z172 76)⟩,⟨Z1023,(R Z5336 u90 90),Z1023,Z1023⟩,⟨(R u38 Z2032 38),(R Z6294 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2874,(R Z7054 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z3883,Z7629,(R u65 Z437 65)⟩,⟨Z1280,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1280,Z1280⟩,⟨(R u108 Z2166 108),Z6502,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,(R Z7155 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4796,(R Z7732 u118 118),(R u79 Z648 79)⟩,⟨Z1468,(R (R Z5747 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u38 Z2362 38),(R Z6694 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z7249 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z864,Z5190,Z864,Z864⟩,⟨(R Z1813 u100 100),Z6106,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7402 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7443,(R u65 Z22 65)⟩,⟨Z938,(R Z5230 u90 90),Z938,Z938⟩,⟨(R u38 Z1874 38),(R Z6163 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2610 49),Z6835,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3761,(R Z7548 u88 88),(R u70 Z284 70)⟩,⟨Z1081,Z5402,Z1081,Z1081⟩,⟨Z2066,(R Z6358 u88 88),Z2066,Z2066⟩,⟨(R u113 Z2952 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4270 u32 32) u96 96),Z7656,(R u76 Z486 76)⟩,⟨Z1303,(R (R Z5587 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2241,(R (R Z6558 u98 98) u116 116),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7190,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4858 u32 32) u96 96),(R Z7765 u98 98),(R u70 Z708 70)⟩,⟨Z1507,Z5857,Z1507,Z1507⟩,⟨Z2397,(R Z6745 u116 116),Z2397,Z2397⟩,⟨(R u127 Z3295 127),Z7282,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R Z7488 u118 118),(R u1 Z43 1)⟩,⟨Z974,Z5285,Z974,Z974⟩,⟨(R u38 Z1935 38),Z6218,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2707 49),Z6855,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R Z7575 u116 116),(R u79 Z331 79)⟩,⟨Z1136,(R Z5436 u87 87),Z1136,Z1136⟩,⟨Z2116,Z6407,Z2116,Z2116⟩,⟨Z2992,(R Z7115 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4530 u32 32) u96 96),Z7684,(R u79 Z555 79)⟩,⟨Z1369,(R (R Z5660 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2327,(R Z6591 u116 116),Z2327,Z2327⟩,⟨Z3196,(R (R Z7212 u88 88) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5077 u32 32) u96 96),Z7799,(R u79 Z743 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5966,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),(R Z6765 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R Z7319 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R Z7508 u88 88),(R u65 Z117 65)⟩,⟨Z990,(R Z5315 u87 87),Z990,Z990⟩,⟨Z2013,Z6259,Z2013,Z2013⟩,⟨(R u63 Z2815 63),(R Z7039 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z390 70),Z3866,(R Z7596 u98 98),(R u70 Z390 70)⟩,⟨(R Z1207 u32 32),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,Z6459,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R Z7134 u98 98) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4710,(R Z7709 u116 116),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1409,(R (R Z5735 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u38 Z2350 38),Z6639,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3226,(R Z7235 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5144 u32 32) u96 96),(R Z7832 u118 118),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6004,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6790 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R (R Z7359 u98 98) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3715,(R (R Z7525 u88 88) u98 98),(R u76 Z184 76)⟩,⟨Z1037,Z5345,Z1037,Z1037⟩,⟨(R u36 Z2036 36),(R Z6310 u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,(R Z7065 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4008 u32 32) u96 96),(R Z7633 u98 98),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2174 108),(R Z6522 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3094 u44 44),(R Z7160 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4818 u90 90),(R (R Z7738 u98 98) u116 116),(R u79 Z659 79)⟩,⟨Z1479,(R (R Z5751 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u38 Z2366 38),(R (R Z6703 u116 116) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3256 127),(R (R Z7254 u98 98) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z887,(R (R Z5197 u32 32) u96 96),Z887,Z887⟩,⟨(R u36 Z1819 36),Z6119,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2543 49),Z6811,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R (R Z7408 u88 88) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7450 u98 98) u116 116),(R u65 Z26 65)⟩,⟨Z951,(R (R Z5236 u32 32) u96 96),Z951,Z951⟩,⟨Z1912,(R Z6178 u88 88),Z1912,Z1912⟩,⟨(R u113 Z2635 113),(R Z6839 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3765,(R Z7553 u88 88),(R u70 Z294 70)⟩,⟨Z1089,Z5414,Z1089,Z1089⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6370 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),Z7096,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4326 u32 32) u87 87) u96 96),Z7660,(R u76 Z498 76)⟩,⟨Z1307,(R (R Z5602 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6563 u98 98) u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3154 127),Z7198,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4898,Z7772,(R u70 Z715 70)⟩,⟨Z1517,Z5865,Z1517,Z1517⟩,⟨Z2401,Z6749,Z2401,Z2401⟩,⟨Z3318,(R (R Z7290 u116 116) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7494 u88 88),(R u65 Z63 65)⟩,⟨Z978,Z5296,Z978,Z978⟩,⟨(R u38 (R Z1946 u6 6) 38),Z6230,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u113 Z2743 113),(R Z6861 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3832,Z7579,(R Z349 u87 87)⟩,⟨Z1183,(R Z5451 u87 87),Z1183,Z1183⟩,⟨Z2125,Z6418,Z2125,Z2125⟩,⟨Z3003,Z7119,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4538 u32 32) u96 96),(R Z7688 u98 98),(R u76 Z594 76)⟩,⟨Z1376,Z5704,Z1376,Z1376⟩,⟨Z2331,Z6599,Z2331,Z2331⟩,⟨Z3201,Z7216,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),(R Z5107 u90 90),(R Z7812 u116 116),(R u79 Z748 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5974 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),Z6771,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3415,Z7331,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7512 u88 88) u98 98),(R u65 Z128 65)⟩,⟨Z1004,(R Z5326 u87 87),Z1004,Z1004⟩,⟨Z2022,Z6267,Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z7043 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3875,(R Z7610 u118 118),(R Z404 u88 88)⟩,⟨Z1247,(R Z5518 u90 90),Z1247,Z1247⟩,⟨Z2155,(R Z6482 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z7141,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R (R Z4773 u32 32) u96 96),(R Z7716 u118 118),Z618⟩,⟨Z1429,(R (R Z5739 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2354,Z6651,Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z7239,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5173,(R Z7841 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),Z6015,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R Z6795 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7387,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3722,(R (R Z7530 u88 88) u98 98),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1048,(R (R Z5365 u32 32) u96 96),Z1048,Z1048⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6319,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7071,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z455,(R (R Z4148 u32 32) u96 96),Z7639,Z455⟩,⟨Z1291,(R Z5566 u90 90),Z1291,Z1291⟩,⟨(R Z2187 u98 98),(R Z6535 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3100 108),Z7169,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z683,(R Z4825 u90 90),(R Z7744 u98 98),Z683⟩,⟨Z1483,Z5834,Z1483,Z1483⟩,⟨Z2375,(R Z6710 u118 118),Z2375,Z2375⟩,⟨(R u127 Z3261 127),(R Z7262 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z903,Z5204,Z903,Z903⟩,⟨(R u36 Z1825 36),(R Z6131 u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2547 49),Z6818,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z7421 u118 118),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7432 u118 118),(R u1 Z8 1)⟩,⟨(R Z915 u90 90),(R Z5218 u87 87),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1837 36),Z6143,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2576 113),Z6825,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7538 u88 88),(R u65 Z233 65)⟩,⟨(R Z1072 u87 87),(R (R Z5370 u32 32) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z2046 38),(R Z6338 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2920 49),(R Z7084 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z479,Z4190,(R Z7644 u98 98),Z479⟩,⟨Z1296,(R Z5573 u90 90),Z1296,Z1296⟩,⟨(R u108 Z2217 108),(R Z6543 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z7176,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4851 u32 32) u96 96),(R (R Z7752 u98 98) u118 118),(R Z695 u6 6)⟩,⟨Z1495,Z5847,Z1495,Z1495⟩,⟨Z2384,(R Z6734 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z7269 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z7459 u118 118),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R (R Z5261 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1923,(R Z6195 u98 98),Z1923,Z1923⟩,⟨(R u36 Z2664 36),(R (R Z6846 u98 98) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z3797,(R (R Z7562 u88 88) u118 118),(R (R u70 Z299 70) u102 102)⟩,⟨(R Z1102 u6 6),(R (R Z5419 u87 87) u90 90),(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨Z2084,(R Z6386 u88 88),Z2084,Z2084⟩,⟨Z2981,(R Z7105 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4428 u32 32) u96 96),Z7667,(R Z536 u12 12)⟩,⟨Z1341,(R (R Z5607 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6571,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3166 127),(R Z7203 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5066,Z7783,(R u15 Z727 15)⟩,⟨Z1525,(R Z5915 u98 98),Z1525,Z1525⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6755,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R Z7307 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7500 u88 88),Z88⟩,⟨Z983,Z5306,Z983,Z983⟩,⟨Z2001,Z6243,Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6868,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z376 u6 6),Z3854,Z7587,(R Z376 u6 6)⟩,⟨Z1192,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1192,Z1192⟩,⟨Z2134,(R Z6438 u116 116),Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R Z7126 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4548 u32 32) u96 96),(R (R Z7695 u98 98) u118 118),(R u76 Z602 76)⟩,⟨Z1390,(R (R Z5728 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2342,(R Z6619 u116 116),Z2342,Z2342⟩,⟨Z3213,(R Z7224 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),(R Z5114 u90 90),(R Z7820 u116 116),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5986,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2504,Z6778,Z2504,Z2504⟩,⟨Z3452,(R Z7340 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3699,(R Z7518 u88 88),(R u36 Z148 36)⟩,⟨(R Z1020 u116 116),(R Z5333 u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2029,(R Z6286 u118 118),Z2029,Z2029⟩,⟨Z2863,(R Z7050 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z415 1),Z3880,Z7619,(R u1 Z415 1)⟩,⟨Z1273,(R Z5531 u90 90),Z1273,Z1273⟩,⟨(R Z2162 u44 44),(R Z6494 u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7149 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4791,Z7729,(R u79 Z645 79)⟩,⟨Z1452,(R (R Z5744 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z6670,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3248 127),(R Z7246 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5186,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,Z6026,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R Z6800 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R Z7399 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7437,(R u65 Z19 65)⟩,⟨Z926,(R Z5227 u90 90),Z926,Z926⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6158 u116 116),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u49 Z2598 49),Z6830,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3758,(R (R Z7544 u88 88) u118 118),(R u70 Z275 70)⟩,⟨Z1077,Z5399,Z1077,Z1077⟩,⟨Z2050,Z6346,Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z7088 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4210 u32 32) u96 96),(R (R Z7650 u98 98) u118 118),(R Z483 u12 12)⟩,⟨Z1300,(R Z5581 u90 90),Z1300,Z1300⟩,⟨(R u108 Z2224 108),(R Z6554 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R Z7185 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,(R (R Z4855 u32 32) u96 96),(R Z7758 u98 98),Z703⟩,⟨Z1500,Z5851,Z1500,Z1500⟩,⟨Z2393,(R Z6738 u98 98),Z2393,Z2393⟩,⟨(R u127 Z3291 127),(R Z7276 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R Z7472 u118 118),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5265 u32 32) u96 96),Z971,Z971⟩,⟨(R u38 Z1929 38),Z6206,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2669,Z6852,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z317 15),Z3817,(R (R Z7566 u88 88) u118 118),(R u15 Z317 15)⟩,⟨(R u70 Z1119 70),(R (R Z5428 u87 87) u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2108,(R Z6398 u88 88),Z2108,Z2108⟩,⟨Z2989,Z7110,Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4524 u32 32) u96 96),Z7672,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1363,(R (R Z5657 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨Z3188,(R Z7208 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z735 15),Z5071,(R (R Z7794 u116 116) u118 118),(R u15 Z735 15)⟩,⟨Z1536,Z5959,Z1536,Z1536⟩,⟨Z2454,(R Z6762 u118 118),Z2454,Z2454⟩,⟨Z3392,(R Z7313 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R Z7504 u88 88),(R u1 Z104 1)⟩,⟨Z987,Z5312,Z987,Z987⟩,⟨Z2007,(R Z6254 u98 98),Z2007,Z2007⟩,⟨Z2775,(R (R Z6881 u116 116) u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u70 Z380 70),Z3861,(R Z7593 u98 98),(R u70 Z380 70)⟩,⟨Z1201,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1201,Z1201⟩,⟨Z2142,Z6450,Z2142,Z2142⟩,⟨Z3018,(R Z7130 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4632,(R Z7703 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1396,(R (R Z5732 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2347,Z6626,Z2347,Z2347⟩,⟨Z3222,(R Z7228 u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5141 u32 32) u96 96),Z7829,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5995,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6783 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7355 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3706,(R (R Z7522 u88 88) u98 98),(R u76 Z175 76)⟩,⟨Z1025,(R Z5337 u90 90),Z1025,Z1025⟩,⟨(R u38 Z2033 38),Z6298,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2875,Z7057,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R (R Z7630 u116 116) u118 118),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,Z6507,Z2168,Z2168⟩,⟨Z3086,(R Z7156 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4802 u32 32) u87 87) u96 96),(R Z7733 u98 98),(R u79 Z656 79)⟩,⟨Z1470,(R (R Z5748 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u38 Z2363 38),(R Z6695 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),(R Z7250 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z875,(R Z5193 u87 87),Z875,Z875⟩,⟨(R Z1814 u100 100),Z6110,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6805 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7404 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7444 u98 98),(R u65 Z23 65)⟩,⟨Z939,(R Z5231 u90 90),Z939,Z939⟩,⟨(R u38 Z1875 38),Z6166,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2632 113),(R Z6836 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3762,(R (R Z7549 u88 88) u116 116),(R u70 Z285 70)⟩,⟨Z1083,Z5404,Z1083,Z1083⟩,⟨Z2076,(R (R Z6362 u88 88) u98 98),Z2076,Z2076⟩,⟨(R u113 Z2953 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4271 u32 32) u96 96),(R Z7657 u116 116),(R u76 Z489 76)⟩,⟨Z1304,Z5591,Z1304,Z1304⟩,⟨(R u108 Z2269 108),(R (R Z6559 u98 98) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),Z7191,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4879,(R (R (R Z7766 u98 98) u116 116) u118 118),(R u70 Z711 70)⟩,⟨Z1508,Z5858,Z1508,Z1508⟩,⟨(R Z2398 u102 102),(R Z6746 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3298 127),(R Z7287 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7489 u88 88),(R u1 Z44 1)⟩,⟨Z975,Z5288,Z975,Z975⟩,⟨(R u38 Z1936 38),(R Z6222 u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2719 49),Z6856,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7576 u118 118),(R u79 Z335 79)⟩,⟨Z1153,(R Z5440 u87 87),Z1153,Z1153⟩,⟨Z2119,(R Z6410 u98 98),Z2119,Z2119⟩,⟨Z2994,(R Z7116 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4532 u32 32) u96 96),(R (R Z7685 u116 116) u118 118),(R u79 Z556 79)⟩,⟨Z1370,(R (R Z5661 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2328,(R Z6594 u118 118),Z2328,Z2328⟩,⟨Z3197,(R (R Z7213 u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5088 u87 87) u90 90),(R Z7800 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5967,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2478,Z6767,Z2478,Z2478⟩,⟨Z3399,Z7320,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R (R Z7509 u88 88) u116 116),(R u65 Z118 65)⟩,⟨Z995,(R (R (R Z5316 u32 32) u87 87) u96 96),Z995,Z995⟩,⟨Z2015,Z6262,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z7040,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z392 70),Z3868,(R Z7602 u116 116),(R u70 Z392 70)⟩,⟨(R Z1208 u32 32),(R Z5514 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2146,Z6466,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R (R Z7135 u98 98) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4753 u87 87),(R Z7710 u118 118),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5736 u32 32) u96 96),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2351,(R Z6642 u116 116),Z2351,Z2351⟩,⟨(R Z3227 u118 118),(R Z7236 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5145 u32 32) u96 96),(R Z7837 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6791 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7361 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3716,(R (R Z7527 u88 88) u98 98),(R Z190 u100 100)⟩,⟨Z1038,Z5348,Z1038,Z1038⟩,⟨(R u36 Z2037 36),(R Z6311 u98 98),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2884,(R Z7066 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),Z4018,Z7634,(R u65 Z449 65)⟩,⟨Z1287,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1287,Z1287⟩,⟨(R u108 Z2175 108),(R Z6526 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3095 u44 44),Z7162,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4819 u90 90),(R (R Z7739 u98 98) u118 118),(R u79 Z660 79)⟩,⟨Z1480,(R (R Z5752 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2367,(R (R Z6704 u116 116) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z888,Z5200,Z888,Z888⟩,⟨(R u36 Z1821 36),Z6122,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2544 49),(R Z6815 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,(R (R Z7409 u88 88) u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7451 u98 98) u118 118),(R u65 Z27 65)⟩,⟨Z952,Z5241,Z952,Z952⟩,⟨(R Z1918 u102 102),Z6182,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6840 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3767,(R (R Z7554 u88 88) u116 116),(R (R u70 Z295 70) u102 102)⟩,⟨Z1091,Z5415,Z1091,Z1091⟩,⟨(R Z2080 u102 102),(R Z6373 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2961,(R Z7097 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4328 u32 32) u87 87) u96 96),Z7663,(R u76 Z500 76)⟩,⟨Z1308,(R (R Z5603 u32 32) u96 96),Z1308,Z1308⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6564 u98 98) u118 118),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3162 127),(R Z7199 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,Z4900,(R Z7773 u116 116),Z716⟩,⟨Z1518,Z5868,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6750 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7291 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R Z7495 u88 88),(R u65 Z64 65)⟩,⟨Z979,Z5297,Z979,Z979⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6234,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u113 Z2744 113),Z6862,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z3842,Z7581,Z353⟩,⟨Z1185,(R Z5453 u87 87),Z1185,Z1185⟩,⟨Z2128,Z6422,Z2128,Z2128⟩,⟨Z3005,Z7120,Z3005,Z3005⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4540 u32 32) u96 96),(R Z7689 u98 98),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1381,Z5706,Z1381,Z1381⟩,⟨Z2338,Z6603,Z2338,Z2338⟩,⟨Z3202,(R Z7217 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z749 79),(R Z5108 u90 90),(R Z7813 u118 118),(R u79 Z749 79)⟩,⟨Z1553,(R Z5975 u88 88),Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z6773,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3417,Z7332,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R Z7513 u88 88),(R u65 Z129 65)⟩,⟨Z1010,(R Z5327 u90 90),Z1010,Z1010⟩,⟨Z2024,Z6270,Z2024,Z2024⟩,⟨(R u127 Z2846 127),Z7044,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3876,Z7611,Z406⟩,⟨Z1248,(R Z5520 u90 90),Z1248,Z1248⟩,⟨Z2156,(R Z6483 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z7142 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4780,Z7717,(R u15 Z620 15)⟩,⟨(R u76 Z1430 76),(R (R Z5740 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2355,Z6659,Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z7240,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5174,(R (R Z7849 u116 116) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1771 36),(R Z6018 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2530 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R Z7392 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3724,(R Z7532 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1057,(R (R Z5366 u32 32) u96 96),Z1057,Z1057⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6322,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7072 u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z459,Z4160,(R Z7640 u116 116),Z459⟩,⟨Z1292,(R Z5567 u90 90),Z1292,Z1292⟩,⟨Z2189,(R Z6538 u98 98),Z2189,Z2189⟩,⟨Z3101,(R (R Z7170 u116 116) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z687,(R (R Z4827 u32 32) u96 96),(R (R Z7745 u98 98) u116 116),Z687⟩,⟨Z1490,Z5839,Z1490,Z1490⟩,⟨Z2377,(R Z6711 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7263 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z906,Z5205,Z906,Z906⟩,⟨(R u36 Z1828 36),Z6134,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2548 49),(R Z6819 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3538,Z7422,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39187 ok39187)
